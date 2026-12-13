import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Basic

/-! # Binary sift-down and bottom-up construction -/
namespace CLRS.Heap.Build
variable {α : Type*}

def Child (j c : ℕ) : Prop := c = 2*j ∨ c = 2*j+1

def HeapFrom [LE α] (A : ℕ → α) (n i : ℕ) :=
  ∀ j, i ≤ j → 1 ≤ j → j ≤ n → ∀ c, Child j c → c ≤ n → A c ≤ A j

def swap (A : ℕ → α) (i j : ℕ) : ℕ → α := fun k => A (Equiv.swap i j k)

@[simp] theorem swap_left (A : ℕ → α) (i j : ℕ) : swap A i j i = A j := by simp [swap]
@[simp] theorem swap_right (A : ℕ → α) (i j : ℕ) : swap A i j j = A i := by simp [swap]
theorem swap_other (A : ℕ → α) {i j k : ℕ} (a : k ≠ i) (b : k ≠ j) :
    swap A i j k = A k := by simp [swap, Equiv.swap_apply_of_ne_of_ne a b]

variable [LinearOrder α]

def larger (n : ℕ) (A : ℕ → α) (a b : ℕ) := if b ≤ n ∧ A a < A b then b else a

def winner (n : ℕ) (A : ℕ → α) (i : ℕ) :=
  larger n A (larger n A i (2*i)) (2*i+1)

theorem winner_side (n : ℕ) (A : ℕ → α) (i : ℕ) :
    winner n A i = i ∨ (Child i (winner n A i) ∧ winner n A i ≤ n) := by
  unfold winner
  unfold larger
  split_ifs with h h'
  · exact Or.inr ⟨Or.inr rfl,h'.1⟩
  · exact Or.inr ⟨Or.inl rfl,h.1⟩
  · exact Or.inr ⟨Or.inr rfl,by rename_i hh; exact hh.1⟩
  · exact Or.inl rfl

theorem larger_left (n : ℕ) (A : ℕ → α) (a b : ℕ) : A a ≤ A (larger n A a b) := by
  unfold larger
  split
  · rename_i h; exact h.2.le
  · rfl

theorem larger_right (n : ℕ) (A : ℕ → α) (a b : ℕ) (h : b ≤ n) :
    A b ≤ A (larger n A a b) := by
  unfold larger
  split
  · rfl
  · rename_i h'; exact le_of_not_gt fun l => h' ⟨h,l⟩

theorem winner_child (n : ℕ) (A : ℕ → α) (i c : ℕ) (h : Child i c) (hc : c ≤ n) :
    A c ≤ A (winner n A i) := by
  rcases h with rfl|rfl
  · exact (larger_right n A i _ hc).trans (larger_left n A _ _)
  · exact larger_right n A _ _ hc

theorem winner_self (n : ℕ) (A : ℕ → α) (i : ℕ) : A i ≤ A (winner n A i) :=
  (larger_left n A _ _).trans (larger_left n A _ _)

def sift (n i : ℕ) (A : ℕ → α) : (ℕ → α) × ℕ :=
  let t := winner n A i
  if h : 0 < i ∧ i < t ∧ t ≤ n then
    let r := sift n t (swap A i t)
    (r.1, r.2+1)
  else (A,0)
termination_by n+1-i
decreasing_by omega

def heapify (n i : ℕ) (A : ℕ → α) := (sift n i A).1

def buildLoop (n : ℕ) : ℕ → (ℕ → α) → (ℕ → α)
  | 0, A => A
  | i+1, A => buildLoop n i (heapify n (i+1) A)

def build (n : ℕ) (A : ℕ → α) := buildLoop n (n/2) A

/-- All relevant edges except those leaving the hole are ordered. Each
in-scope parent of the hole also dominates every child of the hole. -/
structure Repair (A : ℕ → α) (n s i : ℕ) : Prop where
  lower : s ≤ i
  positive : 1 ≤ s
  ordered : ∀ j c, s ≤ j → Child j c → c ≤ n → j ≠ i → A c ≤ A j
  bridge : ∀ p c, s ≤ p → Child p i → Child i c → c ≤ n → A c ≤ A p

private theorem parent_unique {i j c : ℕ} (h : Child i c) (h' : Child j c) : i = j := by
  unfold Child at *; omega

private theorem grows {i c : ℕ} (h : Child i c) (hi : 1 ≤ i) : i < c := by
  unfold Child at *; omega

/-- A repair region consists of positive indices and is closed under children. -/
structure Region (P : ℕ → Prop) : Prop where
  positive : ∀ {i}, P i → 1 ≤ i
  closed : ∀ {i c}, P i → Child i c → P c

structure RepairRegion (A : ℕ → α) (n : ℕ) (P : ℕ → Prop) (i : ℕ) : Prop where
  mem : P i
  ordered : ∀ j c, P j → Child j c → c ≤ n → j ≠ i → A c ≤ A j
  bridge : ∀ p c, P p → Child p i → Child i c → c ≤ n → A c ≤ A p

theorem repair_step_region {P : ℕ → Prop} {n i : ℕ} {A : ℕ → α}
    (region : Region P) (h : RepairRegion A n P i)
    (ht : Child i (winner n A i)) (hn : winner n A i ≤ n) :
    RepairRegion (swap A i (winner n A i)) n P (winner n A i) := by
  let t := winner n A i
  have g : i < t := grows ht (region.positive h.mem)
  refine ⟨region.closed h.mem ht,?_,?_⟩
  · intro j c hj hc hcn hne
    have hcj := grows hc (region.positive hj)
    by_cases e : j = i
    · subst j
      rw [swap_left]
      by_cases ct : c = t
      · subst c; rw [swap_right]; exact winner_self n A i
      · rw [swap_other _ (ne_of_gt hcj) ct]; exact winner_child n A i c hc hcn
    · by_cases ci : c = i
      · subst c
        rw [swap_left, swap_other _ e hne]
        exact h.bridge j t hj hc ht hn
      · have ct : c ≠ t := fun f => e (parent_unique (show Child j t by rw [← f]; exact hc) ht)
        rw [swap_other _ ci ct, swap_other _ e hne]
        exact h.ordered j c hj hc hcn e
  · intro p c hp hc hh hcn
    have eq := parent_unique hc ht
    subst p
    have cg := grows hh (by omega : 1 ≤ t)
    rw [swap_left,swap_other _ (by omega) cg.ne']
    exact h.ordered t c (region.closed h.mem ht) hh hcn g.ne'

theorem heapify_region {P : ℕ → Prop} {n i : ℕ} {A : ℕ → α}
    (region : Region P) (h : RepairRegion A n P i) :
    ∀ j c, P j → Child j c → c ≤ n → heapify n i A c ≤ heapify n i A j := by
  rw [heapify,sift]
  split
  · rename_i hh
    simp only
    rcases winner_side n A i with e|e
    · omega
    exact heapify_region region (repair_step_region region h e.1 e.2)
  · rename_i hh
    intro j c hj hc hcn
    by_cases e : j = i
    · subst j
      rcases winner_side n A i with w|w
      · simpa only [w] using winner_child n A i c hc hcn
      · have g := grows w.1 (region.positive h.mem)
        have p := region.positive h.mem
        omega
    · exact h.ordered j c hj hc hcn e
termination_by n+1-i
decreasing_by omega

theorem heapify_repair {n s i : ℕ} {A : ℕ → α} (h : Repair A n s i) :
    HeapFrom (heapify n i A) n s := by
  let P := fun j => s ≤ j
  have region : Region P :=
    ⟨fun hj => h.positive.trans hj,
      fun hj hc => hj.trans (grows hc (h.positive.trans hj)).le⟩
  have rep : RepairRegion A n P i := ⟨h.lower,h.ordered,h.bridge⟩
  intro j hj _ _ c hc hn
  exact heapify_region region rep j c hj hc hn

theorem heapify_correct {n i : ℕ} {A : ℕ → α} (hi : 1 ≤ i)
    (h : HeapFrom A n (i+1)) : HeapFrom (heapify n i A) n i := by
  apply heapify_repair (i := i)
  refine ⟨le_rfl,hi,?_,?_⟩
  · intro j c hj hc hn he
    have g := grows hc (hi.trans hj)
    exact h j (by omega) (by omega) (by omega) c hc hn
  · intro p c hp hc _ _
    have g := grows hc (hi.trans hp)
    omega

theorem buildLoop_correct {n i : ℕ} {A : ℕ → α} (h : HeapFrom A n (i+1)) :
    HeapFrom (buildLoop n i A) n 1 := by
  induction i generalizing A with
  | zero => exact h
  | succ i ih => exact ih (heapify_correct (Nat.succ_pos i) h)

theorem build_correct (n : ℕ) (A : ℕ → α) : HeapFrom (build n A) n 1 := by
  apply buildLoop_correct
  intro j hj _ _ c hc hn
  unfold Child at hc
  omega


theorem heapify_perm (n i : ℕ) (A : ℕ → α) :
    ∃ σ : Equiv.Perm ℕ, (∀ j, heapify n i A j = A (σ j)) ∧
        (∀ j, n < j ∨ j = 0 → σ j = j) := by
  rw [heapify,sift]
  split
  · rename_i h
    obtain ⟨σ,he,hf⟩ := heapify_perm n (winner n A i) (swap A i (winner n A i))
    refine ⟨σ.trans (Equiv.swap i (winner n A i)), he, ?_⟩
    intro j hj
    change Equiv.swap i (winner n A i) (σ j) = j
    rw [hf j hj, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
termination_by n+1-i
decreasing_by omega

theorem buildLoop_perm (n i : ℕ) (A : ℕ → α) :
    ∃ σ : Equiv.Perm ℕ, (∀ j, buildLoop n i A j = A (σ j)) ∧
        (∀ j, n < j ∨ j = 0 → σ j = j) := by
  induction i generalizing A with
  | zero => exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨σ,he,hf⟩ := ih (heapify n (i+1) A)
    obtain ⟨τ,ge,gf⟩ := heapify_perm n (i+1) A
    refine ⟨σ.trans τ,fun j => (he j).trans (ge (σ j)),?_⟩
    intro j hj
    change τ (σ j) = j
    rw [hf j hj,gf j hj]

theorem build_perm (n : ℕ) (A : ℕ → α) :
    ∃ σ : Equiv.Perm ℕ, (∀ j, build n A j = A (σ j)) ∧
        (∀ j, n < j ∨ j = 0 → σ j = j) :=
  buildLoop_perm n _ A

theorem heapify_fixed (n i : ℕ) (A : ℕ → α)
    (h : ∀ c, Child i c → c ≤ n → A c ≤ A i) :
    sift n i A = (A,0) := by
  rw [sift]
  have hw : winner n A i = i := by
    unfold winner larger
    have hl : ¬ (2*i ≤ n ∧ A i < A (2*i)) := fun p => (not_lt_of_ge (h _ (Or.inl rfl) p.1)) p.2
    have hr : ¬ (2*i+1 ≤ n ∧ A i < A (2*i+1)) := fun p => (not_lt_of_ge (h _ (Or.inr rfl) p.1)) p.2
    simp [hl,hr]
  simp [hw]

theorem heapify_leaf (n i : ℕ) (A : ℕ → α) (hi : n / 2 < i) :
    sift n i A = (A,0) := by
  apply heapify_fixed
  intro c hc hn
  unfold Child at hc
  omega

end CLRS.Heap.Build
