import Heap.TableauInsert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace CLRS.Heap.Tableau
open Finset
open scoped BigOperators
variable {α : Type*} [LinearOrder α] [OrderTop α]

def occupied (a : α) : ℕ := if a = ⊤ then 0 else 1

def tally (a b : α) : ℕ := if b = a then 1 else 0

def fill (m n : ℕ) (A : Grid α) : List α → Grid α × ℕ
  | [] => (A,0)
  | a::xs =>
    let z := insert m n A a
    let r := fill m n z.1 xs
    (r.1,z.2+r.2)

def drain (m n : ℕ) (A : Grid α) : ℕ → List α × ℕ
  | 0 => ([],0)
  | k+1 =>
    let z := extract m n A
    let r := drain m n z.2.1 k
    (z.1::r.1,z.2.2+r.2)

def sort (m n : ℕ) (xs : List α) : List α × ℕ :=
  let z := fill m n (fun _ => ⊤) xs
  let r := drain m n z.1 xs.length
  (r.1,z.2+r.2)

omit [OrderTop α] in
theorem repair_lower {m n} (A : Grid α) (p : Cell) (bound : α) (hp : Inside m n p)
    (h : ∀ q, Inside m n q → bound ≤ A q) :
    ∀ q, Inside m n q → bound ≤ (repair m n A p).1 q := by
  rw [repair]
  split
  · exact h
  · next t e =>
    split
    · have ht := (next_inside e).1
      refine repair_lower (swap A p t) t bound ht ?_
      intro q hq
      unfold swap put
      split
      · exact h p hp
      split
      · exact h t ht
      · exact h q hq
    · exact h
termination_by budget m n p
decreasing_by have := next_decrease (by assumption : next m n A p = some _); omega

theorem extract_lower {m n} {A : Grid α} (hm : 0 < m) (hn : 0 < n) {a : α}
    (h : ∀ p, Inside m n p → a ≤ A p) :
    ∀ p, Inside m n p → a ≤ (extract m n A).2.1 p := by
  unfold extract
  refine repair_lower _ _ a ⟨hm,hn⟩ ?_
  intro p hp
  unfold put; split
  · exact le_top
  · exact h p hp

theorem last_free {m n} {A : Grid α} (hm : 0 < m) (hn : 0 < n) (h : Valid m n A)
    (hc : quantity m n A occupied < m*n) : A (m-1,n-1) = ⊤ := by
  by_contra ht
  have v := full_of_last h hm hn (lt_of_le_of_ne le_top ht)
  have he : quantity m n A occupied = ∑ _p ∈ box m n, (1:ℕ) := by
    apply sum_congr rfl
    intro p hp
    simp [occupied,(v p (mem_box.mp hp)).ne]
  rw [he] at hc
  simp [box] at hc

theorem first_finite {m n} {A : Grid α} (h : Valid m n A)
    (hc : 0 < quantity m n A occupied) : A (0,0) ≠ ⊤ := by
  intro ht
  have v := empty_of_first h ht
  have he : quantity m n A occupied = ∑ _p ∈ box m n, (0:ℕ) := by
    apply sum_congr rfl
    intro p hp
    simp [occupied,v p (mem_box.mp hp)]
  rw [he] at hc
  simp at hc

theorem fill_spec {m n} (hm : 0 < m) (hn : 0 < n) (A : Grid α) (xs : List α)
    (hv : Valid m n A) (ha : ∀ x ∈ xs, x ≠ ⊤)
    (hs : quantity m n A occupied + xs.length ≤ m*n) :
    Valid m n (fill m n A xs).1 ∧
    quantity m n (fill m n A xs).1 occupied = quantity m n A occupied + xs.length ∧
    (∀ a : α, a ≠ ⊤ →
      quantity m n (fill m n A xs).1 (tally a) = quantity m n A (tally a) + xs.count a) ∧
    (fill m n A xs).2 ≤ xs.length * (m+n) := by
  induction xs generalizing A with
  | nil => simp [fill,hv]
  | cons a xs ih =>
    have last := last_free hm hn hv (by simp only [List.length_cons] at hs; omega)
    have hfin := ha a (by simp)
    obtain ⟨v,b⟩ := insert_spec hm hn hv a
    have e := insert_quantity A a occupied hm hn
    rw [last] at e
    rw [show occupied (⊤ : α) = 0 by simp [occupied], show occupied a = 1 by simp [occupied,hfin], add_zero] at e
    obtain ⟨w,ct,wt,cb⟩ := ih (insert m n A a).1 v
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (by simp only [List.length_cons] at hs; omega)
    refine ⟨w,by simp only [fill,List.length_cons]; omega,?_ ,?_⟩
    · intro k hk
      have j := insert_quantity A a (tally k) hm hn
      rw [last] at j
      rw [show tally k (⊤ : α) = 0 by simp [tally,Ne.symm hk], add_zero] at j
      have g := wt k hk
      simp only [fill, List.count_cons, beq_iff_eq]
      rw [g,j]
      unfold tally
      omega
    · simp only [fill,List.length_cons,Nat.succ_mul]
      omega

theorem drain_lower {m n} (hm : 0 < m) (hn : 0 < n) (A : Grid α) (k : ℕ) (a : α)
    (h : ∀ p, Inside m n p → a ≤ A p) : ∀ x ∈ (drain m n A k).1, a ≤ x := by
  induction k generalizing A with
  | zero => simp [drain]
  | succ k ih =>
    intro x hx
    simp only [drain,List.mem_cons] at hx
    rcases hx with e|e
    · subst x; exact h (0,0) ⟨hm,hn⟩
    · exact ih _ (extract_lower hm hn h) x e

theorem drain_spec {m n} (hm : 0 < m) (hn : 0 < n) (A : Grid α) (k : ℕ)
    (hv : Valid m n A) (hs : quantity m n A occupied = k) :
    (drain m n A k).1.Pairwise (· ≤ ·) ∧
    (∀ a ∈ (drain m n A k).1, a ≠ ⊤) ∧
    (∀ a : α, a ≠ ⊤ → (drain m n A k).1.count a = quantity m n A (tally a)) ∧
    (drain m n A k).2 ≤ k*(m+n) := by
  induction k generalizing A with
  | zero =>
    refine ⟨by simp [drain],by simp [drain],?_,by simp [drain]⟩
    intro a ha
    have h : quantity m n A (tally a) ≤ quantity m n A occupied := by
      unfold quantity
      apply sum_le_sum
      intro p hp
      by_cases e : A p = a
      · simp [tally,occupied,e,ha]
      · simp [tally,e]
    simp only [hs,Nat.le_zero] at h
    simp [drain,h]
  | succ k ih =>
    have hf := first_finite hv (by omega)
    obtain ⟨hmin,v,c⟩ := extract_spec hm hn hv
    have e := extract_quantity A occupied hm hn
    rw [show occupied (⊤ : α) = 0 by simp [occupied],
      show occupied (A (0,0)) = 1 by unfold occupied; rw [if_neg hf],add_zero] at e
    obtain ⟨hsort,hfin,ht,bc⟩ := ih (extract m n A).2.1 v (by omega)
    simp only [drain,List.pairwise_cons]
    refine ⟨⟨drain_lower hm hn _ k _ (extract_lower hm hn hmin),hsort⟩,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a; exact hf
      · exact hfin a e
    · intro a ha
      have e := extract_quantity A (tally a) hm hn
      have j := ht a ha
      simp only [List.count_cons,beq_iff_eq,j]
      simp only [tally,if_neg (Ne.symm ha),add_zero] at e
      exact e
    · rw [Nat.succ_mul]
      omega

theorem sort_spec {m n} (hm : 0 < m) (hn : 0 < n) (xs : List α)
    (hx : ∀ a ∈ xs, a ≠ ⊤) (hs : xs.length ≤ m*n) :
    (sort m n xs).1.Pairwise (· ≤ ·) ∧ (sort m n xs).1.Perm xs ∧
    (sort m n xs).2 ≤ 2*xs.length*(m+n) := by
  have e : quantity m n (fun _ => (⊤ : α)) occupied = 0 := by simp [quantity,occupied]
  obtain ⟨hv,ct,hc,b⟩ := fill_spec hm hn (fun _ => ⊤) xs
    (fun _ _ _ _ => le_rfl) hx (by rwa [e,zero_add])
  rw [e,zero_add] at ct
  obtain ⟨hv',ct',hc',b'⟩ := drain_spec hm hn _ xs.length hv ct
  refine ⟨hv',List.perm_iff_count.mpr ?_,?_⟩
  · intro a
    by_cases h : a = ⊤
    · unfold sort
      rw [List.count_eq_zero.mpr (fun z => ct' a z h),List.count_eq_zero.mpr (fun z => hx a z h)]
    have t := hc' a h
    rw [hc a h] at t
    simpa [sort,quantity,tally,Ne.symm h] using t
  · unfold sort
    dsimp only
    rw [show 2*xs.length*(m+n) = xs.length*(m+n)+xs.length*(m+n) by ring]
    exact Nat.add_le_add b b'

theorem sort_square {n : ℕ} (hn : 0 < n) (xs : List α)
    (hx : ∀ a ∈ xs, a ≠ ⊤) (hs : xs.length = n*n) :
    (sort n n xs).1.Pairwise (· ≤ ·) ∧ (sort n n xs).1.Perm xs ∧
    (sort n n xs).2 ≤ 4*n^3 := by
  obtain ⟨h,p,c⟩ := sort_spec hn hn xs hx hs.le
  refine ⟨h,p,?_⟩
  rwa [hs,show 2*(n*n)*(n+n) = 4*n^3 by ring] at c

end CLRS.Heap.Tableau
