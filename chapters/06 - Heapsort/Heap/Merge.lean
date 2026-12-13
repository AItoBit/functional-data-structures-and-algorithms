import Heap.QueueDelete
import Mathlib.Data.Prod.Lex
import Mathlib.Data.List.Sort

/-! # Time stamps and merging sorted streams -/
namespace CLRS.Heap.Merge

open Queue

section Tickets
variable {α : Type*}

/-- Payloads can be stored separately. Only the timestamps enter the heap. -/
def fifo (keys : ℕ → ℕ) (n : ℕ) (payload : ℕ → α) :=
  (extractMin keys n).map fun (t,B) => (payload t,B)

def lifo (keys : ℕ → ℕ) (n : ℕ) (payload : ℕ → α) :=
  (extract keys n).map fun (t,B) => (payload t,B)

theorem fifo_correct (keys : ℕ → ℕ) (n : ℕ) (payload : ℕ → α)
    (H : @IsHeap (OrderDual ℕ) _ keys n) (hn : 0 < n) :
    ∃ B, fifo keys n payload = some (payload (keys 1),B) ∧
      @IsHeap (OrderDual ℕ) _ B (n-1) ∧
      ∀ i, 1 ≤ i → i ≤ n → keys 1 ≤ keys i := by
  obtain ⟨B,h,hB,hl⟩ := @extract_correct (OrderDual ℕ) _ keys n H hn
  exact ⟨B,by unfold fifo extractMin; rw [h]; rfl,hB,hl⟩

theorem lifo_correct (keys : ℕ → ℕ) (n : ℕ) (payload : ℕ → α)
    (H : IsHeap keys n) (hn : 0 < n) :
    ∃ B, lifo keys n payload = some (payload (keys 1),B) ∧
      IsHeap B (n-1) ∧ ∀ i, 1 ≤ i → i ≤ n → keys i ≤ keys 1 := by
  obtain ⟨B,h,hB,hl⟩ := extract_correct H hn
  exact ⟨B,by unfold lifo; rw [h]; rfl,hB,hl⟩

end Tickets

abbrev Entry := ℕ ×ₗ ℕ
abbrev Streams := ℕ → List ℕ

def entry (key source : ℕ) : Entry := toLex (key,source)
def key (e : Entry) := (ofLex e).1
def source (e : Entry) := (ofLex e).2

def MinHeap (A : ℕ → Entry) (n : ℕ) := @IsHeap (OrderDual Entry) _ A n

/-- Each nonempty source has one representative. Empty sources are ignored. -/
def seed (S : Streams) : ℕ → ℕ × (ℕ → Entry)
  | 0 => (0, fun _ => entry 0 0)
  | k+1 =>
    let (n,A) := seed S k
    match S k with
    | [] => (n,A)
    | x::_ => (n+1,@insert (OrderDual Entry) _ A n (entry x k))

def advance (S : Streams) (j : ℕ) : Streams := fun i =>
  if i = j then (S i).tail else S i

def step (S : Streams) (A : ℕ → Entry) (n : ℕ) :
    Option (ℕ × Streams × (ℕ → Entry) × ℕ) := do
  let (e,B) ← @extract (OrderDual Entry) _ A n
  let t := advance S (source e)
  return match t (source e) with
    | [] => (key e,t,B,n-1)
    | y::_ => (key e,t,@insert (OrderDual Entry) _ B (n-1) (entry y (source e)),n)

def drain : ℕ → Streams → (ℕ → Entry) → ℕ → List ℕ
  | 0,_,_,_ => []
  | f+1,S,A,n =>
    match step S A n with
    | none => []
    | some (x,t,B,m) => x :: drain f t B m

/-- Fuel is the total input length. Computing it once costs a linear scan. -/
def run (xs : List (List ℕ)) : List ℕ :=
  let S : Streams := fun i => xs[i]?.getD []
  let (n,A) := seed S xs.length
  drain (xs.map List.length).sum S A n

theorem seed_bounds (S : Streams) (k : ℕ) :
    MinHeap (seed S k).2 (seed S k).1 ∧ (seed S k).1 ≤ k := by
  induction k with
  | zero =>
    exact ⟨by intro j hj h; change j ≤ 0 at h; omega, Nat.zero_le _⟩
  | succ k ih =>
    rw [seed]
    cases hs : S k
    · exact ⟨ih.1,ih.2.trans (Nat.le_succ _)⟩
    · exact ⟨@insert_correct (OrderDual Entry) _ _ _ ih.1 _,Nat.succ_le_succ ih.2⟩

theorem step_bound {S : Streams} {A : ℕ → Entry} {n x m : ℕ}
    {t : Streams} {B : ℕ → Entry} (H : MinHeap A n)
    (h : step S A n = some (x,t,B,m)) : MinHeap B m ∧ m ≤ n := by
  have hn : 0 < n := by
    by_contra e
    have q : n = 0 := by omega
    simp [step,extract,q] at h
  obtain ⟨C,hC,hH,_⟩ := @extract_correct (OrderDual Entry) _ A n H hn
  simp only [step,hC,Option.bind_some,Prod.fst,Prod.snd] at h
  change some (match advance S (source (A 1)) (source (A 1)) with | [] => (key (A 1), advance S (source (A 1)), C, n-1) | y::_ => (key (A 1), advance S (source (A 1)), @insert (OrderDual Entry) _ C (n-1) (entry y (source (A 1))), n)) = _ at h
  cases hs : advance S (source (A 1)) (source (A 1)) <;> simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨_,_,rfl,rfl⟩ := h
    exact ⟨hH,Nat.sub_le _ _⟩
  · obtain ⟨_,_,rfl,rfl⟩ := h
    rename_i y ys eqx eqt
    have H' := @insert_correct (OrderDual Entry) _ _ _ hH (entry y (source (A 1)))
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using And.intro H' (Nat.le_refl n)


/-- The active heap contains exactly the heads of nonempty remaining streams. -/
def Front (S : Streams) (A : ℕ → Entry) (n k : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n →
    source (A i) < k ∧ (S (source (A i))).head? = some (key (A i))) ∧
  (∀ j, j < k → ∀ x, (S j).head? = some x →
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ A i = entry x j)

theorem key_mono {a b : Entry} (h : a ≤ b) : key a ≤ key b :=
  (Prod.Lex.le_iff'.mp h).1

theorem frontier_min {S : Streams} {A : ℕ → Entry} {n k : ℕ}
    (heap : MinHeap A n) (front : Front S A n k) (hn : 0 < n)
    (sorted : ∀ j, (S j).Pairwise (· ≤ ·)) :
    source (A 1) < k ∧ (S (source (A 1))).head? = some (key (A 1)) ∧
      ∀ j < k, ∀ x ∈ S j, key (A 1) ≤ x := by
  obtain ⟨a,b⟩ := front.1 1 le_rfl hn
  refine ⟨a,b,?_⟩
  intro j hj x h
  cases hs : S j with
  | nil => simp [hs] at h
  | cons y ys =>
    obtain ⟨i,hi,hin,he⟩ := front.2 j hj y (by simp [hs])
    have e : A 1 ≤ A i := @root_max (OrderDual Entry) _ _ _ heap i hi hin
    rw [he] at e
    have low : key (A 1) ≤ y := key_mono e
    have ps := sorted j
    rw [hs,List.pairwise_cons] at ps
    rw [hs,List.mem_cons] at h
    rcases h with rfl|h
    · exact low
    · exact low.trans (ps.1 _ h)

/-- One initialization insertion per nonempty stream, followed by at most
one extraction and one insertion per output. The logarithm is rounded up
by a unit so the cost expression also covers one stream. -/
def workBudget (n k : ℕ) := (k + 2*n) * (1 + Nat.log 2 k)

theorem merge_budget {n k active : ℕ} (h : active ≤ k) :
    (active + 2*n) * (1 + Nat.log 2 active) ≤ workBudget n k :=
  Nat.mul_le_mul (Nat.add_le_add_right h _) (Nat.add_le_add_left (Nat.log_mono_right h) _)

#eval run [[1,3,7],[1,2],[],[4,9]]

end CLRS.Heap.Merge
