import Mathlib.Data.Nat.Log
import Mathlib.Order.Basic

/-! # Priority queue upward repairs -/
namespace CLRS.Heap.Queue
variable {α : Type*} [LinearOrder α]

def put (A : ℕ → α) (i : ℕ) (x : α) : ℕ → α := fun j => if j = i then x else A j

def IsHeapExcept (A : ℕ → α) (n i : ℕ) : Prop :=
  ∀ j, 1 < j → j ≤ n → j ≠ i → A j ≤ A (j/2)

def IsHeap (A : ℕ → α) (n : ℕ) : Prop := IsHeapExcept A n 0

/-- All edges except the edge into the hole are correct. The future key
already dominates the children, and the parent can fill the hole. -/
def Hole (A : ℕ → α) (n i : ℕ) (x : α) : Prop :=
  IsHeapExcept A n i ∧ ∀ j, 1 < j → j ≤ n → j/2 = i →
    A j ≤ x ∧ (1 < i → A j ≤ A (i/2))

def rise (A : ℕ → α) (i : ℕ) (x : α) : ℕ → α :=
  if h : 1 < i ∧ A (i/2) < x then rise (put A i (A (i/2))) (i/2) x
  else put A i x
termination_by i
decreasing_by omega

theorem finish {A : ℕ → α} {n i : ℕ} {x : α} (H : Hole A n i x)
    (h : ¬ (1 < i ∧ A (i/2) < x)) : IsHeap (put A i x) n := by
  intro j hj hn _
  by_cases e : j = i
  · subst j
    have q : i/2 ≠ i := by omega
    simpa [put,q] using (le_of_not_gt (fun z => h ⟨hj,z⟩) : x ≤ A (i/2))
  · by_cases p : j/2 = i
    · simpa [put,e,p] using (H.2 j hj hn p).1
    · simpa [put,e,p] using H.1 j hj hn e

theorem shift {A : ℕ → α} {n i : ℕ} {x : α} (H : Hole A n i x)
    (hi : 1 < i) (hx : A (i/2) < x) :
    Hole (put A i (A (i/2))) n (i/2) x := by
  have q : i/2 ≠ i := by omega
  constructor
  · intro j hj hn e
    by_cases a : j = i
    · subst j
      simp [put,q]
    · by_cases b : j/2 = i
      · simpa [put,a,b] using (H.2 j hj hn b).2 hi
      · simpa [put,a,b] using H.1 j hj hn a
  · intro j hj hn p
    have low : (put A i (A (i/2))) j ≤ A (i/2) := by
      by_cases a : j = i
      · simp [put,a]
      · simpa [put,a,p] using H.1 j hj hn a
    refine ⟨low.trans hx.le, fun hp => ?_⟩
    have hpp : i/2/2 ≠ i := by omega
    simpa [put,hpp] using low.trans (H.1 (i/2) hp (by omega) q)

theorem rise_heap {A : ℕ → α} {n i : ℕ} {x : α} (H : Hole A n i x) :
    IsHeap (rise A i x) n := by
  rw [rise]
  split
  · next h => exact rise_heap (shift H h.1 h.2)
  · next h => exact finish H h
termination_by i
decreasing_by omega

theorem raise_hole {A : ℕ → α} {n i : ℕ} {x : α} (H : IsHeap A n)
    (hi : 0 < i) (hx : A i ≤ x) : Hole A n i x := by
  refine ⟨fun j hj hn _ => H j hj hn (by omega), ?_⟩
  intro j hj hn e
  have h := H j hj hn (by omega)
  rw [e] at h
  exact ⟨h.trans hx, fun hp => h.trans (H i hp (by omega) hi.ne')⟩

def increase (A : ℕ → α) (n i : ℕ) (x : α) : Option (ℕ → α) :=
  if 0 < i ∧ i ≤ n ∧ A i ≤ x then some (rise A i x) else none

theorem increase_correct {A B : ℕ → α} {n i : ℕ} {x : α} (H : IsHeap A n)
    (h : increase A n i x = some B) : IsHeap B n := by
  unfold increase at h
  split at h
  · next e =>
    obtain rfl := Option.some.inj h
    exact rise_heap (raise_hole H e.1 e.2.2)
  · simp at h

def insert (A : ℕ → α) (n : ℕ) (x : α) := rise A (n+1) x

theorem insert_correct {A : ℕ → α} {n : ℕ} (H : IsHeap A n) (x : α) :
    IsHeap (insert A n x) (n+1) := by
  apply rise_heap
  constructor
  · intro j hj hn e
    exact H j hj (by omega) (by omega)
  · omega

def maximum (A : ℕ → α) (n : ℕ) : Option α := if n = 0 then none else some (A 1)

theorem root_max {A : ℕ → α} {n : ℕ} (H : IsHeap A n)
    (i : ℕ) (hi : 0 < i) (hn : i ≤ n) : A i ≤ A 1 := by
  by_cases h : i = 1
  · simp [h]
  · exact (H i (by omega) hn (by omega)).trans (root_max H (i/2) (by omega) (by omega))
termination_by i
decreasing_by omega

def riseFuel : ℕ → (ℕ → α) → ℕ → α → ℕ → α
  | 0,A,i,x => put A i x
  | f+1,A,i,x => if 1 < i ∧ A (i/2) < x then riseFuel f (put A i (A (i/2))) (i/2) x
      else put A i x

theorem riseFuel_eq (fuel : ℕ) (A : ℕ → α) (i : ℕ) (x : α) (h : i ≤ fuel) :
    riseFuel fuel A i x = rise A i x := by
  induction fuel generalizing A i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [rise]
    simp [riseFuel]
  | succ f ih =>
    rw [rise]
    unfold riseFuel
    split_ifs with hh
    · exact ih _ _ (by omega)
    · rfl

theorem insert_example :
    let A : ℕ → ℕ := fun i => [15,13,9,5,12,8,7,4,0,6,2,1][i-1]?.getD 0
    (List.range 13).map (fun i => insert A 12 10 (i+1)) =
      [15,13,10,5,12,9,7,4,0,6,2,1,8] := by
  simp only [insert, ← riseFuel_eq 13 _ 13 _ (by decide)]
  decide

def riseCount (A : ℕ → α) (i : ℕ) (x : α) : ℕ :=
  if h : 1 < i ∧ A (i/2) < x then 1 + riseCount (put A i (A (i/2))) (i/2) x
  else 0
termination_by i
decreasing_by omega

theorem riseCount_bound (A : ℕ → α) (i : ℕ) (x : α) :
    riseCount A i x ≤ Nat.log 2 i := by
  rw [riseCount]
  split
  · next h =>
    have tt := riseCount_bound (put A i (A (i/2))) (i/2) x
    have e : Nat.log 2 i = Nat.log 2 (i/2) + 1 := Nat.log_of_one_lt_of_le (by decide) (by omega)
    omega
  · omega
termination_by i
decreasing_by omega


end CLRS.Heap.Queue
