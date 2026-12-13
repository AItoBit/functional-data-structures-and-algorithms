import Heap.Build
import Heap.SortCore

/-! # Heapsort

The array transformation uses one-based positions. The work component
counts one unit per extraction and one per downward sift swap.
-/

namespace CLRS.Heap.Sort
variable {α : Type*} [LinearOrder α]
open Build

def step (n : ℕ) (A : Arr α) := sift n 1 (exchange (n+1) A)

theorem step_invariant {N n : ℕ} {input A : Arr α} (h : Invariant N (n+1) input A) :
    Invariant N n input (step n A).1 :=
  transition h (heapify n 1) (heapify_correct le_rfl (exchange_prefix h.heap))
    (heapify_perm _ _ _)

/-- Execute any number of extractions while leaving a size-one heap intact. -/
def loop : ℕ → Arr α → Arr α × ℕ
  | 0, A => (A,0)
  | 1, A => (A,0)
  | n+2, A =>
    let s := step (n+1) A
    let r := loop (n+1) s.1
    (r.1,r.2+s.2+1)

def heapsort (n : ℕ) (A : Arr α) : Arr α := (loop n (build n A)).1

theorem start (n : ℕ) (A : Arr α) : Invariant n n A (build n A) :=
  ⟨le_rfl,build_correct n A,build_perm n A,by omega,by omega⟩

theorem finish {N n : ℕ} {input A : Arr α} (s : Invariant N n input A) :
    Invariant N (min n 1) input (loop n A).1 := by
  cases n with
  | zero => simpa [loop] using s
  | succ n =>
    cases n with
    | zero => simpa [loop] using s
    | succ k =>
      have e : min (k+1) 1 = min (k+2) 1 := by omega
      simpa only [loop,e] using finish (step_invariant s)
termination_by n
decreasing_by omega

theorem heapsort_correct (n : ℕ) (A : Arr α) :
    Permutes n A (heapsort n A) ∧
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → heapsort n A i ≤ heapsort n A j := by
  have h := finish (start n A)
  exact ⟨h.perm,ordered h (by omega)⟩

def trace : ℕ → Arr α → List (Arr α)
  | 0, A => [A]
  | 1, A => [A]
  | n+2, A => A :: trace (n+1) (step (n+1) A).1

def fromList [Inhabited α] (A : List α) : Arr α := fun i => A[i-1]?.getD default

def toList (n : ℕ) (A : Arr α) := (List.range n).map fun i => A (i+1)

private def siftFuel (n : ℕ) : ℕ → ℕ → Arr α → Arr α
  | 0, _, A => A
  | f+1, i, A =>
    let t := winner n A i
    if 0 < i ∧ i < t ∧ t ≤ n then siftFuel n f t (swap A i t) else A

private theorem siftFuel_agrees (n f i : ℕ) (A : Arr α) (h : n+1-i ≤ f) :
    siftFuel n f i A = heapify n i A := by
  induction f generalizing i A with
  | zero =>
    rw [siftFuel,heapify,sift]
    split
    · next q => omega
    · rfl
  | succ f ih =>
    rw [siftFuel,heapify,sift]
    split
    · next q => exact ih _ _ (by omega)
    · rfl

private def buildFuel (n : ℕ) : ℕ → Arr α → Arr α
  | 0,A => A
  | i+1,A => buildFuel n i (siftFuel n (n+1) (i+1) A)

private theorem buildFuel_agrees (n i : ℕ) (A : Arr α) :
    buildFuel n i A = buildLoop n i A := by
  induction i generalizing A with
  | zero => rfl
  | succ i ih => rw [buildFuel,siftFuel_agrees _ _ _ _ (by omega),buildLoop,ih]

private def traceFuel : ℕ → Arr α → List (Arr α)
  | 0, A => [A]
  | 1, A => [A]
  | n+2, A => A :: traceFuel (n+1) (siftFuel (n+1) (n+2) 1 (exchange (n+2) A))

private theorem traceFuel_agrees (n : ℕ) (A : Arr α) : traceFuel n A = trace n A := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ k =>
      rw [traceFuel, siftFuel_agrees _ _ _ _ (by omega), trace, traceFuel_agrees]
      rfl
termination_by n
decreasing_by omega

theorem chapter_example :
    ((trace 9 (build 9 (fromList ([5,13,2,25,7,17,20,8,4] : List ℕ)))).map (toList 9)) =
    [[25,13,20,8,7,17,2,5,4],
     [20,13,17,8,7,4,2,5,25],
     [17,13,5,8,7,4,2,20,25],
     [13,8,5,2,7,4,17,20,25],
     [8,7,5,2,4,13,17,20,25],
     [7,4,5,2,8,13,17,20,25],
     [5,4,2,7,8,13,17,20,25],
     [4,2,5,7,8,13,17,20,25],
     [2,4,5,7,8,13,17,20,25]] := by
  rw [← traceFuel_agrees]
  unfold build
  rw [← buildFuel_agrees]
  decide +kernel

end CLRS.Heap.Sort
