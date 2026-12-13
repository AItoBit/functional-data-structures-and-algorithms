import Linear.BucketRuntime
import Linear.Count

/-! # Indexed distribution using a vector of buckets -/
namespace CLRS.Linear.Bucket
variable {α β : Type*} [LinearOrder β] {m : ℕ}

theorem distribute_array (idx : α → Fin m) (xs : List α) (i : Fin m) :
    (Count.gather idx xs)[i.val] = distribute idx xs i := by
  rw [Count.gather_eq,distribute_eq]

def sortArray (key : α → β) (idx : α → Fin m) (xs : List α) : List α :=
  let B := Count.gather idx xs
  (List.ofFn (fun i : Fin m => B[i.val].insertionSort (fun a b => key a ≤ key b))).flatten

def mergeArray (key : α → β) (idx : α → Fin m) (xs : List α) : List α :=
  let B := Count.gather idx xs
  (List.ofFn (fun i : Fin m => msort key B[i.val])).flatten

theorem sortArray_eq (key : α → β) (idx : α → Fin m) (xs : List α) :
    sortArray key idx xs = sort key idx xs := by
  unfold sortArray sort sortedBuckets
  simp_rw [distribute_array]

theorem mergeArray_eq (key : α → β) (idx : α → Fin m) (xs : List α) :
    mergeArray key idx xs = mergeBuckets key idx xs := by
  unfold mergeArray mergeBuckets
  simp_rw [distribute_array]

end CLRS.Linear.Bucket
