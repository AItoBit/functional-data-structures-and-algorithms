import Augment.JosephusBuild
import Augment.Insert
import Augment.Erase

namespace CLRS.Augment.Josephus

open CLRS.Augment.OrderStatistics

/-- Each construction returns the cached red-black tree and the number of
visited internal nodes plus the constant root repair. -/
def cachedInsert : InsertEngine where
  insertKey k t :=
    let out := Insert.run sizeSpec k t
    (paint .black out.tree, out.visits + 1)
  consistent k t ht := (insert_refines sizeSpec k t ht).1
  valid k t ht hv hf := by
    change RedBlack.Valid (forget (insert sizeSpec k t))
    rw [(insert_refines sizeSpec k t ht).2]
    exact RedBlack.Insertion.insert_valid k (forget t) hv hf
  keys k t ht := by
    change (RedBlack.inorder (forget (insert sizeSpec k t))).Perm _
    rw [(insert_refines sizeSpec k t ht).2]
    exact RedBlack.Insertion.insert_perm k (forget t)
  cost k t ht hv := by
    have e := congrArg RedBlack.Insertion.Result.visits (Insert.run_spec sizeSpec k t ht).2
    change (Insert.run sizeSpec k t).visits + 1 ≤ _
    change (Insert.run sizeSpec k t).visits = _ at e
    rw [e, RedBlack.size_inorder]
    exact Nat.add_le_add_right (RedBlack.Insertion.visits_logarithmic k (forget t) hv) 1

def cachedErase : EraseEngine ℕ where
  eraseAtKey k t :=
    let out := Erase.run sizeSpec k t
    (paint .black out.residual.tree, out.visits + 1)
  consistent k t ht := (erase_refines sizeSpec k t ht).1
  valid k t ht hv := by
    change RedBlack.Valid (forget (erase sizeSpec k t))
    rw [(erase_refines sizeSpec k t ht).2]
    exact RedBlack.Delete.erase_valid k hv
  keys k t ht hv := by
    change RedBlack.inorder (forget (erase sizeSpec k t)) = _
    rw [(erase_refines sizeSpec k t ht).2]
    exact RedBlack.Delete.erase_keys k (forget t) hv.1
  cost k t ht hv := by
    have e := congrArg RedBlack.Delete.Run.visits (Erase.run_spec sizeSpec k t ht).2
    change (Erase.run sizeSpec k t).visits + 1 ≤ _
    change (Erase.run sizeSpec k t).visits = _ at e
    rw [e, RedBlack.size_inorder]
    exact Nat.add_le_add_right (RedBlack.Delete.erase_log_visits k hv) 1

/-- The order-statistic version of Josephus. Returns the order and charged work,
including building the initial augmented tree. -/
def fast (n m : ℕ) := ranked cachedInsert cachedErase n m

theorem fast_correct (n m : ℕ) : (fast n m).1 = circle m n (people n) := by
  rw [fast, ranked_correct, linked_correct]

theorem fast_work (n m : ℕ) : (fast n m).2 ≤ n * (6 * Nat.log 2 (n+1) + 3) :=
  ranked_work cachedInsert cachedErase n m

theorem fast_perm (n m : ℕ) : (fast n m).1.Perm (people n) := by
  rw [fast_correct]
  exact circle_perm m n (people n) (by simp [people])

theorem fast_example : (fast 7 3).1 = [3,6,2,7,5,1,4] := by
  rw [fast_correct, ← linked_correct]
  exact linked_example

end CLRS.Augment.Josephus
