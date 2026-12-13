import Augment.Insert
import Augment.Erase

namespace CLRS.Augment

def Valid [LT α] (s : Spec α β) (t : Tree α β) :=
  Consistent s t ∧ RedBlack.Valid (forget t)

theorem empty_valid [LT α] (s : Spec α β) : Valid s .empty :=
  ⟨trivial, List.Pairwise.nil, rfl, 0, .empty⟩

theorem insert_valid [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Valid s t) (fresh : k ∉ RedBlack.inorder (forget t)) :
    Valid s (insert s k t) := by
  obtain ⟨hc,eq⟩ := insert_refines s k t h.1
  refine ⟨hc, ?_⟩
  rw [eq]
  exact RedBlack.Insertion.insert_valid k _ h.2 fresh

theorem erase_valid [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Valid s t) : Valid s (erase s k t) := by
  obtain ⟨hc,eq⟩ := erase_refines s k t h.1
  refine ⟨hc, ?_⟩
  rw [eq]
  exact RedBlack.Delete.erase_valid k h.2

theorem insert_keys [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Consistent s t) :
    (RedBlack.inorder (forget (insert s k t))).Perm (k :: RedBlack.inorder (forget t)) := by
  rw [(insert_refines s k t h).2]
  exact RedBlack.Insertion.insert_perm k _

theorem erase_keys [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Valid s t) :
    RedBlack.inorder (forget (erase s k t)) = (RedBlack.inorder (forget t)).erase k := by
  rw [(erase_refines s k t h.1).2]
  exact RedBlack.Delete.erase_keys k _ h.2.1

theorem insert_visits [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Valid s t) :
    (Insert.run s k t).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget t) + 1) := by
  have eq := congrArg RedBlack.Insertion.Result.visits (Insert.run_spec s k t h.1).2
  change (Insert.run s k t).visits = _ at eq
  rw [eq]
  exact RedBlack.Insertion.visits_logarithmic k _ h.2

theorem erase_visits [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Valid s t) :
    (Erase.run s k t).visits ≤ 2 * Nat.log 2 (RedBlack.size (forget t) + 1) := by
  have eq := congrArg RedBlack.Delete.Run.visits (Erase.run_spec s k t h.1).2
  change (Erase.run s k t).visits = _ at eq
  rw [eq]
  exact RedBlack.Delete.erase_log_visits k h.2

/-- A visit is charged for its local balance operation. Each local branch
uses at most five smart constructors, and recoloring reuses its summary. -/
def updateAllowance (visits : ℕ) := 5 * (visits + 1)

theorem update_allowance [LinearOrder α] (s : Spec α β) (k : α) (t : Tree α β)
    (h : Valid s t) :
    updateAllowance (Insert.run s k t).visits ≤ 5 * (2 * Nat.log 2 (RedBlack.size (forget t) + 1) + 1) ∧
    updateAllowance (Erase.run s k t).visits ≤ 5 * (2 * Nat.log 2 (RedBlack.size (forget t) + 1) + 1) := by
  exact ⟨Nat.mul_le_mul_left _ (Nat.succ_le_succ (insert_visits s k t h)),
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (erase_visits s k t h))⟩

end CLRS.Augment
