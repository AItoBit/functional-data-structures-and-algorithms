import Augment.Josephus
import Augment.OrderStatistics

namespace CLRS.Augment.Josephus

open CLRS.Augment.OrderStatistics

/-- Order-statistic deletion with refinement and a charged local update
budget. The callback computes the new tree and its work together. -/
structure EraseEngine (α : Type*) [LinearOrder α] where
  eraseAtKey : α → OTree α → OTree α × ℕ
  consistent : ∀ k t, Sound t → Sound (eraseAtKey k t).1
  valid : ∀ k t, Sound t → RedBlack.Valid (forget t) → RedBlack.Valid (forget (eraseAtKey k t).1)
  keys : ∀ k t, Sound t → RedBlack.Valid (forget t) → contents (eraseAtKey k t).1 = (contents t).erase k
  cost : ∀ k t, Sound t → RedBlack.Valid (forget t) →
    (eraseAtKey k t).2 ≤ 2 * Nat.log 2 ((contents t).length + 1) + 1

/-- One rank selection and one cached red-black deletion per removal.
The integer start is allowed to equal the new size after removing the last
key. The next modulo operation performs the wraparound. -/
def treeRun [LinearOrder α] (ops : EraseEngine α) (m : ℕ) :
    ℕ → OTree α → ℕ → List α × ℕ
  | 0, _, _ => ([],0)
  | n+1, t, start =>
    let j := (start+(m-1)) % cachedSize t
    let selected := select t j
    match selected.1 with
    | none => ([], selected.2)
    | some x =>
      let erased := ops.eraseAtKey x t
      let out := treeRun ops m n erased.1 j
      (x :: out.1, selected.2 + erased.2 + 1 + out.2)

theorem erase_eq_eraseIdx_of_get [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (i : ℕ) (x : α) (h : xs[i]? = some x) :
    xs.erase x = xs.eraseIdx i := by
  have hi := List.getElem?_eq_some_iff.mp h
  obtain ⟨hl, he⟩ := hi
  rw [← he, nd.erase_getElem i hl]

theorem treeRun_correct [LinearOrder α] (ops : EraseEngine α) (m n : ℕ)
    (t : OTree α) (start : ℕ) (ht : Sound t) (hv : RedBlack.Valid (forget t)) :
    (treeRun ops m n t start).1 = indexed m n (contents t) start := by
  induction n generalizing t start with
  | zero => rfl
  | succ n ih =>
    rw [treeRun, indexed, size_length t ht]
    let j := (start+(m-1)) % (contents t).length
    have hc := select_correct t ht j
    change (match (select t j).1 with
      | none => ([], (select t j).2)
      | some x =>
        let e := ops.eraseAtKey x t
        let r := treeRun ops m n e.1 j
        (x :: r.1, (select t j).2 + e.2+1+r.2)).1 =
      (match (contents t)[j]? with
      | none => []
      | some x => x :: indexed m n ((contents t).eraseIdx j) j)
    rw [hc]
    cases e : (contents t)[j]? with
    | none => rfl
    | some x =>
      let u := ops.eraseAtKey x t
      have keys : contents u.1 = (contents t).eraseIdx j :=
        (ops.keys x t ht hv).trans (erase_eq_eraseIdx_of_get _ hv.1.nodup j x e)
      change x :: (treeRun ops m n u.1 j).1 = x :: indexed m n ((contents t).eraseIdx j) j
      rw [ih u.1 j (ops.consistent x t ht) (ops.valid x t ht hv), keys]

theorem select_log [LinearOrder α] (t : OTree α) (i : ℕ) (hv : RedBlack.Valid (forget t)) :
    (select t i).2 ≤ 2 * Nat.log 2 ((contents t).length + 1) := by
  rw [RedBlack.size_inorder]
  exact (select_cost t i).trans (RedBlack.height_bound hv)

theorem treeRun_work [LinearOrder α] (ops : EraseEngine α) (m n bound : ℕ)
    (t : OTree α) (start : ℕ) (ht : Sound t) (hv : RedBlack.Valid (forget t))
    (hb : (contents t).length ≤ bound) :
    (treeRun ops m n t start).2 ≤ n * (4 * Nat.log 2 (bound+1)+2) := by
  induction n generalizing t start with
  | zero => simp [treeRun]
  | succ n ih =>
    rw [treeRun, Nat.succ_mul]
    let j := (start+(m-1)) % cachedSize t
    have hs := select_log t j hv
    have hlog : Nat.log 2 ((contents t).length+1) ≤ Nat.log 2 (bound+1) :=
      Nat.log_mono_right (by omega)
    change (match (select t j).1 with
      | none => ([], (select t j).2)
      | some x =>
        let e := ops.eraseAtKey x t
        let r := treeRun ops m n e.1 j
        (x :: r.1, (select t j).2 + e.2+1+r.2)).2 ≤ _
    cases e : (select t j).1 with
    | none => simp only []; omega
    | some x =>
      let u := ops.eraseAtKey x t
      have hk : (contents u.1).length ≤ bound := by
        rw [ops.keys x t ht hv]
        exact (List.erase_sublist.length_le).trans hb
      have hd := ops.cost x t ht hv
      have hr := ih u.1 j (ops.consistent x t ht) (ops.valid x t ht hv) hk
      change (select t j).2 + u.2 + 1 + (treeRun ops m n u.1 j).2 ≤ _
      change u.2 ≤ _ at hd
      omega

theorem treeRun_josephus (ops : EraseEngine ℕ) (m n : ℕ) (t : OTree ℕ)
    (keys : contents t = people n) (ht : Sound t) (hv : RedBlack.Valid (forget t)) :
    (treeRun ops m n t 0).1 = (linked n m).1 ∧
      (treeRun ops m n t 0).2 ≤ n * (4 * Nat.log 2 (n+1) + 2) := by
  constructor
  · rw [treeRun_correct ops m n t 0 ht hv, keys, indexed_linked]
  · exact treeRun_work ops m n n t 0 ht hv (by simp [keys, people])

end CLRS.Augment.Josephus
