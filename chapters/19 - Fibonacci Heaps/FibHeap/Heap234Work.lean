import FibHeap.Heap234Delete
import FibHeap.Heap234Update
import Mathlib.Data.Nat.Log

namespace CLRS.FibHeap.Heap234

theorem height_log (t : Tree α h) : h ≤ Nat.log 2 (keys t).length :=
  Nat.le_log_of_pow_le (by decide) (leaf_bound t)

theorem read_length (t : Tree α h) (p : Handle) (k : α) (e : read t p = some k) :
    p.length = h := by
  fun_induction read t p <;> simp_all [read]

/-- Every path-following pass visits the leaf and its ancestors. Each node
requires a bounded number of child selections and cached-minimum updates. -/
def pathVisits (p : Handle) : Nat := p.length+1

theorem minimum_log [LinearOrder α] (t : Tree α h) (v : Valid t) :
    pathVisits (minimum t).1 ≤ 1 + Nat.log 2 (keys t).length := by
  unfold pathVisits
  rw [(minimum_spec t v).2.2]
  have h := height_log t
  omega

theorem handle_log (t : Tree α h) (p : Handle) (k : α) (e : read t p = some k) :
    pathVisits p ≤ 1 + Nat.log 2 (keys t).length := by
  unfold pathVisits
  rw [read_length t p k e]
  have h := height_log t
  omega

theorem twoPasses_log (t : Tree α h) (p : Handle) (k : α) (e : read t p = some k) :
    2 * pathVisits p ≤ 2 + 2 * Nat.log 2 (keys t).length := by
  have b := handle_log t p k e
  omega

def meldVisits (l r : Packed α) : Nat :=
  if le : l.1 ≤ r.1 then
    spineVisits (r.1-l.1) ((Nat.add_sub_of_le le).symm ▸ r.2)
  else
    spineVisits (l.1-r.1) ((Nat.add_sub_of_le (Nat.le_of_not_ge le)).symm ▸ l.2)

theorem meldVisits_eq (l r : Packed α) :
    meldVisits l r = 1 + (l.1-r.1) + (r.1-l.1) := by
  by_cases le : l.1 ≤ r.1
  · rw [meldVisits,dif_pos le,spineVisits_eq]
    omega
  · rw [meldVisits,dif_neg le,spineVisits_eq]
    omega

theorem meldVisits_log (l r : Packed α) :
    meldVisits l r ≤ 1 + Nat.log 2 ((keys l.2).length + (keys r.2).length) := by
  have left := (height_log l.2).trans (Nat.log_mono_right
    (Nat.le_add_right (keys l.2).length (keys r.2).length))
  have right := (height_log r.2).trans (Nat.log_mono_right
    (Nat.le_add_left (keys r.2).length (keys l.2).length))
  rw [meldVisits_eq]
  omega

end CLRS.FibHeap.Heap234
