import ComputationalGeometry.StickRemoval
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace CLRS.ComputationalGeometry.Sticks

namespace Removal
variable {α : Type} [DecidableEq α]
local instance : BEq (α × ℕ) := instBEqOfDecidableEq

/-- At each step, charge one scan for finding a zero row, one for erasing it,
and one for decrementing outgoing neighbors. All three are linear list scans. -/
def searchBudget (blocks : α → α → Bool) : ℕ → List (α × ℕ) → ℕ
  | _, [] => 0
  | 0, _::_ => 0
  | fuel+1, current@(_::_) =>
    match current.find? (fun r => r.2 == 0) with
    | none => current.length
    | some r => 3*current.length + searchBudget blocks fuel (remove blocks r current)

theorem searchBudget_bound (blocks : α → α → Bool) (fuel : ℕ) (rows : List (α × ℕ)) :
    searchBudget blocks fuel rows ≤ 3*rows.length*fuel := by
  induction fuel generalizing rows with
  | zero => cases rows <;> simp [searchBudget]
  | succ fuel ih =>
    cases rows with
    | nil => simp [searchBudget]
    | cons a rs =>
      let rows := a::rs
      rw [searchBudget]
      change (match rows.find? (fun r => r.2 == 0) with
        | none => rows.length
        | some r => 3*rows.length + searchBudget blocks fuel (remove blocks r rows)) ≤
        3*rows.length*(fuel+1)
      cases choice : rows.find? (fun r => r.2 == 0) with
      | none =>
        change rows.length ≤ 3*rows.length*(fuel+1)
        rw [Nat.mul_succ]
        omega
      | some r =>
        have len : (remove blocks r rows).length ≤ rows.length := by
          unfold remove
          rw [List.length_map]
          exact @List.length_erase_le _ _ _ _
        have bound := (ih (remove blocks r rows)).trans
          (Nat.mul_le_mul_right fuel (Nat.mul_le_mul_left 3 len))
        change 3*rows.length + searchBudget blocks fuel (remove blocks r rows) ≤
          3*rows.length*(fuel+1)
        rw [Nat.mul_succ,Nat.add_comm]
        exact Nat.add_le_add_right bound _

/-- Count comparisons and visits in the removal phase, plus the n by n
height tests used to build the initial indegrees. -/
def topologicalBudget (blocks : α → α → Bool) (inputs : List α) : ℕ :=
  inputs.length^2 + searchBudget blocks inputs.length (build blocks inputs)

theorem topologicalBudget_bound (blocks : α → α → Bool) (inputs : List α) :
    topologicalBudget blocks inputs ≤ 4*inputs.length^2 := by
  have b := searchBudget_bound blocks inputs.length (build blocks inputs)
  simp only [build,List.length_map] at b
  unfold topologicalBudget
  exact (Nat.add_le_add_left b _).trans_eq (by ring)
end Removal

def crossingSticks : Fin 3 → Stick ℚ
  | ⟨0,_⟩ => ⟨(0,0),(4,0),0,4,by decide +kernel⟩
  | ⟨1,_⟩ => ⟨(0,-1),(4,3),3,3,by decide +kernel⟩
  | ⟨2,_⟩ => ⟨(0,3),(4,-1),10,-2,by decide +kernel⟩

/-- The projections cross pairwise, with a cyclic above relation. -/
theorem crossingSticks_block :
    aboveTest (crossingSticks 1) (crossingSticks 0) = true ∧
    aboveTest (crossingSticks 2) (crossingSticks 1) = true ∧
    aboveTest (crossingSticks 0) (crossingSticks 2) = true := by decide +kernel

theorem crossingSticks_impossible : pickup crossingSticks = none := by decide +kernel

end CLRS.ComputationalGeometry.Sticks
