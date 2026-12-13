import MatrixOperations
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

open CLRS.MatrixOperations
open CLRS.Multithreaded.MatrixElimination

def lowerThree (i j : ℕ) : ℚ :=
  match i,j with
  | 0,0 | 1,1 | 2,2 => 1
  | 1,0 => 4
  | 2,0 => 6
  | 2,1 => 5
  | _,_ => 0

def rhsThree (i : ℕ) : ℚ := if i=0 then 3 else if i=1 then 14 else 7

/-- info: [3, 2, -21] -/
#guard_msgs in
#eval (List.range 3).map (solveLower lowerThree rhsThree 3)

def triFive : Tridiagonal.System ℚ :=
  ⟨fun _ => 1,fun i => if i=0 then 1 else 2,fun _ => 1,fun _ => 1⟩

/-- info: [3, -2, 2, -1, 1] -/
#guard_msgs in
#eval (List.range 5).map (triFive.solve 5)
