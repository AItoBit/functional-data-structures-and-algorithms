import LinearProgramming
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Sum.Order

open CLRS.LinearProgramming

local instance : LinearOrder (Fin 1 ⊕ Fin 1) :=
  inferInstanceAs (LinearOrder (Fin 1 ⊕ₗ Fin 1))

/-- Maximize 2x subject to x ≤ 3 and x ≥ 0. -/
def oneVariable : Program (Fin 1) (Fin 1) ℚ :=
  ⟨fun _ _ => 1,fun _ => 3,fun _ => 2⟩

/-- info: some (3, 6) -/
#guard_msgs in
#eval match iterate 3 (initial oneVariable) with
  | .optimum d => some (d.basicPoint (Sum.inl 0),d.v)
  | _ => none
