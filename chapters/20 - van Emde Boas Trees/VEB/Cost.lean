import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace CLRS.VEB.Cost

def lower (bits : ℕ) : ℕ := bits / 2
def upper (bits : ℕ) : ℕ := (bits + 1) / 2

theorem lower_upper (bits : ℕ) : lower bits + upper bits = bits := by
  unfold lower upper
  omega

theorem lower_le_upper (bits : ℕ) : lower bits ≤ upper bits := by
  unfold lower upper
  omega

theorem upper_lt {bits : ℕ} (h : 1 < bits) : upper bits < bits := by
  unfold upper
  omega

/-- A trace can recurse into either a cluster or a summary. Local work
includes any additional visit that terminates immediately. -/
inductive Trace : ℕ → ℕ → Prop
  | immediate (bits : ℕ) : Trace bits 1
  | recur (bits child work : ℕ) (hb : 1 < bits) (hc : child ≤ upper bits)
      (rest : Trace child work) : Trace bits (work + 1)

theorem trace_bound (h : Trace bits work) (layers : ℕ) (width : bits ≤ 2 ^ layers) :
    work ≤ layers + 1 := by
  induction layers generalizing bits work with
  | zero =>
    cases h with
    | immediate => simp
    | recur b c w hb hc rest => omega
  | succ layers ih =>
    cases h with
    | immediate => omega
    | recur b c w hb hc rest =>
      rw [pow_succ] at width
      unfold upper at hc
      have hw : c ≤ 2^layers := by omega
      exact Nat.succ_le_succ (ih rest hw)

theorem trace_bits (h : Trace bits work) :
    work ≤ Nat.clog 2 bits + 1 :=
  trace_bound h _ (Nat.le_pow_clog (by decide) bits)

theorem trace_universe (h : Trace bits work) :
    work ≤ Nat.clog 2 (Nat.log 2 (2 ^ bits)) + 1 := by
  rw [Nat.log_pow (by decide : 1 < (2 : ℕ))]
  exact trace_bits h

/-- Initialization fitting within one per-operation budget adds at most
one copy of that budget to the amortized cost. -/
theorem amortize_creation (create actual operations perOperation : ℕ)
    (build : create ≤ operations * perOperation)
    (run : actual ≤ operations * perOperation) :
    create + actual ≤ operations * (2 * perOperation) := by
  rw [Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_two]
  omega

theorem creation_lower_bound {build actual operations perOperation : ℕ}
    (h : build + actual ≤ operations * perOperation) :
    build ≤ operations * perOperation := by omega

/-- Exercise 20.3-6 for a full initialization costing one unit per key
position. -/
def minimumOperations (bits : ℕ) : ℕ :=
  (2^bits + Nat.clog 2 bits) / (Nat.clog 2 bits + 1)

theorem minimumOperations_iff (bits operations : ℕ) :
    minimumOperations bits ≤ operations ↔
      2^bits ≤ operations * (Nat.clog 2 bits + 1) := by
  let c := Nat.clog 2 bits + 1
  change (2^bits+(c-1))/c ≤ operations ↔ 2^bits ≤ operations*c
  have hc : 0 < c := by simp [c]
  rw [Nat.div_le_iff_le_mul hc]
  omega

end CLRS.VEB.Cost
