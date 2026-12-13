import Prob.Indicators
import Prob.Streak

/-! # The uniform model for fair coin paths
The recursive average is exactly the finite average over all 2^n words. -/

namespace CLRS.Prob.Streak
open Finset
noncomputable section

theorem uniform (n : ℕ) (f : Obs) :
    avg n f = Indicators.avg (fun w : Fin n → Bool => f (List.ofFn w)) := by
  induction n generalizing f with
  | zero => simp [avg, Indicators.avg]
  | succ n ih =>
    rw [avg, ih, ih]
    unfold Indicators.avg
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool))
      (fun w => f (List.ofFn w)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    ring

theorem uniform_tail (n k : ℕ) :
    tail n k = Indicators.prob (fun w : Fin n → Bool => k ≤ longest (List.ofFn w)) := by
  rw [tail, uniform]
  simp only [Indicators.prob, Indicators.bit_ite, hit]

end
end CLRS.Prob.Streak
