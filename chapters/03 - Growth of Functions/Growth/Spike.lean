import Growth.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter

namespace CLRS.Growth
noncomputable section

/-- Problem 3-3(b). A single witness works for any finite collection of
eventually positive functions. Alternating zero and a multiple of the sum
of absolute values keeps the witness nonnegative on every input size. -/
theorem finite_incomparable {ι : Type*} [Fintype ι] (g : ι → ℕ → ℝ)
    (hp : ∀ i, ∀ᶠ n in atTop, 0 < g i n) :
    ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧ ∀ i, ¬ BigO f (g i) ∧ ¬ BigOmega f (g i) := by
  let f (n : ℕ) := if n % 2 = 0 then (0 : ℝ) else n * ∑ i, |g i n|
  refine ⟨f, fun n => ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · rintro ⟨c, _, h⟩
    have hc : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and ((hp i).and hc))
    let n := 2 * N + 1
    obtain ⟨⟨_,hu⟩,hi,ht⟩ := hN n (by unfold n; omega)
    rw [show f n = (n : ℝ) * ∑ j, |g j n| from if_neg (by unfold n; omega)] at hu
    have hs : |g i n| ≤ ∑ j, |g j n| :=
      Finset.single_le_sum (f := fun j => |g j n|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    exact (not_lt_of_ge hu) ((mul_lt_mul_of_pos_right ht hi).trans_le
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) (Nat.cast_nonneg n)))
  · rintro ⟨c, hc, h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hp i))
    obtain ⟨⟨_,hl⟩,hi⟩ := hN (2 * N) (by omega)
    rw [show f (2 * N) = 0 from if_pos (by omega)] at hl
    exact (not_lt_of_ge hl) (mul_pos hc hi)

end
end CLRS.Growth
