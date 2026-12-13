import Growth.Slow
import Growth.Fast
import Growth.Factorial
import Growth.Notation
import Growth.Spike

/-! # Problem 3-3. Ordering by growth

Each pair contains a class number and a function. Class 1 grows fastest.
The final relation is proved for every pair in the list, including all ties.
The factorial of a binary logarithm uses the ceiling from Exercise 3.2-4.
-/
open Real Asymptotics Filter
noncomputable section
namespace CLRS.Growth.Ranking

abbrev Entry := ℕ × (ℕ → ℝ)

def entries : List Entry := [
  (1,  fun n => (2 : ℝ) ^ (2 ^ (n + 1) : ℕ)),
  (2,  fun n => (2 : ℝ) ^ (2 ^ n : ℕ)),
  (3,  fun n => ((n + 1).factorial : ℝ)),
  (4,  fun n => (n.factorial : ℝ)),
  (5,  fun n => (exp 1) ^ n),
  (6,  fun n => (n : ℝ) * (2 : ℝ) ^ n),
  (7,  fun n => (2 : ℝ) ^ n),
  (8,  fun n => (3 / 2 : ℝ) ^ n),
  (9,  fun n => (n : ℝ) ^ logb 2 (logb 2 n)),
  (9,  fun n => (logb 2 n) ^ logb 2 n),
  (10, fun n => (⌈logb 2 n⌉₊.factorial : ℝ)),
  (11, fun n => (n : ℝ) ^ 3),
  (12, fun n => (n : ℝ) ^ 2),
  (12, fun n => (4 : ℝ) ^ logb 2 n),
  (13, fun n => (n : ℝ) * logb 2 n),
  (13, fun n => logb 2 n.factorial),
  (14, fun n => (n : ℝ)),
  (14, fun n => (2 : ℝ) ^ logb 2 n),
  (15, fun n => (√(2 : ℝ)) ^ logb 2 n),
  (16, fun n => (2 : ℝ) ^ √(2 * logb 2 n)),
  (17, fun n => (logb 2 n) ^ 2),
  (18, fun n => log n),
  (19, fun n => √(logb 2 n)),
  (20, fun n => log (log n)),
  (21, fun n => (2 : ℝ) ^ logStar n),
  (22, fun n => (logStar n : ℝ)),
  (22, fun n => (logStar (logb 2 n) : ℝ)),
  (23, fun n => logb 2 (logStar n)),
  (24, fun _ => 1),
  (24, fun n => (n : ℝ) ^ (1 / logb 2 n))]

theorem counts : entries.length = 30 ∧ ((entries.map Prod.fst).eraseDups).length = 24 :=
  ⟨rfl, by decide⟩

private def Rel (a b : Entry) : Prop :=
  (a.1 = b.1 ∧ a.2 =Θ[atTop] b.2) ∨ (a.1 < b.1 ∧ b.2 =o[atTop] a.2)

private instance : IsTrans Entry Rel where
  trans a b c h k := by
    rcases h with ⟨e,h⟩ | ⟨e,h⟩ <;> rcases k with ⟨d,k⟩ | ⟨d,k⟩
    · exact .inl ⟨e.trans d, h.trans k⟩
    · exact .inr ⟨by omega, k.trans_isTheta h.symm⟩
    · exact .inr ⟨by omega, k.symm.trans_isLittleO h⟩
    · exact .inr ⟨e.trans d, k.trans h⟩

private theorem adjacent : entries.Chain' Rel := by
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hpow : (fun n : ℕ => (2:ℝ)^n) =o[atTop] (fun n : ℕ => (n:ℝ)*2^n) := by
    simpa only [one_mul] using (oneLittle Ntop).mul_isBigO (isBigO_refl (fun n : ℕ => (2:ℝ)^n) atTop)
  have hcub : (fun n : ℕ => (n:ℝ)^3) =o[atTop] (fun n : ℕ => (⌈logb 2 n⌉₊.factorial : ℝ)) := by
    simpa only [rpow_natCast] using rpow_little_lg_factorial (↑(3:ℕ))
  have hsq : (fun n : ℕ => (n:ℝ)^2) =o[atTop] (fun n : ℕ => (n:ℝ)^3) := by
    simpa only [rpow_natCast] using smallerPower (a := ↑(2:ℕ)) (b := ↑(3:ℕ)) (by norm_num)
  simp only [entries, List.chain'_cons, List.chain'_singleton, and_true]
  exact ⟨.inr ⟨by decide, double_little_next⟩,
    .inr ⟨by decide, succ_little_double⟩,
    .inr ⟨by decide, factorial_little_succ⟩,
    .inr ⟨by decide, pow_little_factorial _ he⟩,
    .inr ⟨by decide, scaled_little_exp⟩,
    .inr ⟨by decide, hpow⟩,
    .inr ⟨by decide, geometric_little_pow⟩,
    .inr ⟨by decide, quasi_little_geometric⟩,
    .inl ⟨rfl, quasiIdentity.symm.isTheta⟩,
    .inr ⟨by decide, lg_factorial_little_quasi.trans_eventuallyEq quasiIdentity.symm⟩,
    .inr ⟨by decide, hcub⟩,
    .inr ⟨by decide, hsq⟩,
    .inl ⟨rfl, fourSquare.symm.isTheta⟩,
    .inr ⟨by decide, nLogNLittleSquare.trans_eventuallyEq fourSquare.symm⟩,
    .inl ⟨rfl, lg_factorial_theta.symm⟩,
    .inr ⟨by decide, linearLittleNLogN.trans_isTheta lg_factorial_theta.symm⟩,
    .inl ⟨rfl, binaryLinear.symm.isTheta⟩,
    .inr ⟨by decide, sqrtLittleLinear.trans_eventuallyEq binaryLinear.symm⟩,
    .inr ⟨by decide, expRootLittleSqrt⟩,
    .inr ⟨by decide, lgSqLittleExpRoot⟩,
    .inr ⟨by decide, logLittleLgSq⟩,
    .inr ⟨by decide, rootLittleLog⟩,
    .inr ⟨by decide, logLogLittleRoot⟩,
    .inr ⟨by decide, powStarLittleLogLog⟩,
    .inr ⟨by decide, starLittlePow⟩,
    .inl ⟨rfl, logStar_lg_theta.symm⟩,
    .inr ⟨by decide, exercise_3_2_5⟩,
    .inr ⟨by decide, oneLittle logStop⟩,
    .inl ⟨rfl, (isTheta_const_const one_ne_zero (by norm_num : (2:ℝ) ≠ 0)).trans_eventuallyEq
      invLgPower.symm⟩⟩

theorem positive {a : Entry} (ha : a ∈ entries) : ∀ᶠ n in atTop, 0 < a.2 n := by
  have hll : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp Ntop)
  have hs : Tendsto (fun n : ℕ => logStar (logb 2 n)) atTop atTop :=
    tendsto_logStar.comp Ltop
  filter_upwards [Ntop.eventually_gt_atTop 1, Ltop.eventually_gt_atTop 0,
    hll.eventually_gt_atTop 0, logStop.eventually_gt_atTop 0,
    Stop.eventually_gt_atTop 0, hs.eventually_gt_atTop 0] with n hn hl hll' hls hsn hsl
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hnlog := log_pos hn
  have hnf : 1 < (n.factorial : ℝ) := hn.trans_le (by exact_mod_cast Nat.self_le_factorial n)
  have hfl : 0 < logb 2 n.factorial := logb_pos (by norm_num) hnf
  have hf : 0 < ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf' : 0 < (⌈logb 2 n⌉₊.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals first | assumption | positivity

/-- All 435 ordered pairs. Different class numbers imply strict domination,
and equality of class numbers is equivalent to a tight bound. -/
theorem ordering :
    entries.Pairwise fun a b =>
      BigOmega a.2 b.2 ∧ (a.1 = b.1 ↔ BigTheta a.2 b.2) ∧
        (a.1 < b.1 ↔ LittleOmega a.2 b.2) := by
  refine (List.chain'_iff_pairwise.mp adjacent).imp_of_mem ?_
  intro a b ha hb h
  have pa := positive ha
  have pb := positive hb
  have na := pa.mono fun _ h => h.le
  have nb := pb.mono fun _ h => h.le
  rcases h with ⟨e,h⟩ | ⟨e,h⟩
  · have t := (BigTheta.iff_isTheta na nb).mpr h
    refine ⟨(bigTheta_iff.mp t).2, iff_of_true e t, iff_of_false (not_lt.mpr e.ge) ?_⟩
    intro w
    exact ((LittleO.iff_isLittleO nb pa).mp (littleO_iff_littleOmega.mpr w)).not_isBigO
      (pb.mono fun _ p => p.ne').frequently h.isBigO
  · have w := littleO_iff_littleOmega.mp ((LittleO.iff_isLittleO nb pa).mpr h)
    refine ⟨bigO_iff_bigOmega.mp ((BigO.iff_isBigO nb na).mpr h.isBigO),
      iff_of_false e.ne ?_, iff_of_true e w⟩
    intro t
    exact h.not_isBigO (pb.mono fun _ p => p.ne').frequently
      ((BigTheta.iff_isTheta na nb).mp t).isBigO

/-- The same function is incomparable to every entry. -/
theorem simultaneous_witness :
    ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧ ∀ a ∈ entries, ¬ BigO f a.2 ∧ ¬ BigOmega f a.2 := by
  obtain ⟨f,hn,h⟩ := finite_incomparable (fun i : Fin entries.length => (entries.get i).2)
    (fun i => positive (List.get_mem entries i))
  refine ⟨f, hn, fun a ha => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact h i

end CLRS.Growth.Ranking
