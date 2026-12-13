import Divide.PowerCases

/-!
# Applying the master theorem

Here `Rec a b q T f` includes the eventual equation T(n) = a T(q(n)) + f(n)
and allows a bounded error in q(n) relative to n/b. In particular all these
corollaries apply with either a floor or a ceiling. For subproblems of
size 7n/10 the divisor b is 10/7.
-/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Master.Applications

variable {q : ℕ → ℕ} {T f : Cost}

private theorem zeroPower : power 0 = (fun _ => 1) := by
  funext n
  exact rpow_zero _

private theorem linear : power 1 = (fun n : ℕ => (n : ℝ)) := by
  funext n
  exact rpow_one _

private theorem square : power 2 = (fun n : ℕ => (n : ℝ)^2) := by
  funext n
  exact rpow_two _

private theorem half : power (1/2) = (fun n : ℕ => √(n:ℝ)) := by
  funext n
  exact (Real.sqrt_eq_rpow _).symm

private theorem logPower {a b k : ℝ} (hb : 1 < b) (he : b^k = a) : logb b a = k := by
  rw [← he, logb_rpow (zero_lt_one.trans hb) hb.ne']

private theorem fourHalf : (4:ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num

private theorem logFour : logb 2 4 = 2 :=
  logPower (by norm_num) (by rw [rpow_two]; norm_num)

/-! ## Worked examples in §§4.4–4.5 -/

/-- The root accounts for a constant fraction of the total work. -/
theorem threeQuartersSquare (r : Rec 3 4 q T f)
    (h : f =Θ[atTop] (fun n : ℕ => (n:ℝ)^2)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  rw [← square] at h ⊢
  exact r.rootCase (by norm_num) (by rw [rpow_two]; norm_num) h

theorem nineThirds (r : Rec 9 3 q T (fun n => (n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  have he : logb 3 9 = 2 := logPower (by norm_num) (by rw [rpow_two]; norm_num)
  rw [← square, ← he]
  exact r.leafCase (p := 1) (by rw [rpow_one]; norm_num) (by rw [linear]; exact isBigO_refl _ _)

private theorem constantToll {b : ℝ} (r : Rec 1 b q T f)
    (hf : f =Θ[atTop] (fun _ => (1:ℝ))) : T =Θ[atTop] lg := by
  rw [← zeroPower] at hf
  simpa only [zeroPower, Pi.mul_def, one_mul] using r.tieCase (rpow_zero _) hf

theorem twoThirds (r : Rec 1 (3/2) q T (fun _ => 1)) :
    T =Θ[atTop] lg := constantToll r isTheta_rfl

theorem threeQuartersLog (r : Rec 3 4 q T (fun n => (n:ℝ) * lg n)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ) * lg n) := by
  simpa only [linear, Pi.mul_def] using r.rootLogCase (p := 1) zero_le_one
    (by rw [rpow_one]; norm_num) (by rw [linear]; exact isTheta_rfl)

/-- (4.4), (4.7) and the general version of Exercise 4.3-3. -/
theorem balancedHalves (r : Rec 2 2 q T f) (hf : f =Θ[atTop] (fun n => (n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ) * lg n) := by
  rw [← linear] at hf
  simpa only [linear, Pi.mul_def] using r.tieCase (rpow_one 2) hf

/-- (4.17). Eight recursive matrix products. -/
theorem eightProducts (r : Rec 8 2 q T f) (hf : f =Θ[atTop] (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^3) := by
  rw [← square] at hf
  have he : logb 2 8 = ((3 : ℕ) : ℝ) := logPower (by norm_num) (by rw [rpow_natCast]; norm_num)
  have he' : power (↑(3:ℕ)) = (fun n : ℕ => (n:ℝ)^3) := by
    funext n
    exact rpow_natCast _ _
  simpa only [he, he'] using
    r.leafCase (p := 2) (by rw [rpow_two]; norm_num) hf.isBigO

/-- (4.18). Strassen's seven products and Problem 4-1(e). -/
theorem sevenProducts (r : Rec 7 2 q T f) (hf : f =Θ[atTop] (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] power (logb 2 7) := by
  rw [← square] at hf
  exact r.leafCase (p := 2) (by rw [rpow_two]; norm_num) hf.isBigO

/-! ## Exercises 4.4-1, 4.4-2, 4.4-3, 4.4-7 -/

theorem tree1 (r : Rec 3 2 q T (fun n => (n:ℝ))) :
    T =Θ[atTop] power (logb 2 3) :=
  r.leafCase (p := 1) (by rw [rpow_one]; norm_num) (by rw [linear]; exact isBigO_refl _ _)

theorem tree2 (r : Rec 1 2 q T (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  rw [← square] at r ⊢
  exact r.rootCase (by norm_num) (by rw [rpow_two]; norm_num) isTheta_rfl

/-- 4.4-7 works for every fixed linear coefficient. -/
theorem tree7 (c : ℝ) (r : Rec 4 2 q T (fun n => c * (n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  rw [← square, ← logFour]
  exact r.leafCase (p := 1) (by rw [rpow_one]; norm_num)
    (by rw [linear]; exact (isBigO_refl _ _).const_mul_left c)

/-- 4.4-3. The translated argument can be used without a monotonicity assumption. -/
theorem tree3 (ht : positive T) (h : ∀ᶠ n in atTop, T n = 4 * T (n/2 + 2) + (n:ℝ)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  have split : Split 2 (fun n => n/2 + 2) := by
    refine ⟨by norm_num, 2, by norm_num, ?_⟩
    filter_upwards with n
    have hu : 2 * ((n/2 : ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have hl : (n:ℝ) ≤ 2 * ((n/2 : ℕ):ℝ) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  apply tree7 1 (q := fun n => n/2 + 2)
  exact ⟨split, by norm_num, ht, Eventually.of_forall fun _ => by positivity,
    by simpa only [one_mul] using h⟩

/-! ## Exercises 4.5-1 and 4.5-3 -/

theorem quarters_a (r : Rec 2 4 q T (fun _ => 1)) :
    T =Θ[atTop] (fun n : ℕ => √(n:ℝ)) := by
  rw [← half, ← logPower (by norm_num : (1:ℝ)<4) fourHalf]
  exact r.leafCase (p := 0) (by rw [rpow_zero]; norm_num) (by rw [zeroPower]; exact isBigO_refl _ _)

/-- Also Problem 4-1(f). -/
theorem quarters_b (r : Rec 2 4 q T (fun n => √(n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => √(n:ℝ) * lg n) := by
  simpa only [half, Pi.mul_def] using r.tieCase fourHalf (by rw [half])

theorem quarters_c (r : Rec 2 4 q T (fun n => (n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)) := by
  rw [← linear] at r ⊢
  exact r.rootCase zero_le_one (by rw [rpow_one]; norm_num) isTheta_rfl

theorem quarters_d (r : Rec 2 4 q T (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  rw [← square] at r ⊢
  exact r.rootCase (by norm_num) (by rw [rpow_two]; norm_num) isTheta_rfl

theorem binarySearch (r : Rec 1 2 q T f) (hf : f =Θ[atTop] (fun _ => (1:ℝ))) :
    T =Θ[atTop] lg := constantToll r hf

/-! ## Problem 4-1(a–f) -/

theorem problem1a (r : Rec 2 2 q T (fun n => (n:ℝ)^4)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^4) := by
  have he : power (↑(4:ℕ)) = (fun n : ℕ => (n:ℝ)^4) := by
    funext n
    exact rpow_natCast _ _
  rw [← he] at r ⊢
  exact r.rootCase (by norm_num) (by rw [rpow_natCast]; norm_num) isTheta_rfl

theorem problem1b (r : Rec 1 (10/7) q T (fun n => (n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)) := by
  rw [← linear] at r ⊢
  exact r.rootCase zero_le_one (by rw [rpow_one]; norm_num) isTheta_rfl

theorem problem1c (r : Rec 16 4 q T (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2 * lg n) := by
  simpa only [square, Pi.mul_def] using r.tieCase (p := 2) (by rw [rpow_two]; norm_num)
    (by rw [square])

theorem problem1d (r : Rec 7 3 q T (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  rw [← square] at r ⊢
  exact r.rootCase (by norm_num) (by rw [rpow_two]; norm_num) isTheta_rfl

theorem problem1e (r : Rec 7 2 q T (fun n => (n:ℝ)^2)) :
    T =Θ[atTop] power (logb 2 7) := sevenProducts r isTheta_rfl

theorem problem1f (r : Rec 2 4 q T (fun n => √(n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => √(n:ℝ) * lg n) := quarters_b r

/-! ## Problem 4-3(a,c) -/

/-- Pick a power strictly between 1 and log₃ 4 to absorb the logarithm. -/
theorem problem3a (r : Rec 4 3 q T (fun n => (n:ℝ) * lg n)) :
    T =Θ[atTop] power (logb 3 4) := by
  have h : 1 < logb 3 4 := (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr
    (by rw [rpow_one]; norm_num)
  let ε := (logb 3 4 - 1)/2
  have he : 0 < ε := by unfold ε; linarith
  have hl : lg =o[atTop] power ε := by
    unfold lg power
    simpa only [logb,div_eq_inv_mul,Function.comp_def] using
      ((isLittleO_log_rpow_atTop he).comp_tendsto cast_top).const_mul_left (log 2)⁻¹
  apply r.leafCase (p := 1+ε)
  · apply (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mp
    unfold ε
    linarith
  refine ((isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul_isLittleO hl).isBigO.trans_eventuallyEq ?_
  filter_upwards [cast_top.eventually_gt_atTop 0] with n hn
  simp only [power, rpow_add hn, rpow_one]

theorem problem3c (r : Rec 4 2 q T (fun n => (n:ℝ)^2 * √(n:ℝ))) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2 * √(n:ℝ)) := by
  let p : ℝ := 2 + 1/2
  have h : 4 < (2:ℝ)^p := by
    unfold p
    rw [rpow_add (by norm_num : (0:ℝ)<2), rpow_two]
    have := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<1/2)
    linarith
  have he : (fun n : ℕ => (n:ℝ)^2 * √(n:ℝ)) =ᶠ[atTop] power p := by
    filter_upwards [cast_top.eventually_gt_atTop 0] with n hn
    simp only [power, p, rpow_add hn, rpow_two, sqrt_eq_rpow]
  exact (r.rootCase (by unfold p; norm_num) h he.isTheta).trans_eventuallyEq he.symm

end CLRS.Divide.Master.Applications
