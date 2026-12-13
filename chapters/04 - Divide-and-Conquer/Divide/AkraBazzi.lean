import Divide.Transform
import Divide.Exponent
import Divide.Integral

/-! # The Akra–Bazzi integral formula in the chapter notes

The normalized weights aᵢ bᵢ^p sum to one. Each branch removes a slice
of the integral with size comparable to the current toll after scaling.
Summing those slices gives the residual needed for induction. -/

open Real MeasureTheory Filter Asymptotics Finset
noncomputable section
namespace CLRS.Divide.Akra
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {a b : ι → ℝ} {T f : ℝ → ℝ} {p x₀ : ℝ}

private theorem System.residual (r : System a b T f x₀)
    (hp : ∑ i, a i * (b i)^p = 1) (hi : IntegrableToll p f) {x : ℝ} (hx : x₀ < x) :
    transform p f x - ∑ i, a i * transform p f (b i*x) =
      ∑ i, a i * b i^p * (x^p * ∫ t in (b i*x)..x, density p f t) := by
  have hx' := r.cutoff_ge.trans hx.le
  conv_lhs =>
    lhs
    rw [← one_mul (transform p f x), ← hp, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := r.child hx i
  have e := integral_split hi h.1 (show b i*x ≤ x by linarith [h.2])
  unfold transform
  rw [Real.mul_rpow (r.bPos i).le (zero_le_one.trans hx'), ← e]
  ring

/-- Equation (4.30). Real inputs and the integral from the notes are retained.
The only analytic side condition is local integrability of the displayed density. -/
theorem System.solution (r : System a b T f x₀)
    (hp : ∑ i, a i * (b i)^p = 1) (hi : IntegrableToll p f) :
    T =Θ[atTop] (fun x : ℝ => x^p * (1 + ∫ u in (1:ℝ)..x, f u / u^(p+1))) := by
  obtain ⟨L,U,hL,hU,hg⟩ := r.growth
  choose l u h using fun i => slice (p := p) (f := f) (r.bPos i) (r.bLt i) hL hU
  obtain ⟨j,_,hj⟩ := univ.exists_min_image l univ_nonempty
  obtain ⟨k,_,hk⟩ := univ.exists_max_image u univ_nonempty
  apply r.by_residual (transform_base r.nonneg hi r.cutoff_ge)
    (fun _ hx => transform_pos r.nonneg hx) (h j).1 (h k).2.1
  intro x hx
  have hx' := r.cutoff_ge.trans hx.le
  have hf := r.nonneg x hx'
  have step (i : ι) :
      l j * f x ≤ x^p * (∫ t in (b i*x)..x, density p f t) ∧
      x^p * (∫ t in (b i*x)..x, density p f t) ≤ u k * f x := by
    have hc := r.child hx i
    have hix : IntervalIntegrable (density p f) volume (b i*x) x := by
      apply (hi x hx').mono_set
      rw [Set.uIcc_of_le (by linarith [hc.2] : b i*x ≤ x), Set.uIcc_of_le hx']
      exact Set.Icc_subset_Icc hc.1 le_rfl
    have e := (h i).2.2 x (zero_lt_one.trans_le hx') hf (hg x hx i) hix
    exact ⟨(mul_le_mul_of_nonneg_right (hj i (mem_univ i)) hf).trans e.1,
      e.2.trans (mul_le_mul_of_nonneg_right (hk i (mem_univ i)) hf)⟩
  have hw (i : ι) : 0 ≤ a i * b i^p :=
    mul_nonneg (r.aPos i).le (Real.rpow_nonneg (r.bPos i).le _)
  rw [r.residual hp hi hx]
  constructor
  · rw [← one_mul (l j * f x), ← hp, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i).1 (hw i)
  · rw [← one_mul (u k * f x), ← hp, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i).2 (hw i)

/-- Existence and uniqueness of the characteristic exponent do not need
integrability. At this exponent the integral gives the tight bound. -/
theorem System.akraBazzi (r : System a b T f x₀) :
    ∃ p : ℝ, (∑ i, a i * b i^p = 1) ∧
      (∀ s : ℝ, (∑ i, a i * b i^s = 1) → s = p) ∧
      (IntegrableToll p f → T =Θ[atTop] transform p f) := by
  obtain ⟨p,hp,hu⟩ := exponent r.aPos r.bPos r.bLt
  exact ⟨p,hp,hu,r.solution hp⟩

end CLRS.Divide.Akra
