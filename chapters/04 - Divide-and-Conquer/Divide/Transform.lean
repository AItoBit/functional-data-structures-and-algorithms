import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Theta

/-! # The real-variable recurrence in the chapter notes

The transform uses an integral over [1,x]. We require the displayed
integrand to be integrable on each such interval, which makes the value
of the integral meaningful even for tolls that are not continuous. -/

open Real MeasureTheory Filter Asymptotics Finset
noncomputable section
namespace CLRS.Divide.Akra
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {a b : ι → ℝ} {T f : ℝ → ℝ} {p x₀ : ℝ}

/-- The initial costs are bounded above and bounded away from zero. -/
def Base (T : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x ∈ Set.Icc 1 x₀, l ≤ T x ∧ T x ≤ u

/-- Equation (4.30). The lower bound on the size cutoff ensures that
each recursive call lies in [1,x−1]. -/
structure System (a b : ι → ℝ) (T f : ℝ → ℝ) (x₀ : ℝ) : Prop where
  aPos : ∀ i, 0 < a i
  bPos : ∀ i, 0 < b i
  bLt : ∀ i, b i < 1
  cutoff : ∀ i, 1 / b i ≤ x₀ ∧ 1 / (1 - b i) ≤ x₀
  initial : Base T x₀
  step : ∀ x > x₀, T x = (∑ i, a i * T (b i * x)) + f x
  nonneg : ∀ x ≥ 1, 0 ≤ f x
  growth : ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ x > x₀, ∀ i, ∀ u ∈ Set.Icc (b i * x) x,
    L * f x ≤ f u ∧ f u ≤ U * f x

def density (p : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := f u / u^(p+1)
def IntegrableToll (p : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ≥ 1, IntervalIntegrable (density p f) volume 1 x

def transform (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x^p * (1 + ∫ u in (1:ℝ)..x, density p f u)

omit [Nonempty ι] in
theorem System.child (r : System a b T f x₀) {x : ℝ} (hx : x₀ < x) (i : ι) :
    1 ≤ b i * x ∧ b i * x ≤ x - 1 := by
  have e := (div_le_iff₀ (r.bPos i)).mp ((r.cutoff i).1.trans hx.le)
  have g := (div_le_iff₀ (sub_pos.mpr (r.bLt i))).mp ((r.cutoff i).2.trans hx.le)
  constructor <;> nlinarith

theorem System.cutoff_ge (r : System a b T f x₀) : 1 ≤ x₀ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans ((le_div_iff₀ (r.bPos i)).mpr (by simpa using (r.bLt i).le)) (r.cutoff i).1

theorem integral_split (hi : IntegrableToll p f) {x y : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    (∫ t in (1:ℝ)..y, density p f t) + (∫ t in y..x, density p f t) =
      ∫ t in (1:ℝ)..x, density p f t := by
  apply intervalIntegral.integral_add_adjacent_intervals (hi y hy)
  refine (hi x (hy.trans h)).mono_set ?_
  rw [Set.uIcc_of_le h, Set.uIcc_of_le (hy.trans h)]
  exact Set.Icc_subset_Icc hy le_rfl

theorem integral_nonneg (hf : ∀ x ≥ 1, 0 ≤ f x) {x y : ℝ} (hy : 1 ≤ y) (h : y ≤ x) :
    0 ≤ ∫ t in y..x, density p f t := by
  apply intervalIntegral.integral_nonneg h
  intro u hu
  have hu' := hy.trans hu.1
  exact div_nonneg (hf _ hu') (Real.rpow_nonneg (zero_le_one.trans hu') _)

theorem transform_pos (hf : ∀ x ≥ 1, 0 ≤ f x) {x : ℝ} (h : 1 ≤ x) :
    0 < transform p f x :=
  mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le h) _)
    (add_pos_of_pos_of_nonneg one_pos (integral_nonneg hf le_rfl h))

theorem transform_base (hf : ∀ x ≥ 1, 0 ≤ f x) (hi : IntegrableToll p f)
    (hc : 1 ≤ x₀) : Base (transform p f) x₀ := by
  have hx₀ := zero_lt_one.trans_le hc
  have h₀ : 0 < x₀ ^ p := rpow_pos_of_pos hx₀ _
  have hn := integral_nonneg (p := p) hf le_rfl hc
  refine ⟨min 1 (x₀^p), max 1 (x₀^p) * (1 + ∫ t in (1:ℝ)..x₀, density p f t),
    lt_min one_pos h₀, mul_pos (lt_max_of_lt_left one_pos) (by linarith), ?_⟩
  intro x hx
  have hx' := zero_lt_one.trans_le hx.1
  have he : min 1 (x₀^p) ≤ x^p ∧ x^p ≤ max 1 (x₀^p) := by
    rcases le_total 0 p with hp | hp
    · exact ⟨(min_le_left _ _).trans (one_le_rpow hx.1 hp),
        (rpow_le_rpow hx'.le hx.2 hp).trans (le_max_right ..)⟩
    · refine ⟨(min_le_right _ _).trans (rpow_le_rpow_of_nonpos hx' hx.2 hp),
        le_trans ?_ (le_max_left ..)⟩
      simpa using rpow_le_rpow_of_nonpos one_pos hx.1 hp
  have hj := integral_nonneg (p := p) hf le_rfl hx.1
  constructor
  · exact he.1.trans (le_mul_of_one_le_right (Real.rpow_nonneg hx'.le _) (by linarith))
  · have e := integral_nonneg (p := p) hf hx.1 hx.2
    unfold transform
    exact mul_le_mul he.2 (by linarith [integral_split hi hx.1 hx.2, e]) (by linarith) (le_max_of_le_left zero_le_one)

omit [Nonempty ι] in
/-- A positive comparison function with one-step residual comparable to
the toll is a tight bound for the full recurrence. -/
theorem System.by_residual (r : System a b T f x₀) {B : ℝ → ℝ}
    (base : Base B x₀) (pos : ∀ x ≥ 1, 0 < B x) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (res : ∀ x > x₀, l * f x ≤ B x - ∑ i, a i * B (b i*x) ∧
      B x - ∑ i, a i * B (b i*x) ≤ u * f x) : T =Θ[atTop] B := by
  obtain ⟨L,U,hL,hU,hbase⟩ := r.initial
  obtain ⟨P,Q,hP,hQ,hB⟩ := base
  let c := max (U / P) (1 / l)
  let d := max (Q / L) u
  have hc : 0 < c := lt_max_of_lt_left (div_pos hU hP)
  have hd : 0 < d := lt_max_of_lt_right hu
  have bounds : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ n → T x ≤ c * B x ∧ B x ≤ d * T x := by
    intro n
    induction n with
    | zero => intro x hx h; simp at h; linarith
    | succ n ih =>
      intro x hx hn
      by_cases h : x ≤ x₀
      · have hb := hB x ⟨hx,h⟩
        have ht := hbase x ⟨hx,h⟩
        exact ⟨ht.2.trans (((div_le_iff₀ hP).mp (show U/P ≤ c from le_max_left ..)).trans
            (mul_le_mul_of_nonneg_left hb.1 hc.le)),
          hb.2.trans (((div_le_iff₀ hL).mp (show Q/L ≤ d from le_max_left ..)).trans
            (mul_le_mul_of_nonneg_left ht.1 hd.le))⟩
      have hh := lt_of_not_ge h
      have sub (i : ι) := ih (b i*x) (r.child hh i).1
        (by push_cast at hn; linarith [(r.child hh i).2])
      have up : ∑ i, a i*T (b i*x) ≤ c * ∑ i, a i*B (b i*x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [mul_left_comm c]
          exact mul_le_mul_of_nonneg_left (sub i).1 (r.aPos i).le
      have lo : ∑ i, a i*B (b i*x) ≤ d * ∑ i, a i*T (b i*x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [mul_left_comm d]
          exact mul_le_mul_of_nonneg_left (sub i).2 (r.aPos i).le
      have h₁ := mul_le_mul_of_nonneg_left (res x hh).1 hc.le
      have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp
        (show 1/l ≤ c from le_max_right ..)) (r.nonneg x hx)
      have h₃ := mul_le_mul_of_nonneg_right (show u ≤ d from le_max_right ..) (r.nonneg x hx)
      rw [r.step x hh]
      constructor
      · linarith only [up,h₁,h₂]
      · linarith only [lo,h₃,(res x hh).2]
  have htail : ∀ᶠ x in atTop, ‖T x‖ ≤ c * ‖B x‖ ∧ ‖B x‖ ≤ d * ‖T x‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hh := bounds ⌈x⌉₊ x hx (Nat.le_ceil x)
    have ht := pos_of_mul_pos_right ((pos x hx).trans_le hh.2) hd.le
    rwa [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (pos x hx).le]
  exact ⟨IsBigO.of_bound c (htail.mono fun _ h => h.1),
    IsBigO.of_bound d (htail.mono fun _ h => h.2)⟩

end CLRS.Divide.Akra
