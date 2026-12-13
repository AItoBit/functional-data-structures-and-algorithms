import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta

/-! # The master theorem on all integer sizes

A fixed additive displacement absorbs rounding in either direction.
Substitution with the two displaced sizes gives matching bounds without
assuming monotonicity of the cost or of the toll. -/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Master

abbrev Cost := ℕ → ℝ
def power (p : ℝ) : Cost := fun n => (n : ℝ) ^ p
def lg : Cost := fun n => logb 2 n
def shift (d : ℝ) : Cost := fun n => (n : ℝ) + d
def positive (f : Cost) : Prop := ∀ᶠ n in atTop, 0 < f n
def nonnegative (f : Cost) : Prop := ∀ᶠ n in atTop, 0 ≤ f n

/-- Bounded rounding error also permits fixed offsets, as in Exercise 4.3-6. -/
structure Split (b : ℝ) (q : ℕ → ℕ) : Prop where
  base : 1 < b
  error : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, |(q n : ℝ) - n / b| ≤ K

/-- The recurrence holds from some threshold onward. Running times are
positive on a tail, and the work outside recursive calls is nonnegative. -/
structure Rec (a b : ℝ) (q : ℕ → ℕ) (T f : Cost) : Prop extends Split b q where
  branches : 1 ≤ a
  cost : positive T
  toll : nonnegative f
  eqn : ∀ᶠ n in atTop, T n = a * T (q n) + f n

variable {a b d p : ℝ} {q : ℕ → ℕ} {T f g : Cost}

theorem cast_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem shift_top (d : ℝ) : Tendsto (shift d) atTop atTop :=
  cast_top.atTop_add (tendsto_const_nhds (x := d))
theorem power_pos (p : ℝ) : positive (power p) := by
  filter_upwards [cast_top.eventually_gt_atTop 0] with n hn using rpow_pos_of_pos hn _
theorem positive.le (hf : positive f) : nonnegative f := hf.mono fun _ h => h.le

theorem Split.rounded (hb : 1 < b)
    (hq : ∀ᶠ n in atTop, q n = ⌊(n : ℝ) / b⌋₊ ∨ q n = ⌈(n : ℝ) / b⌉₊) : Split b q := by
  refine ⟨hb, 1, zero_le_one, ?_⟩
  have hb' := zero_lt_one.trans hb
  filter_upwards [hq] with n hn
  have hx : 0 ≤ (n : ℝ) / b := by positivity
  rw [abs_le]
  rcases hn with h | h <;> rw [h]
  · constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one ((n : ℝ)/b)]
  · constructor <;> linarith [Nat.le_ceil ((n : ℝ)/b), Nat.ceil_lt_add_one hx]

theorem Split.floor (hb : 1 < b) : Split b (fun n => ⌊(n : ℝ) / b⌋₊) :=
  .rounded hb (Eventually.of_forall fun _ => .inl rfl)

theorem Split.ceil (hb : 1 < b) : Split b (fun n => ⌈(n : ℝ) / b⌉₊) :=
  .rounded hb (Eventually.of_forall fun _ => .inr rfl)

theorem Split.top (h : Split b q) : Tendsto q atTop atTop := by
  obtain ⟨K,_,hk⟩ := h.error
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [hk, (cast_top.atTop_div_const (zero_lt_one.trans h.base)).eventually_ge_atTop
    (m + K : ℝ)] with n hn hm
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith [(abs_le.mp hn).1])

theorem Split.lt (h : Split b q) : ∀ᶠ n in atTop, q n < n := by
  obtain ⟨K,_,hk⟩ := h.error
  have hb := zero_lt_one.trans h.base
  have ht := cast_top.const_mul_atTop (sub_pos.mpr h.base)
  filter_upwards [hk, ht.eventually_gt_atTop (K*b)] with n hn hm
  have e := (abs_le.mp hn).2
  have aux : ((q n : ℝ) - K) * b ≤ n := (le_div_iff₀ hb).mp (by linarith)
  apply (Nat.cast_lt (α := ℝ)).mp
  apply lt_of_mul_lt_mul_right _ hb.le
  nlinarith

theorem Split.shifts (h : Split b q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      b * shift (-D) (q n) ≤ shift (-D) n ∧ shift D n ≤ b * shift D (q n) := by
  obtain ⟨K,hK,hk⟩ := h.error
  have hb := zero_lt_one.trans h.base
  have h1 := sub_pos.mpr h.base
  let D := K*b / (b-1)
  have he : D * (b-1) = K*b := div_mul_cancel₀ _ h1.ne'
  refine ⟨D, by unfold D; positivity, ?_⟩
  filter_upwards [hk] with n hn
  have hl := (div_le_iff₀ hb).mp (show (n:ℝ)/b ≤ q n + K by linarith [(abs_le.mp hn).1])
  have hu := (le_div_iff₀ hb).mp (show (q n:ℝ)-K ≤ n/b by linarith [(abs_le.mp hn).2])
  unfold shift
  constructor <;> nlinarith

/-- Substitution with a finite initial segment. The input need only decrease
after a threshold. The induction never assumes a uniform bound below it. -/
theorem substitute (s : Split b q) (hx : nonnegative T) (hy : positive g)
    {C : ℝ} (h : ∀ᶠ n in atTop, ∀ c : ℝ, C ≤ c → 0 < c →
      T (q n) ≤ c * g (q n) → T n ≤ c * g n) : T =O[atTop] g := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, 0 < g n from hy)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.and s.lt).and (s.top.eventually_ge_atTop m))
  obtain ⟨M,hM⟩ := ((Set.finite_Iic N).image (fun n => T n / g n)).bddAbove
  let c := max 1 (max C M)
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left ..)
  have hC : C ≤ c := le_trans (le_max_left ..) (le_max_right ..)
  have hb : ∀ n ≥ m, T n ≤ c * g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hle : n ≤ N
      · apply (div_le_iff₀ (hm n hn)).mp
        exact (hM (Set.mem_image_of_mem _ (show n ∈ Set.Iic N from hle))).trans
          ((le_max_right C M).trans (le_max_right ..))
      · obtain ⟨⟨step,lt⟩,lo⟩ := hN n (by omega)
        exact step c hC hc (ih (q n) lt lo)
  apply IsBigO.of_bound c
  filter_upwards [hx, eventually_ge_atTop m] with n hp hn
  simpa only [Real.norm_of_nonneg hp, Real.norm_of_nonneg (hm n hn).le] using hb n hn

theorem compare (s : Split b q) (ha : 0 ≤ a) (hx : nonnegative T) (hy : positive g)
    {u v : Cost} (h₁ : ∀ᶠ n in atTop, T n ≤ a * T (q n) + u n)
    (h₂ : ∀ᶠ n in atTop, a * g (q n) + v n ≤ g n)
    (hv : nonnegative v) (hu : u =O[atTop] v) : T =O[atTop] g := by
  obtain ⟨C,_,hb⟩ := isBigO_iff'.mp hu
  apply substitute s hx hy (C := C)
  filter_upwards [h₁,h₂,hv,hb] with n h k hn e
  intro c hc hcp ih
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hn] at e
  have h' := (le_abs_self _).trans (e.trans (mul_le_mul_of_nonneg_right hc hn))
  calc
    T n ≤ a * (c * g (q n)) + c * v n := h.trans (add_le_add
      (mul_le_mul_of_nonneg_left ih ha) h')
    _ = c * (a * g (q n) + v n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k hcp.le

def weight (d p : ℝ) : Cost := fun n => shift d n ^ p

theorem weight_pos (d p : ℝ) : positive (weight d p) :=
  ((shift_top d).eventually_gt_atTop 0).mono fun _ h => rpow_pos_of_pos h _

theorem weight_theta (d p : ℝ) : weight d p =Θ[atTop] power p := by
  have hshift : shift d =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
    have hl : (fun _ : ℕ => d) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
      isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp cast_top))
    exact isTheta_rfl.add_isLittleO hl
  have aux : ∀ x : ℝ, 0 ≤ x → weight d x =Θ[atTop] power x := by
    intro x hx
    exact hshift.rpow hx ((shift_top d).eventually_ge_atTop 0) (cast_top.eventually_ge_atTop 0)
  rcases le_total 0 p with hp | hp
  · exact aux _ hp
  · have e := (aux _ (neg_nonneg.mpr hp)).inv
    have eq : (weight d (-p))⁻¹ =ᶠ[atTop] weight d p := by
      filter_upwards [(shift_top d).eventually_ge_atTop 0] with n hn
      simp only [Pi.inv_apply, weight, Real.rpow_neg hn, inv_inv]
    have eq' : (power (-p))⁻¹ =ᶠ[atTop] power p := by
      filter_upwards with n
      simp only [Pi.inv_apply, power, Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
    exact eq.symm.isTheta.trans (e.trans_eventuallyEq eq')

theorem shifted_log (d : ℝ) : (fun n => log (shift d n)) =Θ[atTop] lg := by
  have h : (fun n => log (shift d n)) =Θ[atTop] (fun n : ℕ => log n) := by
    have aux : ∀ᶠ n : ℕ in atTop, 0 < log n ∧ 0 < log (shift d n) ∧
        log (shift d n) ≤ 2 * log n ∧ log n ≤ 2 * log (shift d n) := by
      filter_upwards [cast_top.eventually_gt_atTop (|d| + 2),
        (shift_top d).eventually_gt_atTop (|d| + 2)] with n hn hs
      have h₁ : 1 < (n : ℝ) := by linarith [abs_nonneg d]
      have h₂ : 1 < shift d n := by linarith [abs_nonneg d]
      refine ⟨log_pos h₁, log_pos h₂, ?_, ?_⟩
      · have he : shift d n ≤ (n : ℝ)^2 := by unfold shift; nlinarith [le_abs_self d]
        simpa using log_le_log (zero_lt_one.trans h₂) he
      · have he : (n : ℝ) ≤ shift d n ^ 2 := by
          unfold shift at *
          nlinarith [neg_le_abs d]
        simpa using log_le_log (zero_lt_one.trans h₁) he
    constructor <;> apply IsBigO.of_bound 2 <;> filter_upwards [aux] with n hn <;>
      rw [Real.norm_of_nonneg, Real.norm_of_nonneg] <;> linarith [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
  unfold lg
  simpa only [logb,div_eq_inv_mul] using
    h.const_mul_right (inv_ne_zero (log_pos (by norm_num : (1:ℝ)<2)).ne')

end CLRS.Divide.Master
