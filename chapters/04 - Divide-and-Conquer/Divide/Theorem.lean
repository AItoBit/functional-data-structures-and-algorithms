import Divide.PowerCases
import Divide.MatrixRates

/-! # Theorem 4.1 and concrete recurrence models

The three implications are bundled below with the same recurrence and
rounding rule. A well-founded evaluator witnesses existence for every
admissible choice of parameters. -/

open Filter Real Asymptotics
noncomputable section
namespace CLRS.Divide.Master

variable {a b : ℝ} {q : ℕ → ℕ} {T f : Cost}

/-- Derive positivity from a finite base interval and a decreasing step. -/
theorem Rec.of_base (s : Split b q) (ha : 1 ≤ a) (N : ℕ)
    (base : ∀ n < N, 0 < T n)
    (step : ∀ n ≥ N, q n < n ∧ 0 ≤ f n ∧ T n = a * T (q n) + f n) :
    Rec a b q T f := by
  have pos (n : ℕ) : 0 < T n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · exact base n hn
      obtain ⟨hl, hf, he⟩ := step n (le_of_not_gt hn)
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans_le ha) (ih _ hl)) hf
  exact ⟨s, ha, Eventually.of_forall pos,
    (eventually_ge_atTop N).mono (fun n hn => (step n hn).2.1),
    (eventually_ge_atTop N).mono (fun n hn => (step n hn).2.2)⟩

/-- Use unit cost where a smaller recursive argument or a nonnegative
toll is unavailable. The assumptions on q and f make these exceptions finite. -/
def model (a : ℝ) (q : ℕ → ℕ) (f : Cost) (n : ℕ) : ℝ :=
  if _h : q n < n ∧ 0 ≤ f n then a * model a q f (q n) + f n else 1
termination_by n
decreasing_by exact _h.1

theorem model_rec (s : Split b q) (ha : 1 ≤ a) (hf : nonnegative f) :
    Rec a b q (model a q f) f := by
  have pos (n : ℕ) : 0 < model a q f n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [model]
      split
      · rename_i h
        exact add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans_le ha) (ih _ h.1)) h.2
      · exact zero_lt_one
  refine ⟨s, ha, Eventually.of_forall pos, hf, ?_⟩
  filter_upwards [s.lt, hf] with n hl hn
  rw [model, dif_pos ⟨hl,hn⟩]

/-- Theorem 4.1, with base-two logarithms in the middle case. -/
theorem theorem41 (r : Rec a b q T f) :
    ((∃ ε : ℝ, 0 < ε ∧ f =O[atTop] power (logb b a - ε)) →
      T =Θ[atTop] power (logb b a)) ∧
    (f =Θ[atTop] power (logb b a) →
      T =Θ[atTop] (power (logb b a) * lg)) ∧
    ((∃ ε : ℝ, 0 < ε ∧ power (logb b a + ε) =O[atTop] f) →
      (∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, a * f (q n) ≤ c * f n) →
      T =Θ[atTop] f) := by
  refine ⟨?_, r.equal, ?_⟩
  · rintro ⟨_, he, hf⟩
    exact r.small he hf
  · rintro ⟨_, he, hf⟩ ⟨_, hc, h⟩
    exact r.large he hf hc h

/-- Exercise 4.5-2 on all integer sizes, allowing bounded rounding at each
step. Comparison with 48 branches works even below the quadratic threshold. -/
theorem caesar_rounded {k : ℕ} (r : Rec k 4 q T f) (hf : f =Θ[atTop] power 2) :
    T =o[atTop] Strassen.time .seven ↔ k ≤ 48 := by
  have hk : 1 ≤ k := by exact_mod_cast r.branches
  constructor
  · intro faster
    apply (Strassen.caesar_exponent k hk).mp
    by_contra! h
    have comp : power (logb 2 7) =O[atTop] power (logb 4 k) := by
      apply IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold power
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h
    exact faster.not_isBigO (r.cost.mono fun _ h => h.ne').frequently
      ((Strassen.strassen_theta.trans_isBigO comp).trans r.leaves)
  · intro h
    have ref := model_rec r.toSplit (show (1:ℝ) ≤ 48 by norm_num) r.toll
    have upper : T =O[atTop] model 48 q f := by
      refine compare r.toSplit (show (0:ℝ) ≤ 48 by norm_num) r.cost.le ref.cost
        (u := f) (v := f) ?_ (ref.eqn.mono fun _ e => e.ge) r.toll (isBigO_refl _ _)
      filter_upwards [r.eqn, r.top.eventually r.cost] with n he hn
      rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 48 by exact_mod_cast h) hn.le) le_rfl
    have ht := ref.leafCase (p := 2) (by rw [Real.rpow_two]; norm_num) hf.isBigO
    have gap : logb 4 48 < logb 2 7 := by
      simpa using (Strassen.caesar_exponent 48 (by decide)).mpr le_rfl
    exact ((upper.trans_isTheta ht).trans_isLittleO (Strassen.power_gap gap)).trans_isTheta
      Strassen.strassen_theta.symm

end CLRS.Divide.Master
