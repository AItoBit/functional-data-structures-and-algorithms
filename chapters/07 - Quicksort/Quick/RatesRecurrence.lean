import Quick.Rates

/-! # Substitution bounds for linear partition tolls -/
namespace CLRS.Quick.Rates
open Filter Asymptotics Real

private theorem finite_upper (T : ℕ → ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ N, T n ≤ B := by
  induction N with
  | zero => exact ⟨max 0 (T 0),le_max_left _ _,fun n h => by
      have e : n = 0 := by omega
      simpa only [e] using le_max_right 0 (T 0)⟩
  | succ N ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨max B (T (N+1)),hB.trans (le_max_left _ _),?_⟩
    intro n hn
    by_cases h' : n ≤ N
    · exact (h n h').trans (le_max_left _ _)
    · have e : n = N+1 := by omega
      simpa only [e] using le_max_right B (T (N+1))

theorem quadratic_lower {T : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) {c : ℝ} (hc : 0 < c)
    (step : ∀ᶠ n in atTop, T (n+1) ≥ T n + c*(n+1:ℝ)) :
    (fun n : ℕ => (n:ℝ)^2) =O[atTop] T := by
  obtain ⟨N,hN⟩ := step.exists_forall_of_atTop
  have bound (m : ℕ) : c/2*(m:ℝ)^2 ≤ T (N+m) := by
    induction m with
    | zero => simpa using hT N
    | succ m ih =>
      have h := hN (N+m) (by omega)
      rw [Nat.add_succ,Nat.cast_succ]
      change c / 2 * ((m:ℝ)+1)^2 ≤ T (N+m+1)
      push_cast at h
      nlinarith only [ih,h,hc,mul_nonneg hc.le (show (0:ℝ) ≤ N from Nat.cast_nonneg N)]
  refine IsBigO.of_bound (8/c) ?_
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  have e : N + (n-N) = n := by omega
  have h := bound (n-N)
  rw [e,Nat.cast_sub (show N≤n by omega)] at h
  have h₂ : (n:ℝ) ≤ 2*((n:ℝ)-N) := by
    have hh : (2*(N:ℝ)) ≤ n := by exact_mod_cast hn
    linarith
  have hh : 0 ≤ (n:ℝ)-N := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (hT n),div_mul_eq_mul_div,
    le_div_iff₀ hc]
  have h₃ := mul_le_mul h₂ h₂ (Nat.cast_nonneg n) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hc.le
  nlinarith only [h,h₄]

/-- Every maximum split recurrence with a positive linear toll has a
quadratic solution. The two clauses express the bound on every split and
attainment by at least one split. -/
theorem max_recurrence {T f : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (toll : ∀ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ f n ∧ f n ≤ C*(n:ℝ))
    (step : ∀ᶠ n in atTop,
      (∀ a b, a+b=n → T (n+1) ≥ T a+T b+f (n+1)) ∧
        ∃ a b, a+b=n ∧ T (n+1) = T a+T b+f (n+1)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  obtain ⟨N,hN⟩ := (toll.and step).exists_forall_of_atTop
  obtain ⟨B,hB,hBd⟩ := finite_upper T N
  let D := max C B
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  have H (n : ℕ) : T n ≤ D*((n:ℝ)+1)^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hh : n ≤ N
      · have hb : (0:ℝ) ≤ n := by positivity
        have hsq : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith
        exact ((hBd n hh).trans (le_max_right C B)).trans
          (le_mul_of_one_le_right hD.le hsq)
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        obtain ⟨a,b,ab,he⟩ := (hN k (by omega)).2.2
        have ha := ih a (by omega)
        have hb := ih b (by omega)
        have hf := (hN (k+1) (by omega)).1.2
        have E : (a:ℝ)+b = k := by exact_mod_cast ab
        have hprod : (k:ℝ)+1 ≤ ((a:ℝ)+1)*(b+1) := by
          nlinarith only [E,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) b)]
        have hh₁ := mul_le_mul_of_nonneg_left hprod hD.le
        have hh₂ := mul_le_mul_of_nonneg_right (show C ≤ D from le_max_left _ _)
          (show (0:ℝ) ≤ k+1 by positivity)
        rw [Nat.cast_succ] at hf ⊢
        rw [he]
        have iden : ((k:ℝ)+1+1)^2 = ((a:ℝ)+1)^2 + (b+1)^2 + 2*((a:ℝ)+1)*(b+1) := by rw [← E]; ring
        rw [iden]
        nlinarith only [ha,hb,hf,hh₁,hh₂,mul_nonneg hD.le (show (0:ℝ) ≤ k+1 by positivity)]
  constructor
  · apply IsBigO.of_bound (4*D)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (hT n),Real.norm_of_nonneg (sq_nonneg _)]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith
    calc
      _ ≤ D*((n:ℝ)+1)^2 := H n
      _ ≤ D*(4*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hh hD.le
      _ = _ := by ring
  · apply quadratic_lower hT hc
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := (hN n hn).2.1 n 0 (by omega)
    have h' := (hN (n+1) (by omega)).1.1
    push_cast at h'
    linarith only [h,h',hT 0]

/-- Exercise 7.2-1. The hypotheses permit arbitrary finite exceptions to
the linear toll and the difference recurrence. -/
theorem decrement_recurrence {T f : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (toll : ∀ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ f n ∧ f n ≤ C*(n:ℝ))
    (step : ∀ᶠ n in atTop, T (n+1) = T n + f (n+1)) :
    T =Θ[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  obtain ⟨N,hN⟩ := (toll.and step).exists_forall_of_atTop
  obtain ⟨B,hB,hBd⟩ := finite_upper T N
  have H (m : ℕ) : T (N+m) ≤ B+C*(N+m:ℝ)^2 := by
    induction m with
    | zero => simpa using (hBd N le_rfl).trans (le_add_of_nonneg_right (by positivity))
    | succ m ih =>
      rw [Nat.add_succ,(hN (N+m) (by omega)).2]
      have h := (hN (N+m+1) (by omega)).1.2
      push_cast at h
      have e : (0:ℝ) ≤ (N:ℝ)+m := by positivity
      push_cast at ih ⊢
      nlinarith only [ih,h,mul_nonneg hC.le e]
  constructor
  · apply IsBigO.of_bound (B+C)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have e : N+(n-N) = n := by omega
    have h := H (n-N)
    have h' : (N:ℝ)+((n-N:ℕ):ℝ) = n := by exact_mod_cast e
    rw [e,h'] at h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.norm_of_nonneg (hT n),Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [h,mul_le_mul_of_nonneg_left (show 1 ≤ (n:ℝ)^2 by nlinarith) hB]
  · apply quadratic_lower hT hc
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [(hN n hn).2]
    have h := (hN (n+1) (by omega)).1.1
    push_cast at h
    exact add_le_add_left h _

end CLRS.Quick.Rates
