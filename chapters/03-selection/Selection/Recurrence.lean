import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Chapter 3, §§3.4–3.5: the numerical recurrence and Akra–Bazzi light. -/

namespace FunctionalDataStructures.Selection

/-- The ceiling of one fifth of the input length. -/
def smallArg (n : Nat) : Nat := (n + 4) / 5

/-- The ceiling of seven tenths of the input length plus three. -/
def largeArg (n : Nat) : Nat := (7 * n + 39) / 10

theorem smallArg_lt {n : Nat} (h : 20 < n) : smallArg n < n := by
  unfold smallArg
  omega

theorem largeArg_lt {n : Nat} (h : 20 < n) : largeArg n < n := by
  unfold largeArg
  omega

theorem smallArg_mono : Monotone smallArg := by
  intro m n h
  unfold smallArg
  omega

theorem largeArg_mono : Monotone largeArg := by
  intro m n h
  unfold largeArg
  omega

/-- The book's numerical upper recurrence for the time of median-of-medians. -/
def timeBound (n : Nat) : Nat :=
  if h : n ≤ 20 then 483
  else timeBound (smallArg n) + timeBound (largeArg n) + 19 * n + 54
termination_by n
decreasing_by
  · exact smallArg_lt (Nat.lt_of_not_ge h)
  · exact largeArg_lt (Nat.lt_of_not_ge h)

theorem timeBound_base {n : Nat} (h : n ≤ 20) : timeBound n = 483 := by
  conv_lhs => rw [timeBound]
  simp [h]

theorem timeBound_step {n : Nat} (h : 20 < n) :
    timeBound n = timeBound (smallArg n) + timeBound (largeArg n) + 19 * n + 54 := by
  conv_lhs => rw [timeBound]
  simp [Nat.not_le_of_lt h]

theorem timeBound_ge_base (n : Nat) : 483 ≤ timeBound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 20
    · simp [timeBound_base h]
    · have h' := Nat.lt_of_not_ge h
      rw [timeBound_step h']
      have hs := ih _ (smallArg_lt h')
      omega

theorem timeBound_mono : Monotone timeBound := by
  suffices h : ∀ n m, m ≤ n → timeBound m ≤ timeBound n from fun _ _ hmn => h _ _ hmn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hmn
    by_cases hm : m ≤ 20
    · rw [timeBound_base hm]
      exact timeBound_ge_base n
    · have hm' := Nat.lt_of_not_ge hm
      have hn' := lt_of_lt_of_le hm' hmn
      rw [timeBound_step hm', timeBound_step hn']
      have hs := ih _ (smallArg_lt hn') _ (smallArg_mono hmn)
      have hl := ih _ (largeArg_lt hn') _ (largeArg_mono hmn)
      omega

/-- A concrete choice of coefficients for inequality (3.20). -/
theorem timeBound_linear (n : Nat) : timeBound n ≤ 1000 * n + 483 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 20
    · rw [timeBound_base h]
      omega
    · by_cases h100 : n ≤ 100
      · have hb : timeBound 100 ≤ 21000 := by
          simp (disch := decide) only [timeBound_base, timeBound_step, smallArg, largeArg]
          decide
        have := (timeBound_mono h100).trans hb
        omega
      · have hn := Nat.lt_of_not_ge h
        rw [timeBound_step hn]
        have hs := ih _ (smallArg_lt hn)
        have hl := ih _ (largeArg_lt hn)
        unfold smallArg largeArg at *
        omega

section AkraBazziLight

private theorem finite_upper (f : Nat → ℝ) (N : Nat) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ N, f n ≤ B := by
  induction N with
  | zero =>
    exact ⟨max 0 (f 0), le_max_left .., fun n hn => by
      have hz : n = 0 := by omega
      rw [hz]
      exact le_max_right ..⟩
  | succ N ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨max B (f (N + 1)), hB.trans (le_max_left ..), ?_⟩
    intro n hn
    by_cases ht : n ≤ N
    · exact (h n ht).trans (le_max_left ..)
    · have heq : n = N + 1 := by omega
      rw [heq]
      exact le_max_right ..

/-- Two recursive subproblems with total size bounded by ρn+B, for ρ<1,
have an affine upper bound under an affine toll. -/
theorem akraBazziLight_of_upper (f : Nat → ℝ) (u v : Nat → Nat)
    (ρ B C₁ C₂ : ℝ) (n₀ : Nat) (hρ : ρ < 1)
    (hsize : ∀ n, (u n : ℝ) + (v n : ℝ) ≤ ρ * n + B)
    (hrec : ∀ n > n₀, f n ≤ f (u n) + f (v n) + C₁ * n + C₂) :
    ∃ A D : ℝ, 0 < A ∧ ∀ n, f n ≤ A * n + D := by
  let δ := (1 - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let N := max n₀ (Nat.ceil (B / δ + 1))
  obtain ⟨D, hD, hbase⟩ := finite_upper f N
  let K := max 0 C₁ + max 0 C₂ + D
  have hK : 0 ≤ K :=
    add_nonneg (add_nonneg (le_max_left ..) (le_max_left ..)) hD
  let A := K / δ + 1
  have hA : 0 < A := by dsimp [A]; linarith [div_nonneg hK hδ.le]
  have hAδ : A * δ = K + δ := by
    dsimp [A]
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
  refine ⟨A, D, hA, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · exact (hbase n hn).trans (le_add_of_nonneg_left (mul_nonneg hA.le (Nat.cast_nonneg _)))
    · have hn₀ : n₀ < n := lt_of_le_of_lt (le_max_left ..) (lt_of_not_ge hn)
      have hn_ceil : Nat.ceil (B / δ + 1) < n :=
        lt_of_le_of_lt (le_max_right ..) (lt_of_not_ge hn)
      have hn_real : B / δ + 1 < (n : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_ceil)
      have hBδ : B ≤ δ * (n : ℝ) := by
        have hprod := mul_le_mul_of_nonneg_right
          (show B / δ ≤ (n : ℝ) by linarith) hδ.le
        rw [div_mul_cancel₀ _ hδ.ne', mul_comm (↑n : ℝ) δ] at hprod
        exact hprod
      have hn_pos : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      have hsum : (u n : ℝ) + (v n : ℝ) ≤ n - δ * n := by
        dsimp [δ] at hBδ ⊢
        linarith [hsize n]
      have hδn : 0 < δ * (n : ℝ) := mul_pos hδ (by linarith)
      have hu : u n < n := by
        have : (u n : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) (v n)]
        exact_mod_cast this
      have hv : v n < n := by
        have : (v n : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) (u n)]
        exact_mod_cast this
      have hmul := mul_le_mul_of_nonneg_left hsum hA.le
      have hbudget : C₁ * (n : ℝ) + C₂ + D ≤ K * n := by
        have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 C₁) (Nat.cast_nonneg (α := ℝ) n)
        have h₂ := mul_le_mul_of_nonneg_right hn_pos (le_max_left 0 C₂)
        have h₃ := mul_le_mul_of_nonneg_right hn_pos hD
        dsimp [K]
        rw [add_mul, add_mul]
        linarith [le_max_right 0 C₂]
      have hsave : K * (n : ℝ) ≤ A * (δ * n) := by
        calc
          K * (n : ℝ) ≤ K * n + δ * n := le_add_of_nonneg_right hδn.le
          _ = (K + δ) * n := (add_mul ..).symm
          _ = A * (δ * n) := by rw [← mul_assoc, hAδ]
      calc
        f n ≤ f (u n) + f (v n) + C₁ * n + C₂ := hrec n hn₀
        _ ≤ (A * (u n : ℝ) + D) + (A * (v n : ℝ) + D) + C₁ * n + C₂ := by
          linarith [ih _ hu, ih _ hv]
        _ ≤ A * n + D := by
          rw [mul_add, mul_sub] at hmul
          linarith

/-- Theorem 3.9. Natural ceilings allow any real offsets, including negative
ones. A recurrence inequality suffices in place of equality. -/
theorem akraBazziLight (f : Nat → ℝ) (a b c d C₁ C₂ : ℝ) (n₀ : Nat)
    (ha : 0 < a) (hc : 0 < c) (hs : a + c < 1)
    (hrec : ∀ n > n₀,
      f n ≤ f (Nat.ceil (a * n + b)) + f (Nat.ceil (c * n + d)) + C₁ * n + C₂) :
    ∃ A D : ℝ, 0 < A ∧ ∀ n, f n ≤ A * n + D := by
  refine akraBazziLight_of_upper f (fun n => Nat.ceil (a * n + b))
    (fun n => Nat.ceil (c * n + d)) (a + c) (max 0 b + max 0 d + 2)
    C₁ C₂ n₀ hs ?_ hrec
  · intro n
    have han := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) n)
    have hcn := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)
    have hb' : a * (n : ℝ) + b ≤ a * n + max 0 b :=
      add_le_add_left (le_max_right 0 b) _
    have hd' : c * (n : ℝ) + d ≤ c * n + max 0 d :=
      add_le_add_left (le_max_right 0 d) _
    have hb := Nat.ceil_lt_add_one (add_nonneg han (le_max_left 0 b))
    have hd := Nat.ceil_lt_add_one (add_nonneg hcn (le_max_left 0 d))
    have hb'' : (Nat.ceil (a * (n : ℝ) + b) : ℝ) ≤ Nat.ceil (a * n + max 0 b) := by
      exact_mod_cast Nat.ceil_mono hb'
    have hd'' : (Nat.ceil (c * (n : ℝ) + d) : ℝ) ≤ Nat.ceil (c * n + max 0 d) := by
      exact_mod_cast Nat.ceil_mono hd'
    rw [add_mul]
    linarith

theorem smallArg_eq_ceil (n : Nat) : smallArg n = Nat.ceil ((1 / 5 : ℝ) * n) := by
  have hlo : n ≤ 5 * smallArg n := by unfold smallArg; omega
  have hhi : 5 * smallArg n ≤ n + 4 := by unfold smallArg; omega
  have hl : (n : ℝ) ≤ 5 * (smallArg n : ℝ) := by exact_mod_cast hlo
  have hh : 5 * (smallArg n : ℝ) ≤ n + 4 := by exact_mod_cast hhi
  apply le_antisymm
  · by_contra! h
    have h' : Nat.ceil ((1 / 5 : ℝ) * n) + 1 ≤ smallArg n := by omega
    have hr : (Nat.ceil ((1 / 5 : ℝ) * n) : ℝ) + 1 ≤ smallArg n := by exact_mod_cast h'
    linarith [Nat.le_ceil ((1 / 5 : ℝ) * n)]
  · exact Nat.ceil_le.mpr (by linarith)

theorem largeArg_eq_ceil (n : Nat) : largeArg n = Nat.ceil ((7 / 10 : ℝ) * n + 3) := by
  have hlo : 7 * n + 30 ≤ 10 * largeArg n := by unfold largeArg; omega
  have hhi : 10 * largeArg n ≤ 7 * n + 39 := by unfold largeArg; omega
  have hl : 7 * (n : ℝ) + 30 ≤ 10 * (largeArg n : ℝ) := by exact_mod_cast hlo
  have hh : 10 * (largeArg n : ℝ) ≤ 7 * n + 39 := by exact_mod_cast hhi
  apply le_antisymm
  · by_contra! h
    have h' : Nat.ceil ((7 / 10 : ℝ) * n + 3) + 1 ≤ largeArg n := by omega
    have hr : (Nat.ceil ((7 / 10 : ℝ) * n + 3) : ℝ) + 1 ≤ largeArg n := by exact_mod_cast h'
    linarith [Nat.le_ceil ((7 / 10 : ℝ) * n + 3)]
  · exact Nat.ceil_le.mpr (by linarith)

/-- Application of the general theorem to the chapter's concrete recurrence. -/
theorem timeBound_akraBazziLight : ∃ A D : ℝ, 0 < A ∧ ∀ n : Nat, (timeBound n : ℝ) ≤ A * n + D := by
  apply akraBazziLight (fun n => (timeBound n : ℝ)) (1 / 5) 0 (7 / 10) 3 19 54 20
  · norm_num
  · norm_num
  · norm_num
  · intro n hn
    rw [add_zero, ← smallArg_eq_ceil, ← largeArg_eq_ceil]
    exact_mod_cast le_of_eq (timeBound_step hn)

end AkraBazziLight
end FunctionalDataStructures.Selection
