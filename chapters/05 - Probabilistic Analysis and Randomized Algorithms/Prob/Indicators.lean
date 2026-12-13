import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-! # Indicator variables and uniform finite experiments

Lemma 5.1 is stated for arbitrary probability spaces. The finite specialization
uses counting and reindexing to expose the symmetries in Exercises 5.2-3–5.
No independence hypothesis is needed to exchange a sum and an expectation.
-/

open MeasureTheory Finset
noncomputable section
namespace CLRS.Prob.Indicators

/-- Lemma 5.1 for any measurable event in a probability space. -/
theorem lemma51 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (h : MeasurableSet A) :
    (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real A :=
  integral_indicator_one h

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

def avg (X : Ω → ℝ) : ℝ := (∑ w, X w) / Fintype.card Ω
def bit (P : Prop) : ℝ := by classical exact if P then 1 else 0
def prob (P : Ω → Prop) : ℝ := avg fun w => bit (P w)

@[simp] theorem bit_yes {P : Prop} (hp : P) : bit P = 1 := if_pos hp
@[simp] theorem bit_no {P : Prop} (hp : ¬ P) : bit P = 0 := if_neg hp
theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp
theorem bit_ite (P : Prop) [Decidable P] : bit P = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem prob_card (P : Ω → Prop) [DecidablePred P] :
    prob P = (Fintype.card {w // P w} : ℝ) / Fintype.card Ω := by
  simp [prob, avg, bit_ite, Fintype.card_subtype, ← sum_filter]

@[simp] theorem avg_const [Nonempty Ω] (x : ℝ) : avg (fun _ : Ω => x) = x := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_sum (f : Ω → α → ℝ) :
    avg (fun w => ∑ i, f w i) = ∑ i, avg (fun w => f w i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem avg_add (f g : Ω → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]; rfl

theorem avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

theorem reindex (e : Ω ≃ α) (f : Ω → ℝ) (g : α → ℝ) (h : ∀ w, f w = g (e w)) :
    avg f = avg g := by
  rw [avg, avg, Fintype.sum_equiv e f g h, Fintype.card_congr e]

/-- A coordinate of a uniform table has the uniform law. -/
theorem coordinate [DecidableEq α] [Nonempty β] (i : α) (f : β → ℝ) :
    avg (fun w : α → β => f (w i)) = avg f := by
  let e := Equiv.piSplitAt i (fun _ => β)
  rw [reindex e (fun w : α → β => f (w i)) (fun x => f x.1) (fun _ => rfl)]
  have hp : (Fintype.card ({j : α // j ≠ i} → β) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Fintype.card_prod, Nat.cast_mul]
  field_simp; ring

/-- One flip and the n-flip identity on pp. 118–120. -/
theorem fair_coin : avg (fun b : Bool => bit (b = true)) = 1 / 2 := by
  simp [avg, Fintype.sum_bool]

theorem fair_heads (n : ℕ) :
    avg (fun w : Fin n → Bool => ∑ i, bit (w i = true)) = n / 2 := by
  rw [avg_sum]
  simp_rw [coordinate (f := fun b : Bool => bit (b = true)), fair_coin]
  simp; ring

/-- A die face is the sum of the six face indicators weighted by their scores. -/
theorem die_indicators (d : Fin 6) :
    (d.val:ℝ)+1 = ∑ j : Fin 6, ((j.val:ℝ)+1) * bit (d = j) := by
  simp [bit_ite]

theorem die_mean : avg (fun d : Fin 6 => (d.val:ℝ)+1) = 7 / 2 := by
  rw [show (fun d : Fin 6 => (d.val:ℝ)+1) = _ from funext die_indicators, avg_sum]
  norm_num [avg, Fin.sum_univ_succ, bit_ite]

/-- Exercise 5.2-3. -/
theorem dice (n : ℕ) :
    avg (fun w : Fin n → Fin 6 => ∑ i, (((w i).val:ℝ)+1)) = 7*n / 2 := by
  rw [avg_sum]
  simp_rw [coordinate (f := fun d : Fin 6 => (d.val:ℝ)+1), die_mean]
  simp; ring

open Equiv

/-- Reassigning all recipients by the same transposition preserves uniformity. -/
theorem hat_marginal [DecidableEq α] (i j : α) :
    prob (fun σ : Perm α => σ i = j) = 1 / Fintype.card α := by
  letI : Nonempty α := ⟨i⟩
  have same (k : α) :
      prob (fun σ : Perm α => σ i = k) = prob (fun σ : Perm α => σ i = j) := by
    apply reindex (Equiv.mulLeft (swap k j))
    intro σ
    change bit (σ i = k) = bit (swap k j (σ i) = j)
    rw [Equiv.apply_eq_iff_eq_symm_apply (swap k j), Equiv.symm_swap, swap_apply_right]
  have tot : (∑ k, prob (fun σ : Perm α => σ i = k)) = 1 := by
    unfold prob
    rw [← avg_sum]
    simp [bit_ite]
  simp_rw [same] at tot
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at tot
  exact (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α:ℝ) ≠ 0)).mpr tot

/-- Exercise 5.2-4. The number of correct returns is a sum of dependent indicators. -/
theorem hats (n : ℕ) (hn : 0 < n) :
    avg (fun σ : Perm (Fin n) => ∑ i, bit (σ i = i)) = 1 := by
  rw [avg_sum]
  change ∑ i : Fin n, prob (fun σ : Perm (Fin n) => σ i = i) = 1
  simp [hat_marginal, hn.ne']

theorem inverted {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    prob (fun σ : Perm (Fin n) => σ j < σ i) = 1 / 2 := by
  have h : prob (fun σ : Perm (Fin n) => σ j < σ i) =
      prob (fun σ : Perm (Fin n) => σ i < σ j) := by
    apply reindex (Equiv.mulRight (swap i j))
    intro σ
    change bit (σ j < σ i) = bit (σ (swap i j i) < σ (swap i j j))
    rw [swap_apply_left, swap_apply_right]
  have s : prob (fun σ : Perm (Fin n) => σ j < σ i) +
      prob (fun σ : Perm (Fin n) => σ i < σ j) = 1 := by
    unfold prob
    rw [← avg_add]
    have p (σ : Perm (Fin n)) : bit (σ j < σ i) + bit (σ i < σ j) = 1 := by
      rcases lt_or_gt_of_ne (σ.injective.ne hij) with a | a <;> simp [a, not_lt.mpr a.le]
    simp_rw [p, avg_const]
  linarith

theorem ordered_pairs (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, bit (i < j)) = n * ((n:ℝ)-1) / 2 := by
  have sum : (∑ i : Fin n, ∑ j : Fin n, bit (i < j)) +
      (∑ i : Fin n, ∑ j : Fin n, bit (j < i)) = n * ((n:ℝ)-1) := by
    have e (i j : Fin n) : bit (i < j) + bit (j < i) = 1 - bit (i = j) := by
      rcases lt_trichotomy i j with a|a|a
      · simp [a, a.ne, not_lt.mpr a.le]
      · simp [a]
      · simp [a, a.ne', not_lt.mpr a.le]
    simp only [← sum_add_distrib, e]
    simp [sum_sub_distrib, bit_ite]; ring
  rw [show (∑ i : Fin n, ∑ j : Fin n, bit (j < i)) = ∑ i : Fin n, ∑ j : Fin n, bit (i < j) from sum_comm] at sum
  linarith

/-- Sum over a strict upper triangle when every comparison has the same mean. -/
theorem pair_mean (n : ℕ) (X : Ω → Fin n → Fin n → ℝ) (r : ℝ)
    (h : ∀ i j, i < j → avg (fun w => X w i j) = r) :
    avg (fun w => ∑ i, ∑ j, if i < j then X w i j else 0) =
      n * ((n:ℝ)-1) / 2 * r := by
  rw [← ordered_pairs]
  simp only [avg_sum, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : i < j
  · simp [a,h i j a]
  · simp [a, avg]

/-- Exercise 5.2-5, including the empty and singleton cases. -/
theorem inversions (n : ℕ) :
    avg (fun σ : Perm (Fin n) => ∑ i, ∑ j, if i < j then bit (σ j < σ i) else 0) =
      n * ((n:ℝ)-1) / 4 := by
  rw [pair_mean n (fun σ : Perm (Fin n) => fun i j => bit (σ j < σ i)) (1/2)
    (fun i j h => inverted i j h.ne)]
  ring

end CLRS.Prob.Indicators
