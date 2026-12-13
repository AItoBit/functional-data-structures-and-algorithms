import Prob.Birthday

/-! # Indicator variables for equal birthdays and threshold growth

A pair is counted once, with its later position as the outer index.
The expected count controls the probability of at least one collision. -/

namespace CLRS.Prob.Birthday
open Finset Real
noncomputable section
variable {n k : ℕ}

def mean (f : Word n k → ℝ) : ℝ := (∑ w, f w) / Fintype.card (Word n k)

private theorem discard_rest {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (e : Word n k ≃ A × B) (F : A → ℝ) :
    mean (fun w => F (e w).1) = (∑ a, F a) / Fintype.card A := by
  rw [mean, ← e.symm.sum_comp, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm (Fintype.card A : ℝ), mul_div_mul_left _ _ (by positivity)]

theorem two_draws (hn : 0 < n) {i j : Fin k} (h : i ≠ j) (F : Fin n → Fin n → ℝ) :
    mean (fun w : Word n k => F (w i) (w j)) =
      (∑ a, ∑ b, F a b) / (n:ℝ)^2 := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let e := Equiv.piSplitAt i (fun _ => Fin n)
  let d := Equiv.piSplitAt (⟨j,h.symm⟩ : {j // j ≠ i}) (fun _ => Fin n)
  let c := (e.trans (Equiv.prodCongr (Equiv.refl _) d)).trans (Equiv.prodAssoc _ _ _).symm
  have hh := discard_rest c (fun x => F x.1 x.2)
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hh
  exact hh

theorem two_dates (hn : 0 < n) {i j : Fin k} (h : i ≠ j) (a b : Fin n) :
    mean (fun w : Word n k => if w i = a ∧ w j = b then 1 else 0) = 1/(n:ℝ)^2 := by
  rw [two_draws hn h (fun x y => if x = a ∧ y = b then 1 else 0)]
  simp [ite_and, sum_ite_irrel]

/-- Equation (5.6). -/
theorem match_probability (hn : 0 < n) {i j : Fin k} (h : i ≠ j) :
    mean (fun w : Word n k => if w i = w j then 1 else 0) = 1/(n:ℝ) := by
  rw [two_draws hn h (fun x y => if x = y then 1 else 0)]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  field_simp
  ring

def prev (j : Fin k) (i : Fin j.val) : Fin k := ⟨i.val, i.isLt.trans j.isLt⟩

def pairs (w : Word n k) : ℝ :=
  ∑ j : Fin k, ∑ i : Fin j.val, if w (prev j i) = w j then 1 else 0

private theorem mean_sum {ι : Type} [Fintype ι] (f : ι → Word n k → ℝ) :
    mean (fun w => ∑ i, f i w) = ∑ i, mean (f i) := by
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem expected_pairs (hn : 0 < n) (k : ℕ) :
    mean (pairs (n:=n) (k:=k)) = (k:ℝ)*(k-1)/(2*n) := by
  have hi : ∀ j : Fin k, ∀ i : Fin j.val, prev j i ≠ j :=
    fun j i => ne_of_lt (show prev j i < j from i.isLt)
  unfold pairs
  rw [mean_sum (fun j w => ∑ i : Fin j.val, if w (prev j i) = w j then 1 else 0)]
  have he (j : Fin k) :
      mean (fun w : Word n k => ∑ i : Fin j.val, if w (prev j i) = w j then 1 else 0) =
        (j.val:ℝ) * (1/n) := by
    rw [mean_sum (fun i w => if w (prev j i) = w j then 1 else 0)]
    simp only [match_probability hn (hi j _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [he]
  rw [← sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i)]
  cases k with
  | zero => simp
  | succ k =>
    have h := congrArg (fun x : ℕ => (x:ℝ)) (sum_range_id_mul_two (k+1))
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.add_sub_cancel] at h
    apply (eq_div_iff (by positivity : 2*(n:ℝ) ≠ 0)).mpr
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [Nat.cast_add,Nat.cast_one] at h
    rw [← h]
    field_simp
    ring

theorem collision_bound (hn : 0 < n) (k : ℕ) :
    1 - distinct n k ≤ (k:ℝ)*(k-1)/(2*n) := by
  have hp (w : Word n k) : (if Function.Injective w then (0:ℝ) else 1) ≤ pairs w := by
    have nonneg (j : Fin k) (i : Fin j.val) :
        (0:ℝ) ≤ if w (prev j i) = w j then 1 else 0 := by split <;> norm_num
    have grouped (j : Fin k) :
        (0:ℝ) ≤ ∑ i : Fin j.val, if w (prev j i) = w j then 1 else 0 :=
      sum_nonneg fun i _ => nonneg j i
    have repeat_pair (a b : Fin k) (hab : a < b) (h : w a = w b) : 1 ≤ pairs w := by
      let i : Fin b.val := ⟨a.val,hab⟩
      refine le_trans ?_ (single_le_sum (fun j _ => grouped j) (mem_univ b))
      refine le_trans ?_ (single_le_sum (fun j _ => nonneg b j) (mem_univ i))
      rw [show prev b i = a from rfl, if_pos h]
    split
    · exact sum_nonneg fun j _ => grouped j
    · rename_i h
      simp only [Function.Injective, not_forall, _root_.not_imp] at h
      obtain ⟨a,b,he,hne⟩ := h
      exact (lt_or_gt_of_ne hne).elim (fun h => repeat_pair a b h he)
        (fun h => repeat_pair b a h he.symm)
  rw [← expected_pairs hn, mean, distinct]
  have hw : (0:ℝ) < Fintype.card (Word n k) := by rw [words]; positivity
  rw [← div_self hw.ne', ← sub_div, Fintype.card_subtype, ← sum_boole]
  apply div_le_div_of_nonneg_right _ hw.le
  rw [show (Fintype.card (Word n k):ℝ) = ∑ _ : Word n k, (1:ℝ) by simp, ← sum_sub_distrib]
  refine sum_le_sum fun w _ => ?_
  simpa only [sub_ite,sub_self,sub_zero] using hp w

theorem threshold_scale (hn : 0 < n) (k : ℕ) :
    (1/2 ≤ 1 - distinct n k → √(n:ℝ) ≤ k) ∧
    (2 * √(n:ℝ) + 1 ≤ k → 1/2 ≤ 1 - distinct n k) ∧
    (1 ≤ mean (pairs (n:=n) (k:=k)) → √(2*n:ℝ) ≤ k) ∧
    (√(2*n:ℝ) + 1 ≤ k → 1 ≤ mean (pairs (n:=n) (k:=k))) := by
  have hk : (0:ℝ) ≤ k := by positivity
  have hn' : (0:ℝ) ≤ n := by positivity
  rw [expected_pairs hn]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have he := (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp (h.trans (collision_bound hn k))
    exact sqrt_le_iff.mpr ⟨hk, by nlinarith⟩
  · intro h
    apply half_sufficient hn
    have hs := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith [sq_sqrt hn',mul_le_mul_of_nonneg_right hs hn',sqrt_nonneg (n:ℝ)]
  · intro h
    have he := (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp h
    exact sqrt_le_iff.mpr ⟨hk, by nlinarith⟩
  · intro h
    rw [le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)),sqrt_nonneg (2*(n:ℝ))]

theorem pair_thresholds (k : ℕ) :
    (1 ≤ mean (pairs (n:=365) (k:=k)) ↔ 28 ≤ k) ∧
    (1 ≤ mean (pairs (n:=669) (k:=k)) ↔ 38 ≤ k) := by
  rw [expected_pairs (by decide : 0 < 365), expected_pairs (by decide : 0 < 669)]
  norm_num
  have hk : (0:ℝ) ≤ k := by positivity
  constructor
  · by_cases h : 28 ≤ k
    · have h' : (28:ℝ) ≤ k := by exact_mod_cast h
      exact iff_of_true (by nlinarith) h
    · have h' : (k:ℝ) ≤ 27 := by exact_mod_cast (show k ≤ 27 by omega)
      exact iff_of_false (by nlinarith) h
  · by_cases h : 38 ≤ k
    · have h' : (38:ℝ) ≤ k := by exact_mod_cast h
      exact iff_of_true (by nlinarith) h
    · have h' : (k:ℝ) ≤ 37 := by exact_mod_cast (show k ≤ 37 by omega)
      exact iff_of_false (by nlinarith) h

end
end CLRS.Prob.Birthday
