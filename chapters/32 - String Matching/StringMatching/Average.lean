import StringMatching.Core
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace CLRS.StringMatching

variable {d : ℕ}

abbrev Column (d : ℕ) := Fin d × Fin d

/-- Count comparisons in one alignment, stopping at its first unequal column. -/
def columnComparisons : (m : ℕ) → (Fin m → Column d) → ℕ
  | 0, _ => 0
  | m+1, a => if (a 0).1=(a 0).2 then 1+columnComparisons m (fun j => a j.succ) else 1

def comparisonTotal (d m : ℕ) : ℕ := ∑ a : Fin m → Column d, columnComparisons m a

theorem comparisonTotal_zero (d : ℕ) : comparisonTotal d 0 = 0 := by
  simp [comparisonTotal,columnComparisons]

theorem comparisonTotal_succ (d m : ℕ) :
    comparisonTotal d (m+1) = (d*d)^(m+1) + d*comparisonTotal d m := by
  unfold comparisonTotal
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Column d)).sum_comp
    (fun a => columnComparisons (m+1) a),Fintype.sum_prod_type]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,columnComparisons,Fin.cons_zero,Fin.cons_succ]
  have term (a : Column d) (x : Fin m → Column d) :
      (if a.1=a.2 then 1+columnComparisons m x else 1) =
        1+(if a.1=a.2 then columnComparisons m x else 0) := by
    split <;> simp_all
  simp_rw [term]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Fintype.card_pi,Fintype.card_prod,
    Fintype.card_fin,Finset.prod_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [Fintype.sum_prod_type]
  have scaled (a : Fin d) :
    (∑ b : Fin d, ∑ x : Fin m → Column d, if a=b then columnComparisons m x else 0) =
      ∑ x : Fin m → Column d, columnComparisons m x := by
    rw [Finset.sum_comm]
    simp
  simp_rw [scaled,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [pow_succ,Nat.mul_comm]

/-- Expected comparisons for one alignment among all uniformly chosen column sequences. -/
def uniformExpected (d m : ℕ) : ℚ := (comparisonTotal d m : ℚ) / (d*d : ℕ)^m

theorem uniformExpected_succ (d m : ℕ) (hd : 0 < d) :
    uniformExpected d (m+1) = 1+uniformExpected d m/d := by
  have nz : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold uniformExpected
  rw [comparisonTotal_succ]
  push_cast
  field_simp [nz,pow_succ]
  <;> ring

theorem uniformExpected_geometric (d m : ℕ) (hd : 0 < d) :
    uniformExpected d m = ∑ k ∈ Finset.range m, (1/(d : ℚ))^k := by
  induction m with
  | zero => simp [uniformExpected,comparisonTotal_zero]
  | succ m ih =>
    rw [uniformExpected_succ d m hd,ih,Finset.sum_range_succ']
    rw [div_eq_mul_inv,Finset.sum_mul]
    simp only [pow_succ, one_div,pow_zero]
    exact add_comm _ _

theorem uniformExpected_closed_form (d m : ℕ) (hd : 2 ≤ d) :
    uniformExpected d m = (1-(1/(d : ℚ))^m)/(1-1/(d : ℚ)) := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have lt : 1/(d : ℚ) < 1 := (div_lt_iff₀ hd0).mpr (by linarith)
  rw [uniformExpected_geometric d m (by omega),eq_div_iff (sub_ne_zero.mpr lt.ne')]
  linear_combination -(geom_sum_mul (1/(d : ℚ)) m)

theorem uniformExpected_le_two (d m : ℕ) (hd : 2 ≤ d) :
    uniformExpected d m ≤ 2 := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast hd
  induction m with
  | zero => simp [uniformExpected,comparisonTotal_zero]
  | succ m ih =>
    rw [uniformExpected_succ _ _ (by omega)]
    have b : uniformExpected d m / d ≤ 1 := (div_le_iff₀ hd0).mpr (by linarith)
    linarith

theorem columnComparisons_prefix (m : ℕ) (a : Fin m → Column d) :
    columnComparisons m a = (prefixCheck
      (List.ofFn fun i => (a i).1) (List.ofFn fun i => (a i).2)).2 := by
  induction m with
  | zero => simp [columnComparisons,prefixCheck]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ,columnComparisons,prefixCheck]
    split <;> simp [*,ih,Nat.add_comm]

theorem prefix_cost_trim [DecidableEq α] (p t : List α) :
    (prefixCheck p (t.take p.length)).2 = (prefixCheck p t).2 := by
  induction p generalizing t with
  | nil => simp [prefixCheck]
  | cons a p ih =>
    cases t with
    | nil => simp [prefixCheck]
    | cons b t =>
      simp only [List.length_cons,List.take_succ_cons,prefixCheck]
      split <;> simp [ih]

theorem comparison_at_alignment (m : ℕ) (a : Fin m → Column d) (before after : List (Fin d)) :
    (prefixCheck (List.ofFn fun i => (a i).1)
      ((before ++ List.ofFn (fun i => (a i).2) ++ after).drop before.length)).2 =
        columnComparisons m a := by
  rw [← prefix_cost_trim,columnComparisons_prefix]
  simp [List.append_assoc,List.take_append]

/-- Summing marginal expectations requires no independence between alignments. -/
theorem naive_expected_total_le (n m d : ℕ) (hd : 2 ≤ d) :
    ((n+1-m : ℕ) : ℚ)*uniformExpected d m ≤ 2*((n+1-m : ℕ) : ℚ) := by
  rw [mul_comm (2 : ℚ)]
  exact mul_le_mul_of_nonneg_left (uniformExpected_le_two d m hd) (by positivity)

end CLRS.StringMatching
