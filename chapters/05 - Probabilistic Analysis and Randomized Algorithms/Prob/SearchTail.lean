import Prob.Search
import Prob.HiringLaw
import Prob.Occupancy

/-! # The stopping-time tail series

The word model used by the search procedure agrees with the finite
experiments in the indicator and occupancy sections. The identity for
truncated expectations yields convergence of the full survival series. -/

open Finset Filter Topology
noncomputable section
namespace CLRS.Prob.Bins
variable {n : ℕ}

theorem mean_eq_avg (t : ℕ) (f : List (Fin n) → ℝ) :
    mean t f = Indicators.avg (fun w : Fin t → Fin n => f (List.ofFn w)) := by
  simp [mean,Indicators.avg,Fintype.card_fun,div_eq_inv_mul]

theorem H_eq_hiring (n : ℕ) : H n = Hiring.H n := by
  simp only [H,Hiring.H,sum_range,one_div]

theorem occupancy_eq_hits (j : Fin n) {t : ℕ} (w : Fin t → Fin n) :
    occupancy j (List.ofFn w) = Occupancy.hits j w := by
  induction t with
  | zero => simp [occupancy,Occupancy.hits]
  | succ t ih =>
    rw [List.ofFn_succ]
    unfold occupancy at ih ⊢
    rw [List.count_cons,ih]
    unfold Occupancy.hits
    rw [Fin.sum_univ_succ,add_comm]
    simp

theorem mass_eq_prob (j : Fin n) (t k : ℕ) :
    mass j t k = Indicators.prob (fun w : Fin t → Fin n => Occupancy.hits j w = k) := by
  simp only [mass,mean_eq_avg,occupancy_eq_hits,Indicators.prob,Indicators.bit_ite]

end CLRS.Prob.Bins

namespace CLRS.Prob.Search
open Bins
variable {n : ℕ} (hit : Fin n → Bool) (s : Finset (Fin n))

/-- The expected incremental work of permitting a further draw is the
probability of still being unfinished at the previous horizon. -/
theorem extra_probe (hn : 0 < n) (t : ℕ) :
    mean (t+1) (probes hit s) = mean t (probes hit s) + mean t (pending hit s) := by
  induction t generalizing s with
  | zero =>
    by_cases h : s = ∅
    · subst s; unfold probes pending; simp [mean_const hn]
    rw [mean_succ]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp [probes,pending,run,h,hn']
  | succ t ih =>
    by_cases h : s = ∅
    · subst s; unfold probes pending; simp [mean_const hn]
    rw [mean_succ, mean_succ t (probes hit s), mean_succ t (pending hit s),
      ← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    have step (k : ℕ) :
        mean k (fun w => probes hit s (i::w)) =
        mean k (probes hit (advance hit s i)) + 1 := by
      unfold probes
      simp only [run,if_neg h,Nat.cast_succ,mean_add,mean_const hn]
    have wait : (fun w => pending hit s (i::w)) = pending hit (advance hit s i) := by
      funext w
      simp [pending,run,h]
    rw [step,step,wait,ih]
    ring

theorem finite_tail (hn : 0 < n) (t : ℕ) :
    ∑ i ∈ range t, mean i (pending hit s) = mean t (probes hit s) := by
  induction t with
  | zero => simp [probes,run]
  | succ t ih => rw [sum_range_succ, ih, extra_probe hit s hn]

theorem stopping_time (hn : 0 < n) (hs : s = ∅ ∨ targets hit ⊆ s) :
    HasSum (fun t => mean t (pending hit s)) (V hit s) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun t => mean_nonneg t (f := pending hit s) (fun w => by
      unfold pending; split <;> norm_num)) _).mpr
  simp_rw [finite_tail hit s hn]
  exact expected_probes hit s hn hs

theorem search_series (hn : 0 < n) :
    HasSum (fun t => mean t (pending hit univ))
      (if targets hit = ∅ then (n:ℝ) * Bins.H n else (n:ℝ) / (targets hit).card) := by
  have hh : (univ : Finset (Fin n)) ≠ ∅ :=
    ne_empty_of_mem (mem_univ (⟨0,hn⟩ : Fin n))
  simpa [V,hh] using stopping_time hit univ hn (Or.inr (subset_univ _))

end CLRS.Prob.Search
