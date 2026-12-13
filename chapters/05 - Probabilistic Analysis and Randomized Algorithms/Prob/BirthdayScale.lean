import Prob.BirthdayPairs
import Prob.BirthdayWaiting
import Mathlib.Analysis.Asymptotics.Theta

/-! # Growth of the two thresholds and the first collision time

An independent second block can only reduce the probability of avoiding
collisions. This gives a geometric bound for the mean waiting time at the
scale of the median, without assuming that overlapping events are independent. -/

namespace CLRS.Prob.Birthday
open Real Asymptotics Filter Finset
noncomputable section

open Classical in
def firstLevel (P : ℕ → Prop) : ℕ :=
  if h : ∃ k, P k then Nat.find h else 0

def halfSize (n : ℕ) := firstLevel (fun k => 1/2 ≤ 1 - distinct n k)

def unitSize (n : ℕ) := firstLevel (fun k => 1 ≤ mean (pairs (n:=n) (k:=k)))

private theorem sandwich {n : ℕ} (hn : 0 < n) {P : ℕ → Prop}
    (low : ∀ k, P k → √(n:ℝ) ≤ k) (high : ∀ k : ℕ, 2 * √(n:ℝ) + 1 ≤ k → P k) :
    √(n:ℝ) ≤ firstLevel P ∧ (firstLevel P:ℝ) ≤ 4 * √(n:ℝ) ∧ P (firstLevel P) := by
  classical
  have h := high _ (Nat.le_ceil _)
  have he : ∃ k, P k := ⟨_,h⟩
  rw [firstLevel,dif_pos he]
  refine ⟨low _ (Nat.find_spec he),?_,Nat.find_spec he⟩
  refine (Nat.cast_le.mpr (Nat.find_min' he h)).trans ?_
  have h₁ : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * √(n:ℝ) + 1)]

theorem halfSize_bounds {n : ℕ} (hn : 0 < n) :
    √(n:ℝ) ≤ halfSize n ∧ (halfSize n:ℝ) ≤ 4 * √(n:ℝ) ∧ 1/2 ≤ 1 - distinct n (halfSize n) :=
  sandwich hn (P:=fun k => 1/2 ≤ 1 - distinct n k)
    (fun k => (threshold_scale hn k).1) (fun k => (threshold_scale hn k).2.1)

theorem unitSize_bounds {n : ℕ} (hn : 0 < n) :
    √(n:ℝ) ≤ unitSize n ∧ (unitSize n:ℝ) ≤ 4 * √(n:ℝ) ∧
      1 ≤ mean (pairs (n:=n) (k:=unitSize n)) := by
  refine sandwich hn (P:=fun k => 1 ≤ mean (pairs (n:=n) (k:=k))) ?_ ?_
  · intro k h
    exact (sqrt_le_sqrt (by linarith [(Nat.cast_nonneg (α:=ℝ) n)] : (n:ℝ) ≤ 2*n)).trans
      ((threshold_scale hn k).2.2.1 h)
  · intro k h
    apply (threshold_scale hn k).2.2.2
    have hh : √(2*n:ℝ) ≤ 2 * √(n:ℝ) :=
      sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]⟩
    linarith

theorem two_blocks (n i j : ℕ) :
    distinct n (i+j) ≤ distinct n i * distinct n j := by
  induction j with
  | zero => simp [distinct_zero]
  | succ j ih =>
    rw [← Nat.add_assoc, distinct_step, distinct_step n j, ← mul_assoc]
    exact mul_le_mul ih (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by omega : n-(i+j) ≤ n-j)) (by positivity))
      (by positivity) (mul_nonneg (distinct_nonneg _ _) (distinct_nonneg _ _))

theorem expectation_bounds {n : ℕ} (hn : 0 < n) :
    √(n:ℝ) ≤ 2 * expectation n ∧ expectation n ≤ 8 * √(n:ℝ) := by
  have hsum : expectation n = ∑ i ∈ range (n+1), distinct n i := by
    simp_rw [expectation_eq hn,distinct_eq]
  have hmono : Monotone (fun k => ∑ i ∈ range k, distinct n i) :=
    fun _ _ hab => sum_le_sum_of_subset_of_nonneg (range_mono hab)
      (fun i _ _ => distinct_nonneg n i)
  rw [hsum]
  constructor
  · have hsmall : √(n:ℝ) ≤ n := sqrt_le_iff.mpr ⟨by positivity, by
      have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith⟩
    have h := (Nat.ceil_le.mpr hsmall).trans (Nat.le_succ n)
    have hlow : ∑ _ ∈ range ⌈√(n:ℝ)⌉₊, (1:ℝ)/2 ≤ ∑ i ∈ range (n+1), distinct n i := by
      refine le_trans (sum_le_sum ?_) (hmono h)
      intro i hi
      have hi' := Nat.lt_ceil.mp (mem_range.mp hi)
      have := mt (threshold_scale hn i).1 (not_le_of_gt hi')
      linarith
    simp only [sum_const,card_range,nsmul_eq_mul] at hlow
    linarith [Nat.le_ceil (√(n:ℝ))]
  · let m := halfSize n
    obtain ⟨_,hm,h⟩ := halfSize_bounds hn
    have hu : ∑ j ∈ range m, distinct n j ≤ (m:ℝ) := by
      have hh : ∑ j ∈ range m, distinct n j ≤ ∑ _ ∈ range m, (1:ℝ) :=
        sum_le_sum fun j _ => (distinct_antitone hn (Nat.zero_le j)).trans (distinct_zero n).le
      simpa using hh
    have hv : ∑ j ∈ range (n+1), distinct n (m+j) ≤ (1/2) * ∑ j ∈ range (n+1), distinct n j := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => (two_blocks n m j).trans
        (mul_le_mul_of_nonneg_right (by unfold m; linarith) (distinct_nonneg _ _))
    have hw := hmono (show n+1 ≤ m+(n+1) by omega)
    simp only [sum_range_add (distinct n) m (n+1)] at hw
    change (m:ℝ) ≤ _ at hm
    linarith

private theorem scale {f : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n →
    √(n:ℝ) ≤ 2 * f n ∧ f n ≤ 8 * √(n:ℝ)) :
    f =Θ[atTop] (fun n : ℕ => √(n:ℝ)) := by
  have h' : ∀ᶠ n : ℕ in atTop, ‖√(n:ℝ)‖ ≤ 2 * ‖f n‖ ∧ ‖f n‖ ≤ 8 * ‖√(n:ℝ)‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨a,b⟩ := h n hn
    rw [Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg
      (show 0 ≤ f n by linarith [sqrt_nonneg (n:ℝ)])]
    exact ⟨a,b⟩
  exact ⟨IsBigO.of_bound _ (h'.mono fun _ e => e.2),IsBigO.of_bound _ (h'.mono fun _ e => e.1)⟩

theorem halfSize_theta : (fun n => (halfSize n:ℝ)) =Θ[atTop] (fun n : ℕ => √(n:ℝ)) := by
  refine scale fun n hn => ?_
  obtain ⟨a,b,_⟩ := halfSize_bounds hn
  constructor <;> linarith [sqrt_nonneg (n:ℝ)]

theorem unitSize_theta : (fun n => (unitSize n:ℝ)) =Θ[atTop] (fun n : ℕ => √(n:ℝ)) := by
  refine scale fun n hn => ?_
  obtain ⟨a,b,_⟩ := unitSize_bounds hn
  constructor <;> linarith [sqrt_nonneg (n:ℝ)]

theorem expectation_theta : expectation =Θ[atTop] (fun n : ℕ => √(n:ℝ)) :=
  scale fun _ hn => expectation_bounds hn

end
end CLRS.Prob.Birthday
