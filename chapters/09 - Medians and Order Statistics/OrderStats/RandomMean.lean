import OrderStats.RandomSelect
import OrderStats.AltBound
import Quick.CoreMean

/-! # Exact conditional expectation of randomized selection
At each nontrivial call a fresh uniform slot is sampled, independently
of the tape used in the recursive call. The same algorithm is evaluated
on the child determined by that slot. -/

namespace CLRS.OrderStats.RandomSelect

open CLRS.Quick.Core CLRS.OrderStats.Alt Finset
variable {α : Type*} [LinearOrder α]

noncomputable def expected (p t r : ℕ) (A : Arr α) : ℝ :=
  if h : 0 < p ∧ p < r then
    (r-p:ℕ) + (∑ i : Fin (r+1-p),
      let z := randomPartition p r A i
      have _bound := (randomPartition_spec p r A h.2.le i).1
      if t < z.1 then expected p t (z.1-1) z.2
      else if z.1 < t then expected (z.1+1) t r z.2
      else 0) / ((r+1-p:ℕ):ℝ)
  else 0
termination_by r+1-p
decreasing_by all_goals have := _bound.1; have := _bound.2.1; omega

noncomputable def meanRank (n t : ℕ) : ℝ :=
  if _h : 1 < n then
    (n:ℝ)-1 + (∑ j : Fin n, meanRank (nextSize n t j.val) (nextRank t j.val)) / n
  else 0
termination_by n
decreasing_by
  have := j.isLt
  unfold nextSize
  split_ifs <;> omega

theorem meanRank_zero (t : ℕ) : meanRank 0 t = 0 := by rw [meanRank,dif_neg (by omega)]
theorem meanRank_one (t : ℕ) : meanRank 1 t = 0 := by rw [meanRank,dif_neg (by omega)]

theorem meanRank_recurrence (n t : ℕ) (hn : 0 < n) (ht : t < n) :
    meanRank n t = (n:ℝ)-1 +
      (∑ j ∈ range n, meanRank (nextSize n t j) (nextRank t j)) / n := by
  by_cases h : 1 < n
  · rw [meanRank,dif_pos h]
    rw [Fin.sum_univ_eq_sum_range (fun j => meanRank (nextSize n t j) (nextRank t j))]
  · have e : n = 1 := by omega
    subst n
    have e : t = 0 := by omega
    subst t
    simp [meanRank_one,meanRank_zero,nextSize,nextRank]

theorem expected_eq (p t r : ℕ) (A : Arr α) (hp : 0 < p)
    (pt : p ≤ t) (d : DistinctOn p r A) : expected p t r A = meanRank (r+1-p) (t-p) := by
  by_cases pr : p < r
  · have hn : 1 < r+1-p := by omega
    let n := r+1-p
    let e := rankEquiv pr.le d
    let F (i : Fin n) : ℝ := meanRank (nextSize n (t-p) i.val) (nextRank (t-p) i.val)
    have summand (i : Fin n) :
        (let z := randomPartition p r A i
         if t < z.1 then expected p t (z.1-1) z.2
         else if z.1 < t then expected (z.1+1) t r z.2 else 0) = F (e i) := by
      let z := randomPartition p r A i
      obtain ⟨H,_,P⟩ := randomPartition_spec p r A pr.le i
      have lo : p ≤ z.1 := H.1
      have hi : z.1 ≤ r := H.2.1
      have d' := P.distinct d
      have dl : DistinctOn p (z.1-1) z.2 := by
        intro a ha b hb h
        exact d' ⟨ha.1,by have := ha.2; omega⟩ ⟨hb.1,by have := hb.2; omega⟩ h
      have dr : DistinctOn (z.1+1) r z.2 := by
        intro a ha b hb h
        exact d' ⟨by have := ha.1; omega,ha.2⟩ ⟨by have := hb.1; omega,hb.2⟩ h
      change (if t < z.1 then expected p t (z.1-1) z.2
        else if z.1 < t then expected (z.1+1) t r z.2 else 0) =
        meanRank (nextSize n (t-p) (z.1-p)) (nextRank (t-p) (z.1-p))
      by_cases less : t < z.1
      · have e : t-p < z.1-p := by omega
        rw [if_pos less,nextSize,if_pos e,nextRank,if_pos e,
          expected_eq p t (z.1-1) z.2 hp pt dl]
        congr 1; omega
      · have e : ¬ t-p < z.1-p := by omega
        rw [if_neg less,nextSize,if_neg e,nextRank,if_neg e]
        by_cases more : z.1 < t
        · have f : z.1-p < t-p := by omega
          rw [if_pos more,if_pos f,expected_eq (z.1+1) t r z.2 (by omega) (by omega) dr]
          unfold n
          congr 1 <;> omega
        · have f : ¬ z.1-p < t-p := by omega
          rw [if_neg more,if_neg f,meanRank_zero]
    rw [expected,dif_pos ⟨hp,pr⟩,meanRank,dif_pos hn]
    dsimp only
    have s : (∑ i : Fin n,
      let z := randomPartition p r A i
      if t < z.1 then expected p t (z.1-1) z.2
      else if z.1 < t then expected (z.1+1) t r z.2 else 0) =
      (∑ i : Fin n, F (e i)) := sum_congr rfl fun i _ => summand i
    change (r-p:ℕ) + _ / (n:ℝ) = (n:ℝ)-1 + (∑ i : Fin n, F i) / n
    rw [s,e.sum_comp]
    have hn' : n = r-p+1 := by unfold n; omega
    have toll : ((r-p:ℕ):ℝ) = (n:ℝ)-1 := by rw [hn',Nat.cast_add]; norm_num
    rw [toll]
  · rw [expected,dif_neg (by omega),meanRank,dif_neg (by omega)]
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega


theorem expected_linear (p t r : ℕ) (A : Arr α) (hp : 0 < p)
    (pt : p ≤ t) (tr : t ≤ r) (d : DistinctOn p r A) :
    expected p t r A ≤ 4*((r+1-p:ℕ):ℝ) := by
  rw [expected_eq p t r A hp pt d]
  exact linear_of_recurrence meanRank meanRank_zero meanRank_recurrence _ _ (Or.inl (by omega))

theorem meanRank_nonneg (n t : ℕ) : 0 ≤ meanRank n t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rw [meanRank]
    split
    · rename_i h
      have hN : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      apply add_nonneg (sub_nonneg.mpr hN)
      apply div_nonneg _ (by positivity)
      apply sum_nonneg
      intro j _
      apply ih _ _ _
      have := j.isLt
      unfold nextSize
      split_ifs <;> omega
    · exact le_rfl

theorem expected_lower (p t r : ℕ) (A : Arr α) (hp : 0 < p)
    (pt : p ≤ t) (d : DistinctOn p r A) : (r-p:ℕ) ≤ expected p t r A := by
  rw [expected_eq p t r A hp pt d,meanRank]
  split
  · have H : ((r+1-p:ℕ):ℝ)-1 = (r-p:ℕ) := by
      rw [show r+1-p = r-p+1 by omega, Nat.cast_add]
      norm_num
    rw [H]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun j _ => meanRank_nonneg _ _) (by positivity))
  · have e : r-p = 0 := by omega
    simp [e]

/-- Exercise 9.2-2. Fix the counterfactual branch before sampling the
pivot. Its continuation work uses a separate fresh tape. Factoring the
product average gives exactly the independent indicator identity. -/
theorem fresh_indicator {n : ℕ} (e : Fin n ≃ Fin n) (k : Fin n)
    {Ω : Type*} [Fintype Ω] (work : Ω → ℝ) :
    (∑ j : Fin n, ∑ ω : Ω, if e j = k then work ω else 0) /
        ((n:ℝ) * (Fintype.card Ω:ℝ)) =
    (1/(n:ℝ))*((∑ ω : Ω, work ω)/(Fintype.card Ω:ℝ)) := by
  rw [e.sum_comp (fun j => ∑ ω : Ω, if j = k then work ω else 0)]
  have sum (j : Fin n) : (∑ ω : Ω, if j = k then work ω else 0) =
      if j = k then ∑ ω : Ω, work ω else 0 := by
    by_cases h : j = k <;> simp [h]
  simp_rw [sum]
  rw [Finset.sum_ite_eq' _ _ (fun _ => ∑ ω : Ω, work ω), if_pos (mem_univ k)]
  ring

end CLRS.OrderStats.RandomSelect
