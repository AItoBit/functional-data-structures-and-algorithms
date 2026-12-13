import OrderStats.RandomMean

/-! # Characterizing the selected key, including duplicates -/
namespace CLRS.OrderStats.RandomSelect

open CLRS.Quick.Core Finset
variable {α : Type*} [LinearOrder α]

theorem selected_smaller_upper {p t r : ℕ} {B : Arr α}
    (s : Selected p t r B) : smaller p r B (B t) ≤ t-p := by
  unfold smaller
  rw [← Nat.card_Ico]
  apply card_le_card
  intro i hi
  obtain ⟨hb,low⟩ := mem_filter.mp hi
  obtain ⟨pi,ir⟩ := mem_Icc.mp hb
  refine mem_Ico.mpr ⟨pi, ?_⟩
  apply lt_of_not_ge
  intro q
  rcases q.eq_or_lt with e|e
  · exact (lt_irrefl _) (by simpa only [e] using low)
  · exact (not_lt_of_ge (s.2 i e ir)) low

theorem selected_smaller_lower {p t r : ℕ} {B : Arr α} {x : α}
    (tr : t ≤ r) (s : Selected p t r B) (h : B t < x) :
    t+1-p ≤ smaller p r B x := by
  unfold smaller
  rw [← Nat.card_Icc]
  apply card_le_card
  intro i hi
  obtain ⟨pi,it⟩ := mem_Icc.mp hi
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pi,it.trans tr⟩,?_⟩
  rcases it.eq_or_lt with e|e
  · simpa only [e] using h
  · exact (s.1 i pi e).trans_lt h

theorem selected_unique {p t r : ℕ} {A B C : Arr α}
    (pt : p ≤ t) (tr : t ≤ r) (pb : Permutes p r A B) (pc : Permutes p r A C)
    (sb : Selected p t r B) (sc : Selected p t r C) : B t = C t := by
  apply le_antisymm
  · apply le_of_not_gt
    intro e
    have low := selected_smaller_lower tr sc e
    have up := selected_smaller_upper sb
    rw [smaller_perm pc, ← smaller_perm pb] at low
    omega
  · apply le_of_not_gt
    intro e
    have low := selected_smaller_lower tr sb e
    have up := selected_smaller_upper sc
    rw [smaller_perm pb, ← smaller_perm pc] at low
    omega

/-- On any sorted permutation of the input block, the indicated slot
contains exactly the value returned by selection. -/
theorem selectKey_eq_sorted (choose : Strategy (α:=α)) (p r i : ℕ) (A B : Arr α)
    (hp : 0 < p) (hi : 1 ≤ i) (hr : i ≤ r+1-p) (perm : Permutes p r A B)
    (ordered : SortedOn p r B) : selectKey choose p r i A = B (p+i-1) := by
  let t := p+i-1
  have pt : p ≤ t := by unfold t; omega
  have tr : t ≤ r := by unfold t; omega
  obtain ⟨h,s⟩ := run_correct choose p t r A hp pt tr
  exact selected_unique pt tr h perm s
    ⟨fun j pj jt => ordered j t pj jt.le tr, fun j tj jr => ordered t j pt tj.le jr⟩


open Filter Asymptotics in
/-- Uniformly over every sequence of distinct-key inputs and valid targets. -/
theorem expected_theta (arrays : ℕ → Arr α) (rank : ℕ → ℕ)
    (valid : ∀ n : ℕ, 0 < n → 1 ≤ rank n ∧ rank n ≤ n)
    (d : ∀ n : ℕ, DistinctOn 1 n (arrays n)) :
    (fun n : ℕ => expected 1 (rank n) n (arrays n)) =Θ[atTop] (fun n : ℕ => (n:ℝ)) := by
  constructor
  · apply IsBigO.of_bound 4
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨hl,hu⟩ := valid n hn
    have low := expected_lower 1 (rank n) n (arrays n) (by decide) hl (d n)
    have hnon : 0 ≤ expected 1 (rank n) n (arrays n) := (Nat.cast_nonneg _).trans low
    rw [Real.norm_of_nonneg hnon,Real.norm_of_nonneg (Nat.cast_nonneg n)]
    simpa using expected_linear 1 (rank n) n (arrays n) (by decide) hl hu (d n)
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    obtain ⟨hl,_⟩ := valid n (by omega)
    have low := expected_lower 1 (rank n) n (arrays n) (by decide) hl (d n)
    have hnon : 0 ≤ expected 1 (rank n) n (arrays n) := (Nat.cast_nonneg _).trans low
    rw [Real.norm_of_nonneg hnon,Real.norm_of_nonneg (Nat.cast_nonneg n)]
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at low
    have v : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith

end CLRS.OrderStats.RandomSelect
