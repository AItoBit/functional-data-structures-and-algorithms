import Prob.OnlineLaw
import Prob.Shuffle

/-! # The stopping rule and its trace distribution

The list scan computes the initial maximum just once. The proof identifies
the returned index with the minimum in the specification, then checks
that changing unseen scores cannot change the stopping decision.
-/

namespace CLRS.Prob.Online
open Finset
variable {n k : ℕ} [NeZero n]

def threshold (p : Fin n → Fin n) (hk : 0 < k) :=
  ((front n k).image p).max' (image_nonempty.mpr (front_nonempty n hk))

def passes (p : Fin n → Fin n) (k : ℕ) (cut : Fin n) (j : Fin n) : Bool :=
  if k ≤ j.val then decide (cut < p j) else false

/-- After rejecting k applicants, stop on the first higher score. -/
def scan (p : Fin n → Fin n) (hk : 0 < k) : Fin n :=
  let cut := threshold p hk
  ((List.finRange n).find? (passes p k cut)).getD (last n)

theorem passes_iff (p : Order n) (hk : 0 < k) (j : Fin n) :
    passes p k (threshold p hk) j = true ↔ j ∈ eligible p k := by
  rw [mem_eligible]
  simp [passes,threshold,max'_lt_iff]

theorem scan_eq (p : Order n) (hk : 0 < k) : scan p hk = hire p k := by
  let f := passes p k (threshold p hk)
  change ((List.finRange n).find? f).getD (last n) = _
  cases he : (List.finRange n).find? f with
  | none =>
    have h : ¬(eligible p k).Nonempty := by
      rintro ⟨j,hj⟩
      exact List.find?_eq_none.mp he j (List.mem_finRange j) ((passes_iff p hk j).mpr hj)
    rw [hire, dif_neg h]
    rfl
  | some i =>
    obtain ⟨hi,as,bs,hs,hh⟩ := List.find?_eq_some_iff_append.mp he
    have hm := (passes_iff p hk i).mp hi
    have h : (eligible p k).Nonempty := ⟨i,hm⟩
    rw [hire, dif_pos h]
    refine le_antisymm ?_ (min'_le _ i hm)
    let j := (eligible p k).min' h
    have hj : f j = true := (passes_iff p hk j).mpr (min'_mem _ h)
    have hmem := List.mem_finRange j
    rw [hs,List.mem_append,List.mem_cons] at hmem
    rcases hmem with ha | heq | hb
    · have hp := hh j ha
      simp [hj] at hp
    · exact le_of_eq heq.symm
    · have sorted : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hlt
        rw [List.getElem_finRange,List.getElem_finRange]
        exact hlt
      rw [hs,List.pairwise_append] at sorted
      exact (List.pairwise_cons.mp sorted.2.1).1 j hb |>.le

private theorem hire_min (p : Order n) (j : Fin n) (hj : j ∈ eligible p k) : hire p k ≤ j := by
  rw [hire,dif_pos (show (eligible p k).Nonempty from ⟨j,hj⟩)]
  exact min'_le _ j hj

private theorem before_last (p : Order n) {j : Fin n} (hj : hire p k < j) :
    hire p k ∈ eligible p k := by
  rcases hire_spec p k with h | h
  · exact h.1
  · rw [h.2] at hj
    change n - 1 < j.val at hj
    omega

/-- Agreement of relative ranks through the selected applicant suffices.
Nothing is assumed about scores after the first decision to hire. -/
theorem stopping_rule (p q : Order n) (k : ℕ)
    (h : ∀ i j, i ≤ hire p k → j ≤ hire p k → (p i < p j ↔ q i < q j)) :
    hire p k = hire q k := by
  have same (j : Fin n) (hj : j ≤ hire p k) : j ∈ eligible p k ↔ j ∈ eligible q k := by
    rw [mem_eligible,mem_eligible]
    apply and_congr_right
    intro hkj
    exact forall_congr' fun i => forall_congr' fun hi =>
      h i j (le_trans ((mem_front.mp hi).le.trans hkj : i ≤ j) hj) hj
  apply le_antisymm
  · apply le_of_not_gt; intro e
    exact not_le.mpr e (hire_min p _ ((same _ e.le).mpr (before_last q e)))
  · apply le_of_not_gt; intro e
    exact not_le.mpr e (hire_min q _ ((same _ le_rfl).mp (before_last p e)))

/-- The probability formula applies to the actual stopping scan on a
Fisher–Yates trace, for any fixed assignment of ranks to input positions. -/
theorem shuffled_success (input : Order n) (hk : 0 < k) (hkn : k < n) :
    Shuffle.chance (fun t =>
      scan (input * Shuffle.fisher n t : Order n) hk =
        best (input * Shuffle.fisher n t) n) = formula n k := by
  rw [← probability_eq hk hkn]
  unfold Shuffle.chance probability mean
  rw [Shuffle.tracenum,card_filter,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,scan_eq]
  congr 1
  exact ((Shuffle.fisherEquiv n).trans (Equiv.mulLeft input)).sum_comp
    (fun p : Order n => if hire p k = best p n then (1:ℝ) else 0)

end CLRS.Prob.Online
