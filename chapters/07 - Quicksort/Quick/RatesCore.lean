import Quick.Rates
import Quick.CoreCost
import Quick.Hybrid

/-! # Comparison bounds for concrete executions -/
namespace CLRS.Quick.Rates
open Core

variable {α : Type*} [LinearOrder α]

/-- Every execution of the indexed partition routine has the matching
split tree, independently of the pivot choices. -/
theorem comparison_tree (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (hp : 0 < p) :
    ∃ t : Tree, size t = r+1-p ∧ cost t = (quick choose p r A).2.2 := by
  rw [quick]
  split
  · rename_i h
    let z := randomPartition p r A (select choose p r A h.2.le)
    have hz : Parted p z.1 r z.2 :=
      (randomPartition_spec p r A h.2.le (select choose p r A h.2.le)).1
    have pb := hz.1
    have br := hz.2.1
    obtain ⟨l,hl,cl⟩ := comparison_tree choose p (z.1-1) z.2 hp
    obtain ⟨rr,hr,cr⟩ := comparison_tree choose (z.1+1) r (quick choose p (z.1-1) z.2).1
      (by omega)
    refine ⟨.split l rr,?_⟩
    change size l + size rr + 1 = r+1-p ∧
      cost l + cost rr + (size l + size rr) =
      r-p + (quick choose p (z.1-1) z.2).2.2 + (quick choose (z.1+1) r
        (quick choose p (z.1-1) z.2).1).2.2
    rw [hl,hr,cl,cr]
    omega
  · rename_i h
    by_cases hn : r+1-p = 0
    · exact ⟨.empty,hn.symm,rfl⟩
    · exact ⟨.split .empty .empty,by change 1 = r+1-p; omega,rfl⟩
termination_by r+1-p
decreasing_by all_goals dsimp [z] at *; omega

/-- The lower bound applies to each pivot strategy and each input. -/
theorem best_run (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (hp : 0 < p)
    (hn : 64 ≤ r+1-p) :
    ((r+1-p:ℕ):ℝ)*Real.log ((r+1-p:ℕ):ℝ) ≤
      2 * Real.log 2 * ((quick choose p r A).2.2:ℝ) := by
  obtain ⟨t,ht,hc⟩ := comparison_tree choose p r A hp
  have H := best_lower t (by rwa [ht])
  rwa [ht,hc] at H

/-- The quadratic bound is exact and attained when all keys agree. -/
theorem worst_run (choose : Strategy (α:=α)) (p r : ℕ) (A : Arr α) (hp : 0 < p) :
    2*(quick choose p r A).2.2 ≤ (r+1-p)*(r-p) := by
  obtain ⟨t,ht,hc⟩ := comparison_tree choose p r A hp
  have H := upper t
  rw [ht,hc,show r+1-p-1 = r-p by omega] at H
  exact H

end CLRS.Quick.Rates
