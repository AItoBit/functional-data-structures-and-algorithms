import DynamicProgramming.MatrixMemo
import DynamicProgramming.MatrixWork
import Mathlib.Algebra.BigOperators.Fin

namespace CLRS.DynamicProgramming.MatrixNaive

open IntervalDP MatrixMemo Finset
open scoped BigOperators

/-- Naive matrix recursion. It computes both children afresh at every cut.
The index d denotes d+1 factors; the second output counts recursive calls. -/
def run (large : Bool) (p : Penalty) (i : ℕ) (d : ℕ) : Cell × ℕ :=
  match d with
  | 0 => (base,1)
  | d+1 =>
    let results := List.ofFn (fun k : Fin (d+1) =>
      let l := run large p i k
      let r := run large p (i+k+1) (d-k)
      (combined p i (d+2) (k+1) l.1 r.1, l.2+r.2))
    ((best large (results.map Prod.fst)).getD base, 1+(results.map Prod.snd).sum)
termination_by d
decreasing_by all_goals have := k.isLt; omega

theorem run_spec (large : Bool) (p : Penalty) (i d : ℕ) :
    Optimal large p i (d+1) (run large p i d).1 ∧ (run large p i d).2 = 3^d := by
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    cases d with
    | zero =>
      rw [run]
      refine ⟨⟨rfl,rfl,?_⟩,rfl⟩
      intro q hq
      cases q with
      | leaf => exact direction_refl ..
      | split k l r => simp only [Shape] at hq; omega
    | succ d =>
      rw [run]
      let row (k : Fin (d+1)) : Cell × ℕ :=
        let l := run large p i k
        let r := run large p (i+k+1) (d-k)
        (combined p i (d+2) (k+1) l.1 r.1,l.2+r.2)
      have good (k : Fin (d+1)) : Qualified large p i (d+2) (Fin.cast (by omega) k) (row k).1 := by
        have h := k.isLt
        have pre := (ih k h i).1
        have suf := (ih (d-k) (by omega) (i+k+1)).1
        refine ⟨_,_,pre,?_,rfl⟩
        have e : d - k.val + 1 = d + 2 - (k.val + 1) := by omega
        simpa [e] using suf
      have allRows (ks : List (Fin (d+1))) :
          List.Forall₂ (Qualified large p i (d+2)) (ks.map (Fin.cast (by omega)))
            ((ks.map row).map Prod.fst) := by
        induction ks with
        | nil => exact .nil
        | cons k ks prev => exact .cons (good k) prev
      constructor
      · change Optimal large p i (d+2) ((best large ((List.ofFn row).map Prod.fst)).getD base)
        apply finish_optimal large p i (d+2) (by omega)
        have eq : (List.finRange (d+1)).map (Fin.cast (by omega)) = List.finRange (d+2-1) := by
          simp
        simpa only [eq,List.ofFn_eq_map] using allRows (List.finRange (d+1))
      · change 1 + ((List.ofFn row).map Prod.snd).sum = _
        rw [List.map_ofFn,List.sum_ofFn]
        have e (k : Fin (d+1)) : (Prod.snd ∘ row) k = 3^k.val + 3^(d-k.val) := by
          have hk := k.isLt
          simp only [Function.comp_def,row,(ih k hk i).2,(ih (d-k) (by omega) (i+k+1)).2]
        simp_rw [e]
        rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k : ℕ => 3^k),
          Fin.sum_univ_eq_sum_range (fun k : ℕ => 3^(d-k))]
        have r := sum_range_reflect (fun k : ℕ => 3^k) (d+1)
        simp only [Nat.add_sub_cancel] at r
        rw [r, ← two_mul]
        exact (MatrixChain.calls_closed_law.2 d).symm

theorem naive_matches_table (large : Bool) (p : Penalty) (d : ℕ) :
    (run large p 0 d).1.value = (solve large p (d+1)).value := by
  have a := (run_spec large p 0 d).1
  have b := solve_optimal large p (d+1) (by omega)
  have f := a.2.2 _ b.1
  have g := b.2.2 _ a.1
  rw [← b.2.1] at f
  rw [← a.2.1] at g
  cases large <;> simp only [Direction,Bool.false_eq_true,if_false,if_true] at f g <;> omega

end CLRS.DynamicProgramming.MatrixNaive
