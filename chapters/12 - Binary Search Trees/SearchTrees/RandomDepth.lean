import SearchTrees.Core
import SearchTrees.RandomCode
import SearchTrees.RandomFubini
import SearchTrees.PathMeans

namespace CLRS.SearchTrees.RandomDepth

open scoped BigOperators
open Finset RandomHeight RandomFubini

/-- Node depths in preorder, measured by edges from the root. -/
def depths : Tree α → List ℕ
  | .empty => []
  | .node l _ r => 0 :: (depths l).map (· + 1) ++ (depths r).map (· + 1)

def pathLength : Tree α → ℕ
  | .empty => 0
  | .node l _ r => pathLength l + pathLength r + size l + size r

theorem depths_length (t : Tree α) : (depths t).length = size t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [depths, size, hl, hr, Nat.add_assoc, Nat.add_comm]

theorem sum_increment (d : List ℕ) : (d.map (· + 1)).sum = d.sum + d.length := by
  induction d with
  | nil => rfl
  | cons a d ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem depths_sum (t : Tree α) : (depths t).sum = pathLength t := by
  induction t with
  | empty => rfl
  | node l x r hl hr =>
    simp only [depths, List.sum_append, List.sum_cons, zero_add, sum_increment, hl, hr,
      depths_length, pathLength]
    omega

/-- Average depth of the nodes of a fixed tree, with value zero on the empty tree. -/
noncomputable def averageDepth (t : Tree α) : ℝ := ((depths t).sum : ℝ) / (depths t).length

theorem averageDepth_path (t : Tree α) :
    averageDepth t = (pathLength t : ℝ) / size t := by simp [averageDepth, depths_sum, depths_length]

theorem pathLength_node (l : Tree α) (x : α) (r : Tree α) :
    pathLength (.node l x r) = pathLength l + pathLength r + size (.node l x r) - 1 := by
  simp only [pathLength, size]
  omega

/-- Erase keys from the tree specified by a recursive rank-order code. -/
def codeTree : (n : ℕ) → Code n → Tree Unit
  | 0, _ => .empty
  | n+1, c =>
    let s := Code.step n c
    .node (codeTree s.1 s.2.2.1) () (codeTree s.1.rev s.2.2.2)
termination_by n _ => n
decreasing_by exact (Code.step n c).1.isLt; exact (Code.step n c).1.rev.isLt

theorem codeTree_step (n : ℕ) (s : Σ i : Fin (n+1), Fin (n.choose i) × (Code i × Code i.rev)) :
    codeTree (n+1) ((Code.step n).symm s) = .node (codeTree s.1 s.2.2.1) () (codeTree s.1.rev s.2.2.2) := by
  rw [codeTree, Equiv.apply_symm_apply]

theorem codeTree_size (n : ℕ) (c : Code n) : size (codeTree n c) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [codeTree, size]
    | succ n =>
      obtain ⟨s, rfl⟩ := (Code.step n).symm.surjective c
      rw [codeTree_step, size, ih _ s.1.isLt, ih _ s.1.rev.isLt, rev_val]
      have := s.1.isLt
      omega

/-- Average under the uniform distribution on the n! recursive rank-order codes. -/
noncomputable def pathMean (n : ℕ) : ℝ :=
  mean (fun c : Code n => (pathLength (codeTree n c) : ℝ))

theorem pathMean_zero : pathMean 0 = 0 := by
  unfold pathMean
  have eq : (fun c : Code 0 => (pathLength (codeTree 0 c) : ℝ)) = fun _ => 0 := by
    funext c
    simp [codeTree, pathLength]
  rw [eq, mean_const]

theorem pathMean_succ (n : ℕ) :
    pathMean (n+1) = ((∑ i : Fin (n+1), (pathMean i + pathMean (n-i) + (n : ℝ))) / (n+1)) := by
  unfold pathMean at *
  rw [← mean_equiv (Code.step n).symm]
  rw [mean_sigma_uniform (Nat.factorial n) (Nat.factorial_pos n) (code_fiber_card n)
    (fun i z => (pathLength (codeTree (n+1) ((Code.step n).symm ⟨i,z⟩)) : ℝ))]
  conv_lhs => unfold mean
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change mean (fun z : Fin (n.choose i) × (Code i × Code i.rev) =>
      (pathLength (codeTree (n+1) ((Code.step n).symm ⟨i,z⟩)) : ℝ)) = _
    have eq (z : Fin (n.choose i) × (Code i × Code i.rev)) :
        (pathLength (codeTree (n+1) ((Code.step n).symm ⟨i,z⟩)) : ℝ) =
          (pathLength (codeTree i z.2.1) : ℝ) + (pathLength (codeTree i.rev z.2.2) : ℝ) + (n : ℝ) := by
      rw [codeTree_step, pathLength, codeTree_size, codeTree_size]
      have en : (i : ℕ) + (i.rev : ℕ) = n := by rw [rev_val]; have := i.isLt; omega
      exact_mod_cast (show pathLength (codeTree i z.2.1) + pathLength (codeTree i.rev z.2.2) +
        (i : ℕ) + (i.rev : ℕ) = _ by omega)
    simp_rw [eq]
    letI := shuffle_nonempty i
    rw [mean_add, mean_prod_pair (Ω := Fin (n.choose i))
      (fun c : Code i => (pathLength (codeTree i c) : ℝ))
      (fun c : Code i.rev => (pathLength (codeTree i.rev c) : ℝ)), mean_const]
    rw [rev_val]
  · simp

theorem pathMean_rootLaw : PathMeans.RootLaw pathMean := by
  refine ⟨pathMean_zero, fun n => ?_⟩
  rw [pathMean_succ, Fin.sum_univ_eq_sum_range (fun i => pathMean i + pathMean (n-i) + (n : ℝ))]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hn.ne']

theorem pathMean_exact (n : ℕ) :
    pathMean n = 2*((n : ℝ)+1)*PathMeans.H n - 4*n :=
  PathMeans.path_mean_exact pathMean_rootLaw n

theorem averageMeanDepth (n : ℕ) (hn : 0 < n) :
    mean (fun c : Code n => averageDepth (codeTree n c)) ≤ 4 * (1 + Real.log n) := by
  simp only [averageDepth_path, codeTree_size, mean, ← Finset.sum_div]
  rw [div_div, mul_comm (n : ℝ), ← div_div]
  exact PathMeans.mean_depth_upper pathMean_rootLaw n hn

end CLRS.SearchTrees.RandomDepth
