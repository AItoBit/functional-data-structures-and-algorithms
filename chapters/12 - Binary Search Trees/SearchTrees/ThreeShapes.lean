import SearchTrees.PermutationDepth
import SearchTrees.Catalan

namespace CLRS.SearchTrees.RandomHeight

open Finset RandomFubini RandomDepth
open scoped BigOperators

def leftSize : Tree α → ℕ
  | .empty => 0
  | .node l _ _ => size l

def balancedThree : Tree Unit := .node (.node .empty () .empty) () (.node .empty () .empty)

theorem one_shape (t : Tree Unit) (h : size t = 1) :
    t = .node .empty () .empty := by
  cases t with
  | empty => simp [size] at h
  | node l x r =>
    cases x
    cases l <;> cases r <;> simp [size] at h ⊢

theorem balancedThree_iff (t : Tree Unit) (h : size t = 3) :
    leftSize t = 1 ↔ t = balancedThree := by
  constructor
  · intro l
    cases t with
    | empty => simp [leftSize] at l
    | node a x b =>
      cases x
      have ha : size a = 1 := l
      have hb : size b = 1 := by simp only [size, ha] at h; omega
      rw [one_shape a ha, one_shape b hb]
      rfl
  · rintro rfl
    rfl

/-- On a uniformly selected three-node shape there is one shape for which
the middle key is at the root, out of the five available shapes. -/
theorem uniform_shape_balanced :
    mean (fun t : { t : Tree Unit // size t = 3 } =>
      if leftSize t.val = 1 then (1:ℝ) else 0) = 1/5 := by
  classical
  let center : { t : Tree Unit // size t = 3 } := ⟨balancedThree, rfl⟩
  have E : Fintype.card { t : Tree Unit // size t = 3 } = 5 := by
    change Enumeration.count 3 = 5
    rw [Enumeration.count_choose]
    decide
  unfold mean
  rw [E, sum_eq_single center]
  · rfl
  · intro t _ h
    have H : leftSize t.val ≠ 1 :=
      fun he => h (Subtype.ext ((balancedThree_iff t.val t.property).mp he))
    exact if_neg H
  · simp

/-- On the recursive order sample, the same event has probability one
third because exactly one of the three equally likely root ranks is central. -/
theorem uniform_code_balanced :
    mean (fun c : Code 3 => if leftSize (codeTree 3 c) = 1 then (1:ℝ) else 0) = 1/3 := by
  rw [← mean_equiv (Code.step 2).symm]
  have eq (s : Σ i : Fin 3, Fin ((2 : ℕ).choose i) × (Code i × Code i.rev)) :
      leftSize (codeTree 3 ((Code.step 2).symm s)) = s.1.val := by
    rw [codeTree_step, leftSize, codeTree_size]
  simp_rw [eq]
  let f (i : Fin 3) (_ : Fin ((2 : ℕ).choose i) × (Code i × Code i.rev)) : ℝ :=
    if i.val = 1 then 1 else 0
  change mean (fun s : Σ i : Fin 3, Fin ((2 : ℕ).choose i) × (Code i × Code i.rev) => f s.1 s.2) = _
  rw [mean_sigma_uniform 2 (by decide) (code_fiber_card 2) f]
  letI (i : Fin 3) : Nonempty (Fin ((2 : ℕ).choose i) × (Code i × Code i.rev)) :=
    Fintype.card_pos_iff.mp (by rw [code_fiber_card 2]; decide)
  unfold f
  simp_rw [mean_const]
  unfold mean
  rw [Fin.sum_univ_three]
  norm_num

theorem relabel_leftSize (f : α → β) (t : Tree α) :
    leftSize (relabel f t) = leftSize t := by
  cases t <;> simp [relabel, leftSize, relabel_size]

theorem uniform_permutation_balanced :
    mean (fun p : Equiv.Perm (Fin 3) =>
      if leftSize (QuickCorrespondence.run .empty (List.ofFn p)).1 = 1 then (1:ℝ) else 0)
      = 1/3 := by
  rw [← mean_equiv (decodeEquiv 3)]
  have E (c : Code 3) :
      leftSize (QuickCorrespondence.run .empty (List.ofFn (decodeEquiv 3 c))).1 =
        leftSize (codeTree 3 c) := by
    change leftSize (QuickCorrespondence.run .empty (List.ofFn (decode 3 c))).1 = _
    rw [← decode_shape, relabel_leftSize]
  simp_rw [E]
  exact uniform_code_balanced


theorem distributions_differ :
    mean (fun t : { t : Tree Unit // size t = 3 } => if leftSize t.val = 1 then (1:ℝ) else 0) ≠
    mean (fun p : Equiv.Perm (Fin 3) =>
      if leftSize (QuickCorrespondence.run .empty (List.ofFn p)).1 = 1 then (1:ℝ) else 0) := by
  rw [uniform_shape_balanced, uniform_permutation_balanced]
  norm_num

end CLRS.SearchTrees.RandomHeight
