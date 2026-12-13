import SearchTrees.PermutationReplay

namespace CLRS.SearchTrees.RandomHeight

open QuickCorrespondence RandomDepth RandomFubini

theorem relabel_comp (f : α → β) (g : β → γ) (t : Tree α) :
    relabel g (relabel f t) = relabel (g ∘ f) t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [relabel, hl, hr]

theorem relabel_size (f : α → β) (t : Tree α) :
    size (relabel f t) = size t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [relabel, size, hl, hr]

theorem relabel_path (f : α → β) (t : Tree α) :
    pathLength (relabel f t) = pathLength t := by
  induction t with
  | empty => rfl
  | node l x r hl hr => simp [relabel, pathLength, hl, hr, relabel_size]

theorem run_empty_relabel_shape [LinearOrder α] [LinearOrder β]
    (f : α → β) (m : StrictMono f) (xs : List α) :
    relabel (fun _ => ()) (run .empty (xs.map f)).1 = relabel (fun _ => ()) (run .empty xs).1 := by
  have h := relabel_run f m .empty xs
  change (run .empty (xs.map f)).1 = relabel f (run .empty xs).1 at h
  rw [h, relabel_comp]

theorem decode_shape (n : ℕ) (u : Code n) :
    relabel (fun _ => ()) (run .empty (List.ofFn (decode n u))).1 = codeTree n u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [codeTree]; rfl
    | succ n =>
      rw [← (Code.step n).symm_apply_apply u]
      generalize Code.step n u = v
      obtain ⟨i,j,l,r⟩ := v
      rw [codeTree_step, decode_step, List.ofFn_succ]
      simp only [withRoot_zero, withRoot_succ]
      rw [run]
      change relabel (fun _ => ()) (run (.node .empty i .empty) _).1 = _
      rw [(run_node .empty i .empty _).1, relabel, key_filter_left i j, key_filter_right i j]
      rw [run_empty_relabel_shape (leftKey i) (fun _ _ h => h),
        run_empty_relabel_shape (rightKey i) (fun a b h => show i.val + 1 + a.val < i.val + 1 + b.val by omega),
        ih i i.isLt l, ih i.rev i.rev.isLt r]

theorem permutation_path_eq (n : ℕ) :
    mean (fun p : Equiv.Perm (Fin n) => (pathLength (run .empty (List.ofFn p)).1 : ℝ))
      = pathMean n := by
  rw [← mean_equiv (decodeEquiv n)]
  unfold pathMean
  apply congrArg mean
  funext u
  change (pathLength (run .empty (List.ofFn (decode n u))).1 : ℝ) = _
  rw [← decode_shape, relabel_path]

/-- Problem 12-3 for repeated insertion of genuinely uniform permutations. -/
theorem permutation_mean_depth (n : ℕ) (hn : 0 < n) :
    mean (fun p : Equiv.Perm (Fin n) => averageDepth (run .empty (List.ofFn p)).1)
      ≤ 4 * (1 + Real.log n) := by
  have h := PathMeans.mean_depth_upper pathMean_rootLaw n hn
  have E (p : Equiv.Perm (Fin n)) :
      averageDepth (run .empty (List.ofFn p)).1 =
        (n : ℝ)⁻¹ * pathLength (run .empty (List.ofFn p)).1 := by
    rw [averageDepth_path, run_size, size, List.length_ofFn, zero_add, div_eq_inv_mul]
  simp_rw [E]
  rw [mean_scale, permutation_path_eq, ← div_eq_inv_mul]
  exact h

end CLRS.SearchTrees.RandomHeight
