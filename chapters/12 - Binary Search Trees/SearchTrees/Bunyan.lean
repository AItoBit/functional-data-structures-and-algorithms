import SearchTrees.CursorCost

namespace CLRS.SearchTrees.Navigation

/-- Off-path nodes to the left of the leaf-to-root path. -/
def leftOf : List (Frame α) → List α
  | [] => []
  | .fromLeft _ _ :: p => leftOf p
  | .fromRight l _ :: p => inorder l ++ leftOf p

/-- Off-path nodes to the right of the leaf-to-root path. -/
def rightOf : List (Frame α) → List α
  | [] => []
  | .fromLeft _ r :: p => inorder r ++ rightOf p
  | .fromRight _ _ :: p => rightOf p

def pathKeys : List (Frame α) → List α
  | [] => []
  | .fromLeft x _ :: p => x :: pathKeys p
  | .fromRight _ x :: p => x :: pathKeys p

def Bunyan [LE α] (x : α) (p : List (Frame α)) : Prop :=
  ∀ a ∈ leftOf p, ∀ b ∈ x :: pathKeys p, ∀ c ∈ rightOf p, a ≤ b ∧ b ≤ c

theorem frame_sizes (t : Tree α) (p : List (Frame α)) :
    size (plug t p) = size t + p.length + (leftOf p).length + (rightOf p).length := by
  induction p generalizing t with
  | nil => simp [plug, leftOf, rightOf]
  | cons f p ih =>
    cases f with
    | fromLeft x r =>
      simp only [plug, ih, leftOf, rightOf, List.length_cons, size,
        List.length_append, size_inorder]
      omega
    | fromRight l x =>
      simp only [plug, ih, leftOf, rightOf, List.length_cons, size,
        List.length_append, size_inorder]
      omega

private theorem sandwich [LinearOrder α] (l mid r : List α)
    (h : (l ++ mid ++ r).Pairwise (· < ·)) (a b c : α)
    (ha : a ∈ l) (hb : b ∈ mid) (hc : c ∈ r) : a ≤ b ∧ b ≤ c := by
  have hh := List.pairwise_append.mp h
  exact ⟨((List.pairwise_append.mp hh.1).2.2 a ha b hb).le,
    (hh.2.2 b (List.mem_append_right _ hb) c hc).le⟩

theorem bunyan_short [LinearOrder α] (x : α) (p : List (Frame α)) (hp : p.length ≤ 2)
    (h : Valid (plug (.node .empty x .empty) p)) : Bunyan x p := by
  unfold Bunyan
  cases p with
  | nil => simp [leftOf]
  | cons y p =>
    cases p with
    | nil => cases y <;> simp [leftOf, rightOf]
    | cons z p =>
      have e : p = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hp
        omega
      subst p
      cases y <;> cases z
      · simp [leftOf]
      · rename_i y r l z
        intro a ha b hb c hc
        have hv : (inorder l ++ [z,x,y] ++ inorder r).Pairwise (· < ·) := by
          simpa [Valid, plug, inorder, List.append_assoc] using h
        refine sandwich _ _ _ hv a b c ?_ ?_ ?_
        · simpa [leftOf] using ha
        · simpa [pathKeys, or_assoc, or_left_comm, or_comm] using hb
        · simpa [rightOf] using hc
      · rename_i l y z r
        intro a ha b hb c hc
        have hv : (inorder l ++ [y,x,z] ++ inorder r).Pairwise (· < ·) := by
          simpa [Valid, plug, inorder, List.append_assoc] using h
        refine sandwich _ _ _ hv a b c ?_ ?_ ?_
        · simpa [leftOf] using ha
        · simpa [pathKeys, or_assoc, or_left_comm, or_comm] using hb
        · simpa [rightOf] using hc
      · simp [rightOf]

/-- Every violating leaf path in a valid tree needs at least six nodes. -/
theorem bunyan_counterexample_minimal [LinearOrder α] (x : α) (p : List (Frame α))
    (h : Valid (plug (.node .empty x .empty) p)) (bad : ¬ Bunyan x p) :
    6 ≤ size (plug (.node .empty x .empty) p) := by
  have hc : 2 < p.length := by
    by_contra! h'
    exact bad (bunyan_short x p h' h)
  have hl : 0 < (leftOf p).length := by
    cases e : leftOf p with
    | nil => exact (bad (by simp [Bunyan, e])).elim
    | cons => simp
  have hr : 0 < (rightOf p).length := by
    cases e : rightOf p with
    | nil => exact (bad (by simp [Bunyan, e])).elim
    | cons => simp
  rw [frame_sizes]
  change 6 ≤ 1 + p.length + (leftOf p).length + (rightOf p).length
  omega

def bunyanParents : List (Frame ℕ) :=
  [.fromRight (.node .empty 13 .empty) 15, .fromLeft 20 (.node .empty 25 .empty),
    .fromRight .empty 10]

theorem bunyan_example :
    Valid (plug (.node .empty 17 .empty) bunyanParents) ∧
    size (plug (.node .empty 17 .empty) bunyanParents) = 6 ∧
    ¬ Bunyan 17 bunyanParents := by
  refine ⟨by unfold Valid; decide, by decide, ?_⟩
  intro h
  have contra := (h 13 (by decide) 10 (by decide) 25 (by decide)).1
  omega

end CLRS.SearchTrees.Navigation
