import FibHeap.Prune

namespace CLRS.FibHeap.Prune

mutual
  def nodeIds : Tree α → List ℕ
    | .node i _ _ cs => i :: forestIds cs
  termination_by p => sizeOf p
  decreasing_by simp_wf

  def forestIds : List (Tree α) → List ℕ
    | [] => []
    | c::cs => nodeIds c ++ forestIds cs
  termination_by cs => sizeOf cs
  decreasing_by all_goals simp_wf; omega
end

mutual
  def leafIds : Tree α → List ℕ
    | .node i _ _ [] => [i]
    | .node _ _ _ (c::cs) => leafIds c ++ forestLeaves cs
  termination_by p => sizeOf p
  decreasing_by all_goals simp_wf; omega

  def forestLeaves : List (Tree α) → List ℕ
    | [] => []
    | c::cs => leafIds c ++ forestLeaves cs
  termination_by cs => sizeOf cs
  decreasing_by all_goals simp_wf; omega
end

mutual
  theorem leafIds_sublist (p : Tree α) : (leafIds p).Sublist (nodeIds p) := by
    cases p with
    | node i k m cs =>
      cases cs with
      | nil => simp [leafIds,nodeIds,forestIds]
      | cons c cs =>
        simp only [leafIds,nodeIds,forestIds]
        exact ((leafIds_sublist c).append (forestLeaves_sublist cs)).cons i
  termination_by sizeOf p
  decreasing_by all_goals simp_wf; omega

  theorem forestLeaves_sublist (cs : List (Tree α)) :
      (forestLeaves cs).Sublist (forestIds cs) := by
    cases cs with
    | nil => simp [forestLeaves,forestIds]
    | cons c cs =>
      rw [forestLeaves,forestIds]
      exact (leafIds_sublist c).append (forestLeaves_sublist cs)
  termination_by sizeOf cs
  decreasing_by all_goals simp_wf; omega
end

theorem leafIds_nonempty (p : Tree α) : ∃ i, i ∈ leafIds p := by
  cases p with
  | node i k m cs =>
    cases cs with
    | nil => exact ⟨i,by simp [leafIds]⟩
    | cons c cs =>
      obtain ⟨j,h⟩ := leafIds_nonempty c
      exact ⟨j,by simp [leafIds,h]⟩
termination_by sizeOf p
decreasing_by simp_wf; omega

/-- Looking only at the first two handles suffices. If the stored minimum
is a leaf and no other leaves are indexed, it is the only node. -/
def chooseLeaf (minId : ℕ) : List ℕ → Option ℕ
  | [] => none
  | [i] => some i
  | i::j::_ => some (if i = minId then j else i)

theorem chooseLeaf_valid (minId : ℕ) (ids : List ℕ) (ne : ids ≠ []) (nd : ids.Nodup) :
    ∃ i, chooseLeaf minId ids = some i ∧ i ∈ ids ∧
      ((∃ j ∈ ids, j ≠ minId) → i ≠ minId) := by
  cases ids with
  | nil => contradiction
  | cons i ids =>
    cases ids with
    | nil => exact ⟨i,rfl,by simp,by simp⟩
    | cons j rest =>
      by_cases eq : i = minId
      · exact ⟨j,by simp [chooseLeaf,eq],by simp,fun _ e =>
          (List.nodup_cons.mp nd).1 (by simp [eq,e])⟩
      · exact ⟨i,by simp [chooseLeaf,eq],by simp,fun _ => eq⟩

theorem eligible_leaf (p : Tree α) (rest : List (Tree α))
    (distinct : (forestIds (p::rest)).Nodup)
    (many : 1 < (forestIds (p::rest)).length) :
    ∃ i ∈ forestLeaves (p::rest), i ≠ p.id := by
  cases rest with
  | nil =>
    cases p with
    | node i k m cs =>
      cases cs with
      | nil => simp [nodeIds,forestIds] at many
      | cons c cs =>
        obtain ⟨j,h⟩ := leafIds_nonempty c
        refine ⟨j,by simp [forestLeaves,leafIds,h],?_⟩
        have hn : i ∉ nodeIds c ++ forestIds cs :=
          (List.nodup_cons.mp (by simpa [nodeIds,forestIds] using distinct :
            (i :: (nodeIds c ++ forestIds cs)).Nodup)).1
        intro eq
        change j = i at eq
        subst j
        exact hn (List.mem_append.mpr (.inl ((leafIds_sublist c).subset h)))
  | cons q qs =>
    obtain ⟨j,h⟩ := leafIds_nonempty q
    refine ⟨j,by simp [forestLeaves,h],?_⟩
    cases p with
    | node i k m cs =>
      have hn : i ∉ forestIds cs ++ (nodeIds q ++ forestIds qs) := by
        exact (List.nodup_cons.mp (by simpa [forestIds,nodeIds] using distinct :
          (i :: (forestIds cs ++ (nodeIds q ++ forestIds qs))).Nodup)).1
      intro eq
      change j = i at eq
      subst j
      exact hn (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
        ((leafIds_sublist q).subset h)))))

theorem chooseLeaf_preserves_min (p : Tree α) (rest : List (Tree α))
    (distinct : (forestIds (p::rest)).Nodup)
    (many : 1 < (forestIds (p::rest)).length) :
    ∃ i, chooseLeaf p.id (forestLeaves (p::rest)) = some i ∧
      i ∈ forestLeaves (p::rest) ∧ i ≠ p.id := by
  have candidate := eligible_leaf p rest distinct many
  have ne : forestLeaves (p::rest) ≠ [] := by
    obtain ⟨j,mem,_⟩ := candidate
    intro e
    simp [e] at mem
  obtain ⟨i,choice,mem,h⟩ := chooseLeaf_valid p.id _ ne
    ((forestLeaves_sublist (p::rest)).nodup distinct)
  exact ⟨i,choice,mem,h candidate⟩

end CLRS.FibHeap.Prune
