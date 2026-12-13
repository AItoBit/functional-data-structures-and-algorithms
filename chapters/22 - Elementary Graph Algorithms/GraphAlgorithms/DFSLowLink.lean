import GraphAlgorithms.DFSTimes

namespace CLRS.GraphAlgorithms.DFS

abbrev Edge (α : Type) := α × α

structure LowResult (α : Type) where
  low : ℕ
  lows : List (α × ℕ)
  articulation : List α
  bridges : List (Edge α)
  pending : List (Edge α)
  blocks : List (List (Edge α))
  deriving Repr

structure ChildResult (α : Type) where
  low : ℕ
  separatingChild : Bool
  lows : List (α × ℕ)
  articulation : List α
  bridges : List (Edge α)
  pending : List (Edge α)
  blocks : List (List (Edge α))
  deriving Repr

def dt [DecidableEq α] (s : State α) (u : α) : ℕ := (s.discover u).getD 0

def backNeighbors [DecidableEq α] (adj : α → List α) (s : State α)
    (u : α) (parent : Option α) : List α :=
  (adj u).filter fun v => decide (some v ≠ parent ∧ dt s v < dt s u)

/-- A fold over candidates computes the smallest discovery time that
can be reached by one back edge after descending in the subtree. -/
def lowAt [DecidableEq α] (adj : α → List α) (s : State α) (u : α) (parent : Option α) : ℕ :=
  (backNeighbors adj s u parent).foldl (fun low v => min low (dt s v)) (dt s u)

mutual
  def lowTree [DecidableEq α] (adj : α → List α) (s : State α) (parent : Option α) :
      Tree α → LowResult α
    | .node u ts =>
      let backs := backNeighbors adj s u parent
      let bound := backs.foldl (fun m v => min m (dt s v)) (dt s u)
      let child := lowChildren adj s u ts
      let isCut := if parent.isSome then child.separatingChild else decide (2 ≤ ts.length)
      let art := if isCut then u :: child.articulation else child.articulation
      let val := min bound child.low
      ⟨val,(u,val)::child.lows,art,child.bridges,
        backs.map (u,·) ++ child.pending,child.blocks⟩
  termination_by t => sizeOf t
  decreasing_by simp_wf

  def lowChildren [DecidableEq α] (adj : α → List α) (s : State α) (u : α) :
      Forest α → ChildResult α
    | [] => ⟨dt s u,false,[],[],[],[],[]⟩
    | .node v cs :: ts =>
      let first := lowTree adj s (some u) (.node v cs)
      let tail := lowChildren adj s u ts
      let i := dt s u
      let separated := i ≤ first.low
      let link := (u,v)
      let bridge := if i < first.low then [link] else []
      let group := link :: first.pending
      ⟨min first.low tail.low,decide separated || tail.separatingChild,
        first.lows ++ tail.lows, first.articulation ++ tail.articulation,
        bridge ++ first.bridges ++ tail.bridges,
        (if separated then [] else group) ++ tail.pending,
        first.blocks ++ (if separated then [group] else []) ++ tail.blocks⟩
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf; omega)
end

def analyze (adj : Fin n → List (Fin n)) (order : List (Fin n)) : List (LowResult (Fin n)) :=
  let fs := forest adj order
  let s : State (Fin n) := ⟨events none fs⟩
  fs.map (lowTree adj s none)

/-- Local arithmetic used to prove the articulation/bridge thresholds,
including equality (back edge rejoins the parent) and strict inequality
(back edge rejoins a proper ancestor). -/
theorem fold_min_lt (key : α → ℕ) (xs : List α) (i cutoff : ℕ) :
    xs.foldl (fun m v => min m (key v)) i < cutoff ↔ i < cutoff ∨ ∃ v ∈ xs, key v < cutoff := by
  induction xs generalizing i with
  | nil => simp
  | cons v xs ih =>
    simp only [List.foldl_cons,ih,min_lt_iff,List.mem_cons]
    constructor
    · rintro ((hi | hv) | ⟨j,hj,h⟩)
      · exact .inl hi
      · exact .inr ⟨v,.inl rfl,hv⟩
      · exact .inr ⟨j,.inr hj,h⟩
    · rintro (hi | ⟨j,hj,h⟩)
      · exact .inl (.inl hi)
      · rcases hj with rfl | hj
        · exact .inl (.inr h)
        · exact .inr ⟨j,hj,h⟩

theorem fold_min_le (key : α → ℕ) (xs : List α) (i cutoff : ℕ) :
    xs.foldl (fun m v => min m (key v)) i ≤ cutoff ↔ i ≤ cutoff ∨ ∃ v ∈ xs, key v ≤ cutoff := by
  simpa only [Nat.lt_succ_iff] using fold_min_lt key xs i (cutoff+1)

mutual
  def lowSources [DecidableEq α] (adj : α → List α) (s : State α) (parent : Option α) :
      Tree α → List α
    | .node u ts => u :: (backNeighbors adj s u parent ++ childSources adj s u ts)
  termination_by t => sizeOf t
  decreasing_by simp_wf

  def childSources [DecidableEq α] (adj : α → List α) (s : State α) (u : α) :
      Forest α → List α
    | [] => []
    | t :: ts => lowSources adj s (some u) t ++ childSources adj s u ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf; omega)
end

mutual
  theorem lowTree_lt [DecidableEq α] (adj : α → List α) (s : State α)
      (parent : Option α) (t : Tree α) (k : ℕ) :
      (lowTree adj s parent t).low < k ↔ ∃ v ∈ lowSources adj s parent t, dt s v < k := by
    cases ht : t with
    | node u ts =>
      rw [lowTree.eq_def,lowSources.eq_def]
      simp only [min_lt_iff, fold_min_lt,lowChildren_lt adj s u ts k,List.mem_cons,List.mem_append]
      constructor
      · rintro ((hh | ⟨v,hv,hk⟩) | (hh | ⟨v,hv,hk⟩))
        · exact ⟨u,.inl rfl,hh⟩
        · exact ⟨v,.inr (.inl hv),hk⟩
        · exact ⟨u,.inl rfl,hh⟩
        · exact ⟨v,.inr (.inr hv),hk⟩
      · rintro ⟨v,(rfl | hv | hv),hk⟩
        · exact .inl (.inl hk)
        · exact .inl (.inr ⟨v,hv,hk⟩)
        · exact .inr (.inr ⟨v,hv,hk⟩)
  termination_by sizeOf t
  decreasing_by simp_all

  theorem lowChildren_lt [DecidableEq α] (adj : α → List α) (s : State α)
      (u : α) (ts : Forest α) (k : ℕ) :
      (lowChildren adj s u ts).low < k ↔ dt s u < k ∨ ∃ v ∈ childSources adj s u ts, dt s v < k := by
    cases ht : ts with
    | nil => simp [lowChildren.eq_def,childSources.eq_def]
    | cons t ts =>
      cases t with
      | node v cs =>
        rw [lowChildren.eq_def,childSources.eq_def]
        simp only [min_lt_iff,lowTree_lt adj s (some u) (.node v cs) k,lowChildren_lt adj s u ts k,List.mem_append]
        constructor
        · rintro (⟨w,hw,hk⟩ | (hu | ⟨w,hw,hk⟩))
          · exact .inr ⟨w,.inl hw,hk⟩
          · exact .inl hu
          · exact .inr ⟨w,.inr hw,hk⟩
        · rintro (hu | ⟨w,(hw | hw),hk⟩)
          · exact .inr (.inl hu)
          · exact .inl ⟨w,hw,hk⟩
          · exact .inr (.inr ⟨w,hw,hk⟩)
  termination_by sizeOf ts
  decreasing_by all_goals (simp_all; omega)
end

theorem lowTree_le [DecidableEq α] (adj : α → List α) (s : State α)
    (parent : Option α) (t : Tree α) (k : ℕ) :
    (lowTree adj s parent t).low ≤ k ↔ ∃ v ∈ lowSources adj s parent t, dt s v ≤ k := by
  simpa only [Nat.lt_succ_iff] using lowTree_lt adj s parent t (k+1)

end CLRS.GraphAlgorithms.DFS
