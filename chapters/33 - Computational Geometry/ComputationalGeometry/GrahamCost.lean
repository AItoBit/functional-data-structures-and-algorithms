import ComputationalGeometry.GrahamPrepare

namespace CLRS.ComputationalGeometry.Graham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exactly the orientation checks in a single stack push. -/
def pushChecks (c : Point K) : List (Point K) → ℕ
  | b::a::rest => if 0 < orient a b c then 1 else pushChecks c (a::rest)+1
  | _ => 0

def scanChecks (stack : List (Point K)) : List (Point K) → ℕ
  | [] => 0
  | c::rays => pushChecks c stack + scanChecks (push c stack) rays

theorem pushChecks_le (c : Point K) (stack : List (Point K)) :
    pushChecks c stack ≤ popCount c stack+1 := by
  induction stack with
  | nil => simp [pushChecks,popCount]
  | cons b tail ih =>
    cases tail with
    | nil => simp [pushChecks,popCount]
    | cons a rest =>
      rw [pushChecks,popCount]
      split
      · simp
      · omega

theorem scanChecks_le (stack rays : List (Point K)) :
    scanChecks stack rays ≤ scanPopCount stack rays + rays.length := by
  induction rays generalizing stack with
  | nil => simp [scanChecks,scanPopCount]
  | cons c rest ih =>
    rw [scanChecks,scanPopCount,List.length_cons]
    have h := ih (push c stack)
    have h' := pushChecks_le c stack
    omega

theorem scan_linear_checks (rays : List (Point K)) :
    scanChecks [] rays ≤ 2*rays.length := by
  have count := scan_pop_count [] rays
  have checks := scanChecks_le [] rays
  simp only [List.length_nil,zero_add] at count
  omega

theorem scanFrom_subset (stack rays : List (Point K)) :
    ∀ x ∈ scanFrom stack rays, x ∈ stack ∨ x ∈ rays := by
  induction rays generalizing stack with
  | nil => simp [scanFrom]
  | cons c rays ih =>
    intro x h
    change x ∈ scanFrom (push c stack) rays at h
    rcases ih (push c stack) x h with h | h
    · rcases List.mem_cons.mp (push_subset c stack x h) with e | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl e))
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem scanFrom_rayStack (p : Point K) (stack rays : List (Point K)) (order : RayStack p stack)
    (raysOrder : rays.Pairwise (fun a b => 0 < orient p a b))
    (after : ∀ c ∈ rays, After p c stack) :
    RayStack p (scanFrom stack rays) := by
  induction rays generalizing stack with
  | nil => exact order
  | cons c rest ih =>
    have new := push_rayStack p c stack order (after c (by simp))
    have later (x : Point K) (hx : x ∈ rest) : After p x (push c stack) := by
      intro a ha
      rcases List.mem_cons.mp (push_subset c stack a ha) with rfl | ha
      · exact (List.pairwise_cons.mp raysOrder).1 x hx
      · exact after x (List.mem_cons_of_mem _ hx) a ha
    exact ih _ new (List.pairwise_cons.mp raysOrder).2 later

theorem prepare_subset {p x : Point K} {l : List (Point K)} (h : x ∈ prepare p l) :
    x ∈ l ∧ x ≠ p := by
  unfold prepare at h
  have e := trim_subset _ _ _ h
  have e' := (sortBy_perm _ _).mem_iff.mp e
  have f := List.mem_filter.mp e'
  exact ⟨f.1,of_decide_eq_true f.2⟩

theorem run_subset (points : List (Point K)) : ∀ x ∈ run points, x ∈ points := by
  intro x hx
  have h := sortBy_perm bottomKey points
  unfold run at hx
  split at hx
  · simp at hx
  · rename_i p rest eq
    rw [eq] at h
    apply h.mem_iff.mp
    rcases List.mem_cons.mp hx with e | hx
    · exact List.mem_cons.mpr (Or.inl e)
    · have h := scanFrom_subset [] (prepare p rest) x (List.mem_reverse.mp hx)
      have := (prepare_subset (h.resolve_left (by simp))).1
      exact List.mem_cons_of_mem _ this

theorem run_shape (points : List (Point K)) :
    (run points).Nodup ∧ ∃ q : List (Point K),
      LeftTurns q ∧ (run points).length ≤ q.length+1 := by
  have sorted := sortBy_sorted bottomKey points
  unfold run
  split
  · exact ⟨by simp,[],trivial,by simp⟩
  · rename_i p rest eq
    rw [eq] at sorted
    let rays := prepare p rest
    let q := scanFrom [] rays
    have order := (prepare_correct p rest (List.pairwise_cons.mp sorted).1).1
    have qOrder := scanFrom_rayStack p [] rays (by simp [RayStack]) order (by simp [After])
    have qnd : q.Nodup := qOrder.imp (fun h eq => by rw [eq,orient_self_end] at h; exact lt_irrefl _ h)
    have pivot : p ∉ q := by
      intro hm
      have inside := (scanFrom_subset [] rays p hm).resolve_left (by simp)
      exact (prepare_subset inside).2 rfl
    refine ⟨?_,q,scan_turns [] rays trivial,?_⟩
    · exact List.nodup_cons.mpr ⟨by simpa using pivot, by simpa only [List.nodup_reverse] using qnd⟩
    · simp [scanSorted,q,rays]

end CLRS.ComputationalGeometry.Graham
