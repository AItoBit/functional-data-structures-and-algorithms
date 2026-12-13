import ComputationalGeometry.GrahamTurns

namespace CLRS.ComputationalGeometry.Graham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A new point may be inserted after discarding all nonvertices from the
previous input. This is the correctness step for an online hull algorithm. -/
def insert (v : Point K) (previous : List (Point K)) : List (Point K) :=
  run (previous++[v])

theorem insert_hull (points : List (Point K)) (v : Point K) :
    hull (insert v (run points)) = hull (points++[v]) := by
  unfold insert
  rw [run_hull]
  exact hull_append_congr (run_hull points)

/-- The lists of extreme points are also equal up to permutation. -/
theorem insert_vertices (points : List (Point K)) (v q : Point K) :
    q ∈ insert v (run points) ↔ q ∈ run (points++[v]) := by
  unfold insert
  rw [run_vertices,run_vertices]
  have h := insert_hull points v
  unfold insert at h
  rw [run_hull] at h
  rw [h]

def online (input : List (Point K)) : List (Point K) :=
  input.foldl (fun past v => insert v past) []

theorem online_hull (input : List (Point K)) : hull (online input) = hull input := by
  have inv (past input : List (Point K)) :
      hull (input.foldl (fun h v => insert v h) past) = hull (past++input) := by
    induction input generalizing past with
    | nil => simp
    | cons v t ih =>
      change hull (t.foldl (fun h v => insert v h) (insert v past)) = _
      rw [ih]
      exact (hull_append_congr (run_hull (past++[v]))).trans (by simp [List.append_assoc])
  exact (inv [] input).trans (by simp)

end CLRS.ComputationalGeometry.Graham
