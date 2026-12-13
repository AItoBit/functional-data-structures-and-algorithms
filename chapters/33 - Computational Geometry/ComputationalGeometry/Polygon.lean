import ComputationalGeometry.SegmentExercises

namespace CLRS.ComputationalGeometry

variable {K : Type}

def edgeChain (first current : Point K) : List (Point K) → List (Point K × Point K)
  | [] => [(current,first)]
  | a::rest => (current,a)::edgeChain first a rest

def polygonEdges : List (Point K) → List (Point K × Point K)
  | [] => []
  | first::rest => edgeChain first first rest

@[simp] theorem edgeChain_length (first current : Point K) (rest : List (Point K)) :
    (edgeChain first current rest).length = rest.length+1 := by
  induction rest generalizing current with
  | nil => rfl
  | cons a rest ih =>
    simp [edgeChain,ih]

@[simp] theorem polygonEdges_length (vertices : List (Point K)) :
    (polygonEdges vertices).length = vertices.length := by
  cases vertices <;> simp [polygonEdges]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def polygonBoundary (vertices : List (Point K)) (p : Point K) : Prop :=
  ∃ e ∈ polygonEdges vertices, OnSegment e.1 e.2 p

def crossingCount (vertices : List (Point K)) (p : Point K) : ℕ :=
  (polygonEdges vertices).countP fun e => halfOpenCrossing p e.1 e.2

inductive PointLocation where
  | boundary
  | outside
  | inside
  deriving DecidableEq, Repr

/-- Boundary takes priority. The inside classification uses half-open ray parity. -/
def polygonLocation (vertices : List (Point K)) (p : Point K) : PointLocation :=
  if (polygonEdges vertices).any (fun e => decide (orient e.1 e.2 p = 0 ∧ InBox e.1 e.2 p))
  then .boundary
  else if crossingCount vertices p % 2 = 1 then .inside else .outside

theorem polygonLocation_boundary (vertices : List (Point K)) (p : Point K) :
    polygonLocation vertices p = .boundary ↔ polygonBoundary vertices p := by
  have eq : ((polygonEdges vertices).any
    (fun e => decide (orient e.1 e.2 p = 0 ∧ InBox e.1 e.2 p))) = true ↔
      polygonBoundary vertices p := by
    simp [polygonBoundary,List.any_eq_true,onSegment_iff]
  unfold polygonLocation
  split
  · simp [eq.mp (by assumption)]
  · have h : ¬ polygonBoundary vertices p := fun hp => (by assumption : ¬ _ = true) (eq.mpr hp)
    split <;> simp [h]

theorem polygonLocation_parity (vertices : List (Point K)) (p : Point K) :
    polygonLocation vertices p = .inside ↔
      ¬ polygonBoundary vertices p ∧ crossingCount vertices p % 2 = 1 := by
  have eq : ((polygonEdges vertices).any
    (fun e => decide (orient e.1 e.2 p = 0 ∧ InBox e.1 e.2 p))) = true ↔
      polygonBoundary vertices p := by
    simp [polygonBoundary,List.any_eq_true,onSegment_iff]
  unfold polygonLocation
  split
  · simp [eq.mp (by assumption)]
  · have h : ¬ polygonBoundary vertices p := fun hp => (by assumption : ¬ _ = true) (eq.mpr hp)
    split <;> simp_all

theorem crossingCount_hits (vertices : List (Point K)) (p : Point K) :
    crossingCount vertices p = ((polygonEdges vertices).filter
      (fun e => halfOpenCrossing p e.1 e.2)).length := List.countP_eq_length_filter

theorem crossingCount_le (vertices : List (Point K)) (p : Point K) :
    crossingCount vertices p ≤ vertices.length := by
  rw [crossingCount_hits]
  exact (List.length_filter_le _ _).trans (polygonEdges_length vertices).le

def vectorDet (a b : Point K) : K := a.1*b.2-a.2*b.1

def signedDoubleArea (vertices : List (Point K)) : K :=
  ((polygonEdges vertices).map fun e => vectorDet e.1 e.2).sum

def doubledFanArea (pole : Point K) (vertices : List (Point K)) : K :=
  ((polygonEdges vertices).map fun e => orient pole e.1 e.2).sum

theorem orient_as_det_sum (o a b : Point K) :
    orient o a b = vectorDet a b + vectorDet o a - vectorDet o b := by
  unfold orient vectorDet
  ring

private theorem fan_telescopes (pole first current : Point K) (rest : List (Point K)) :
    ((edgeChain first current rest).map fun e => orient pole e.1 e.2).sum =
      ((edgeChain first current rest).map fun e => vectorDet e.1 e.2).sum
        + vectorDet pole current - vectorDet pole first := by
  induction rest generalizing current with
  | nil => simpa [edgeChain] using orient_as_det_sum pole current first
  | cons a rest ih =>
    simp only [edgeChain,List.map_cons,List.sum_cons,ih]
    rw [orient_as_det_sum]
    ring

/-- The shoelace sum is the signed triangle fan sum from an arbitrary pole.
The choice of triangulation pole consequently drops out of the signed sum. -/
theorem shoelace_fan (pole : Point K) (vertices : List (Point K)) :
    doubledFanArea pole vertices = signedDoubleArea vertices := by
  cases vertices with
  | nil => simp [doubledFanArea,signedDoubleArea,polygonEdges]
  | cons first rest =>
    simp [doubledFanArea,signedDoubleArea,polygonEdges,fan_telescopes]

def shoelaceArea (vertices : List (Point K)) : K := |signedDoubleArea vertices| / 2

def pentagram : List (Point ℚ) := [(0,3),(2,-3),(-3,1),(3,1),(-2,-3)]

/-- All five cyclic turns agree, but nonadjacent edges cross. -/
theorem turn_test_counterexample :
    (List.range 5).all (fun i =>
      decide (orient (pentagram[i]!) (pentagram[(i+1)%5]!) (pentagram[(i+2)%5]!) < 0)) = true ∧
    Intersects (pentagram[0]!) (pentagram[1]!) (pentagram[2]!) (pentagram[3]!) := by
  constructor
  · decide +kernel
  · apply (segmentsIntersect_iff _ _ _ _).mp
    decide +kernel

end CLRS.ComputationalGeometry
