import ComputationalGeometry
open CLRS.ComputationalGeometry
open CLRS.ComputationalGeometry.Closest

/-- info: some 0 -/
#guard_msgs in
#eval (runFast ([(0, 0), (0, 3), (0, 1), (0, 1), (0, 6), (0, 2)] : List (Point ℚ))).map
  (fun p => distanceSq p.1 p.2)

/-- info: some 2 -/
#guard_msgs in
#eval (runFast ([(2, 2), (0, 0), (5, 6), (1, 1), (10, 10), (2, 4)] : List (Point ℚ))).map
  (fun p => distanceSq p.1 p.2)

/-- info: true -/
#guard_msgs in
#eval segmentsIntersect ((0,0) : Point ℚ) (2,2) (0,2) (2,0)

/-- info: 4 -/
#guard_msgs in
#eval (Graham.run ([(0,0),(2,0),(2,2),(0,2),(1,1)] : List (Point ℚ))).length
