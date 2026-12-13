import ComputationalGeometry.GrahamJarvis
import Mathlib.Algebra.Order.Ring.Rat

namespace CLRS.ComputationalGeometry

private def outline : List (Point ℚ) := [(1,1),(2,2),(0,0),(2,0),(0,2),(1,0),(0,0)]

/-- info: [(0, 0), (2, 0), (2, 2), (0, 2)] -/
#guard_msgs in
#eval Graham.run outline

/-- info: [(0, 0), (2, 0), (2, 2), (0, 2)] -/
#guard_msgs in
#eval Jarvis.run outline

/-- info: (6, 28) -/
#guard_msgs in
#eval Jarvis.operationLedger outline

/-- info: [(0, 0), (3, 0)] -/
#guard_msgs in
#eval Graham.run (K:=ℚ) [(3,0),(0,0),(2,0),(1,0)]

/-- info: [(0, 0), (3, 0)] -/
#guard_msgs in
#eval Jarvis.run (K:=ℚ) [(3,0),(0,0),(2,0),(1,0)]

end CLRS.ComputationalGeometry
