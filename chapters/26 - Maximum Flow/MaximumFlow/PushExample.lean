import MaximumFlow.PushWork
import MaximumFlow.RelabelScan

namespace CLRS.MaximumFlow.Push.Example

/-- CLRS Figure 26.1, with source 0, sink 5 and internal vertices 1–4. -/
def luckyPuck (u v : Fin 6) : ℤ :=
  match u.val,v.val with
  | 0,1 => 16
  | 0,2 => 13
  | 1,3 => 12
  | 2,1 => 4
  | 2,4 => 14
  | 3,2 => 9
  | 3,5 => 20
  | 4,3 => 7
  | 4,5 => 4
  | _,_ => 0

def outValue (x : State 6) : ℤ := -excess x.flow 0

theorem luckyPush_fuel :
    (generic luckyPuck 0 5 1000).map outValue = some 23 := by
  decide +kernel

theorem luckyFront :
    (relabelToFrontScan luckyPuck 0 5 1000 1000).map outValue = some 23 := by
  decide +kernel

end CLRS.MaximumFlow.Push.Example
