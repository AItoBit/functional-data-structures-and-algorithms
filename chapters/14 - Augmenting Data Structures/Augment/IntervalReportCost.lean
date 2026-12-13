import Augment.IntervalUpdates
import Mathlib.Tactic.Ring

namespace CLRS.Augment.Interval

/-- Count a cache probe at each nonempty subtree reached by enumeration,
including roots rejected by the maximum test. -/
def reportProbes [LinearOrder α] (mode : Mode) (q : Entry α) : Tree α → Nat
  | .nil => 0
  | .branch l x m r =>
    if ¬ Reaches mode q.low m then 1
    else if Reaches mode x.low q.high then reportProbes mode q l + reportProbes mode q r + 1
    else reportProbes mode q l + 1

theorem reportProbes_cost [LinearOrder α] (mode : Mode) (q : Entry α)
    (t : Tree α) (out : List (Entry α)) :
    reportProbes mode q t ≤ size t ∧
      reportProbes mode q t ≤ 2 * (reportInto mode q t out).2 + 1 := by
  induction t generalizing out with
  | nil => simp [reportProbes,reportInto,size]
  | branch l x m r il ir =>
    rw [reportProbes,reportInto]
    simp only [size]
    split <;> rename_i h
    · simp [h]
    · split <;> rename_i e
      · have hl := il (visit mode q x ++ (reportInto mode q r out).1)
        have hr := ir out
        omega
      · have hl := il out
        omega

def cachedReportProbes [LinearOrder α] (mode : Mode) (q : Entry α) : Cached α → Nat
  | .empty => 0
  | .node _ l x r m =>
    if ¬ Reaches mode q.low (m.getD (entry x).high) then 1
    else if Reaches mode (entry x).low q.high then
      cachedReportProbes mode q l + cachedReportProbes mode q r + 1
    else cachedReportProbes mode q l + 1

theorem cachedReportProbes_view [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α) :
    cachedReportProbes mode q t = reportProbes mode q (view t) := by
  induction t with
  | empty => rfl
  | node c l x r m il ir => simp [cachedReportProbes,view,reportProbes,il,ir]

/-- Every probe contributes bounded local work; the continuation emits one
output cell per reported entry. This bound includes failed cache tests. -/
theorem cached_report_probes_bound [LinearOrder α] (mode : Mode) (q : Entry α) (t : Cached α)
    (h : Invariant t) :
    let n := CLRS.RedBlack.size (CLRS.Augment.forget t)
    let k := (cachedReport mode q t).1.length
    cachedReportProbes mode q t ≤ min n (4 * ((k + 1) * Nat.log 2 (n+1)) + 1) := by
  have P := reportProbes_cost mode q (view t) []
  rw [← cachedReportProbes_view,size_view,← cachedReportInto_view] at P
  have V := (cachedReport_spec mode q h.1 h.2).2.2
  simp only
  apply le_min P.1
  change cachedReportProbes mode q t ≤
    4 * (((cachedReport mode q t).1.length + 1) *
      Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t)+1)) + 1
  calc
    _ ≤ 2 * (cachedReport mode q t).2 + 1 := P.2
    _ ≤ 2 * (((cachedReport mode q t).1.length+1) *
        (2 * Nat.log 2 (CLRS.RedBlack.size (CLRS.Augment.forget t)+1))) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 V) 1
    _ = _ := by ring

end CLRS.Augment.Interval
