import Heap
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean`. Traverse dependencies of every
logical declaration in the chapter modules, including private helpers.
Code generator artifacts are excluded from the roots. All dependencies
of each logical declaration are traversed without filtering. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Heap).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe then
          names := names.push info.name
      modules := modules + 1
  if names.isEmpty then
    throwError "No chapter declarations found"
  let (_, report) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in report.axioms do
    unless allowed.contains dep do
      throwError "Unexpected dependency {dep}"
  logInfo m!"Checked {modules} chapter modules. Foundations used {report.axioms}"

open CLRS.Heap
#print axioms Geometry.height_range
#print axioms Geometry.any_leaf_can_be_minimum
#print axioms Geometry.height_count
#print axioms Geometry.threshold_exists
#print axioms Build.heapify_correct
#print axioms Build.worst_case
#print axioms Build.build_linear
#print axioms Sort.heapsort_correct
#print axioms Sort.best_case_distinct
#print axioms Sort.distinct_time
#print axioms Sort.worst_case_witness
#print axioms Merge.run_correct
#print axioms Sort.increasing_case
#print axioms Sort.decreasing_case
#print axioms Sort.Comparison.sorting_lower
#print axioms Queue.insert_correct
#print axioms Queue.extract_correct
#print axioms Queue.delete_correct
#print axioms Dary.buildBy_theta
#print axioms Dary.extract_spec
#print axioms Tableau.sort_square
#print axioms Tableau.membership
#print axioms Build.local_heapify
#print axioms Build.child_size
#print axioms Build.subtree_card
#print axioms Tableau.recurrence
#print axioms Merge.runCost_bound
