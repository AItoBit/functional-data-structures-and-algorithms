import Linear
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
    if (`Linear).isPrefixOf mod then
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

open CLRS.Linear
#print axioms Lower.sorting_lower
#print axioms Lower.leaf_depth
#print axioms Lower.block_lower
#print axioms Lower.randomized_lower
#print axioms Lower.merge_exact_lower
#print axioms Count.filter_sort
#print axioms Count.query_spec
#print axioms Count.binary_loop_spec
#print axioms Count.stable_loop_spec
#print axioms Radix.counted_sorted
#print axioms Radix.counted_stable
#print axioms Radix.cubic_range
#print axioms Radix.chunk_constant_factor
#print axioms Radix.Strings.sort_spec
#print axioms Bucket.expected_budget
#print axioms Bucket.expected_disk
#print axioms Bucket.expected_cdf
#print axioms Jugs.quick_correct
#print axioms Jugs.expected_exact
#print axioms Jugs.matching_lower
#print axioms Average.average_iff
#print axioms Average.scatter_correct
#print axioms Average.finish_correct
#print axioms Average.ksort_lower
#print axioms Column.zero_one
#print axioms Column.columnsort_spec
#print axioms Column.selection_sorted
#print axioms Column.first_wrong
#print axioms Column.strided_eq_pack_sort_unpack
#print axioms Average.lane_sort_comparisons
#print axioms Average.scatterArray_eq
#print axioms Lower.merge_count
#print axioms Count.cycle_sort_spec
#print axioms Count.forward_reverses
#print axioms Bucket.sortArray_eq
#print axioms Bucket.exercise843
#print axioms Radix.Cards.exact_worst_schedule
#print axioms Column.example_steps6to8
#print axioms Count.forward_positions_correct
#print axioms Count.cycle_work
#print axioms Bucket.cdf_time
#print axioms Bucket.disk_time
#print axioms Lower.merge_defect_small
