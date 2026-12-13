import Quick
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
    if (`Quick).isPrefixOf mod then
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

open CLRS.Quick
#print axioms Core.partition_spec
#print axioms Core.quick_correct
#print axioms Core.meanActual_uncut
#print axioms Core.worst_comparisons
#print axioms Rates.best_run
#print axioms Rates.even_theta
#print axioms Rates.good_probability_error
#print axioms Expect.trace_mean
#print axioms Expect.cost_theta
#print axioms Expect.freshMean_eq
#print axioms Hybrid.run_spec
#print axioms Hybrid.actual_budget
#print axioms Median.exact_formula
#print axioms Median.median_gain
#print axioms Median.good_gain
#print axioms Median.median_sort_lower
#print axioms Hoare.sort_spec
#print axioms Equal.expected_log_bound
#print axioms Core.random_equal_cost
#print axioms Rates.random_order_balance
#print axioms Rates.deterministic_balance
#print axioms Expect.linear_toll_theta
#print axioms Hoare.worked_example
#print axioms Stack.smallerBy_depth
#print axioms Stack.smaller_cost_eq
#print axioms Fuzzy.correct
#print axioms Fuzzy.expected_common
#print axioms Fuzzy.expected_sharp_bound
#print axioms Hoare.partition_safe
