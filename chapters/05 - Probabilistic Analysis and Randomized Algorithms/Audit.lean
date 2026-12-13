import Prob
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
    if (`Prob).isPrefixOf mod then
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

open CLRS.Prob
#print axioms Hiring.preference_order
#print axioms Bits.random_law
#print axioms Bits.bit_theta
#print axioms Biased.unbiased_spec
#print axioms Indicators.lemma51
#print axioms Indicators.inversions
#print axioms Hiring.lemma52
#print axioms Hiring.lemma53
#print axioms Hiring.probability_two
#print axioms Shuffle.randomHire_cost
#print axioms Shuffle.cubic_uniform
#print axioms Shuffle.duplicate_uniform
#print axioms Shuffle.invariant
#print axioms Shuffle.fisher_uniform
#print axioms Comparison.sorting_lower
#print axioms Occupancy.priorities
#print axioms Sample.uniform
#print axioms Birthday.earth
#print axioms Birthday.triple_threshold
#print axioms Birthday.expectation_theta
#print axioms Birthday.collision_contrast
#print axioms Occupancy.empty_and_singleton
#print axioms Bins.collector
#print axioms Streak.expected_theta
#print axioms Streak.exercise_547
#print axioms Streak.two_counterexample
#print axioms Online.shuffled_success
#print axioms Online.exact_probability
#print axioms Online.strategy_guarantee
#print axioms Counter.variance_100
#print axioms Counter.unbiased_iff
#print axioms Search.randomSearch_correct
#print axioms Search.search_series
#print axioms Search.ordered_worst
#print axioms Search.shuffleScan_average
#print axioms Search.choose_scan
