import Divide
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
    if (`Divide).isPrefixOf mod then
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

open CLRS.Divide
#print axioms Subarray.implementations_agree
#print axioms Subarray.divide_nlogn
#print axioms Strassen.multiply_correct
#print axioms Strassen.pan_times
#print axioms Trees.merge_theta
#print axioms Trees.mixed_upper
#print axioms Master.theorem41
#print axioms Master.caesar_rounded
#print axioms Trees.floor_thirds
#print axioms Master.Rec.small
#print axioms Master.Rec.equal
#print axioms Master.Rec.large
#print axioms Master.regular_gap
#print axioms Exact.masterLogBase
#print axioms Exact.sumRegular_iff
#print axioms Generating.nearest_integer
#print axioms Chips.classify_spec
#print axioms Monge.solve_correct
#print axioms Monge.work_bigO
#print axioms Akra.System.akraBazzi
