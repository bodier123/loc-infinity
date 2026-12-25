import Werner
import Lean.Util.CollectAxioms

/-!
Check the transitive axiom set for every theorem from a project module.
This is in addition to type checking, and detects accidental proof holes.
The documented analytic inputs are hypotheses of theorems, not axioms.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if (`Werner).isPrefixOf modName then
        match info with
        | .thmInfo _ => roots := roots.push name
        | _ => pure ()
  if roots.size < 40 then throwError "Too few theorem roots. Check the aggregate imports."
  let check : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, report) := (check.run env).run {}
  for a in report.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom: {a}"
  logInfo m!"Checked {roots.size} theorem declarations, including generated lemmas."
  logInfo m!"Transitive axioms: {report.axioms}"

#print axioms Werner.certificate
#print axioms Werner.local_W_of_weighted_pairs
#print axioms Werner.Diagonal.all_powers
#print axioms Werner.Orthogonal.Slice.one_step
#print axioms Werner.adaptive231
#print axioms Werner.fixed_cap_suffices
#print axioms Werner.growing_cap
#print axioms Werner.game_cost
#print axioms Werner.Obstruction.universal_1343
#check Werner.local_W_of_weighted_pairs
#check Werner.adaptive231
#check Werner.Diagonal.all_powers
#check Werner.fixed_cap_suffices

#print axioms Werner.exact_through_231
#print axioms Werner.all_powers_from_fixed_caps
#print axioms Werner.werner_game_cost
#check Werner.AnalyticGoal
#check Werner.exact_through_231
#check Werner.all_powers_from_fixed_caps
#print axioms Werner.Layer.extend
#print axioms Werner.Schedule.feasible_iff
#check Werner.Schedule.feasible_iff
#print axioms Werner.all_powers_from_sparse
#check Werner.all_powers_from_sparse
