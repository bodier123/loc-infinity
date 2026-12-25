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

#print axioms Werner.Swap.page_five
#print axioms Werner.Swap.Stage.exit_bound
#print axioms Werner.Swap.Run.survival
#print axioms Werner.Swap.price
#print axioms Werner.Swap.uniform_game
#print axioms Werner.Swap.approximate_game
#print axioms Werner.Swap.positive_parameter
#print axioms Werner.Swap.parity_impossible
#check Werner.Swap.price
#check Werner.Swap.uniform_game
#check Werner.Swap.approximate_game
#print Werner.Swap.Trials
#print Werner.Swap.Run
#print Werner.Swap.Stage

#print axioms Werner.Swap.parameter_from_approximation
#print Werner.Swap.ApproxGame
#print Werner.Swap.ApproxSequence
#check Werner.Swap.parameter_lower
#check Werner.Swap.parameter_from_approximation
#print axioms Werner.Swap.hoeffding_unit
#print axioms Werner.Swap.tail_of_steps
#check Werner.Swap.hoeffding_unit
#check Werner.Swap.tail_of_steps
#print axioms Werner.Swap.discarded
#print axioms Werner.Swap.retained
#print axioms Werner.Swap.tail_needed
#print axioms Werner.Swap.parameter_from_cutoff
#check Werner.Swap.tail_needed
#check Werner.Swap.parameter_from_cutoff
