import Merge
import Lean.Util.CollectAxioms

/-! Audit all declarations of theorem kind, including generated lemmas.
Reject project axioms and transitive logical dependencies outside Lean's
usual three. A project theorem may still take unproved hypotheses. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for lib in [`Werner,`Dichotomy,`Merge] do
    let mut count := 0
    let mut mods := 0
    for mod in env.header.moduleNames do
      if lib.isPrefixOf mod then mods := mods + 1
    for (name, info) in env.constants do
      if let some idx := env.getModuleIdxFor? name then
        if lib.isPrefixOf (env.header.moduleNames[idx.toNat]!) then
          match info with
          | .thmInfo _ =>
            roots := roots.push name
            count := count + 1
          | .axiomInfo a =>
            unless a.isUnsafe do throwError "Unexpected project axiom {name}"
          | _ => pure ()
    if count < 40 then throwError "Check aggregate imports of {lib}"
    logInfo m!"{lib}  {mods} modules  {count} theorem declarations"
  let check : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, report) := (check.run env).run {}
  for a in report.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "Unexpected transitive axiom {a}"
  logInfo m!"Total {roots.size} including generated lemmas"
  logInfo m!"Transitive axioms {report.axioms}"

open Werner.Merge
#print axioms witness
#print axioms current
#print axioms from_sqrt
#print axioms majority_iff
#print axioms necessary_at_failure
#print axioms through725
#print axioms repeated_iff
#print axioms frozen_bound
#print axioms WernerAudit725.scheduleChecked
#print axioms WernerAudit725.schedule725
#print axioms swap_route
#print axioms Werner.Diagonal.all_powers
#check current
#print LocEqSep8
#print OpenInput
#print Block
#check witness
#check powers_iff
#check necessary_at_failure
#check exact_iff
#check all_of_exact
#check extend_retained
#check repair_joint
#print RayProof
#print Slice
#check through725
#check last_retention
#check Werner.Schedule.feasible_iff
#check interior_separator
#check common_bound
#check frozen_bound
#check diagnostic
#check sqrt_suffices
#check repeated_iff
#check majority_iff
#check majority_rule
#check mixed_effect
#check centered_separator
#check majority_bound
#check from_sqrt
#print Mixed
#print Centered
#print Majority
#print Subexp
#print Repeated
#print Evidence
#print Survival
#print Prefix
#print Frozen
#print SwapCover
#check some_parameter
#check swap_route
#check cutoff_route
#check sparse_route
#check Dichotomy.Game.dichotomy
#check Dichotomy.Game.critical_iff
#check Coupling.target
#check Coupling.with_prefix
#print axioms Coupling.with_prefix

-- Version two. The concrete frame and the one-copy claims.
#print axioms Six.frames_exist
#print axioms Six.frame_sampling
#print axioms Six.words_sampling
#print axioms Six.row_value
#print axioms Six.one_exact
#print axioms Six.one_copy
#print axioms one_verified
#print axioms one_block
#print axioms failure_test
#print axioms current_from_two
#print axioms nine_bases_fail
#print axioms Archive.interval
#check Six.frames_exist
#check Six.frame_sampling
#check Six.row_nonneg
#check Six.row_sum
#check Six.row_value
#check Six.one_exact
#check Six.one_copy
#print Werner.AllMeasurementsLocal
#check one_verified
#check one_majority
#check one_block
#check product_majority_iff
#check failure_test
#print Remaining
#check current_from_two
#check nine_bases_fail
#check Archive.endpoint
#check Archive.interval
#check Archive.candidate_parameters

-- Third checkpoint. Joint POVMs in both laboratories.
#check Lending.phase_loan
#check Lending.moment
#check Lending.reproduce
#check Lending.slice_loan
#check Lending.table_loan
#check Lending.parity_bound
#check Lending.pair_nonneg
#check Lending.common_row
#check Lending.rule
#check Lending.through_five
#check Lending.two_copy
#check Lending.three_copy
#check Lending.four_copy
#check Lending.five_copy
#check Lending.necessary
#check Lending.charging_fails
#check two_verified
#print FromSix
#check from_six_iff
#check current_from_six
#print axioms Lending.phase_loan
#print axioms Lending.moment
#print axioms Lending.parity_bound
#print axioms Lending.common_row
#print axioms Lending.two_copy
#print axioms Lending.three_copy
#print axioms Lending.four_copy
#print axioms Lending.five_copy
#print axioms Lending.charging_fails
#print axioms Lending.necessary
#print axioms two_verified
#print axioms current_from_six

-- Exact tests for the limitations of the new prior.
#check Lending.Probe.measurement
#check Lending.Probe.fixed_iff
#check Lending.Probe.full_formula
#check Lending.Probe.probe_iff
#check Lending.Probe.pair_failure
#print axioms Lending.Probe.measurement
#print axioms Lending.Probe.fixed_iff
#print axioms Lending.Probe.full_formula
#print axioms Lending.Probe.probe_iff
#print axioms Lending.Probe.pair_failure

-- The same three scores with the third outcome retained.
#check Lending.Probe.pooled
#check Lending.Probe.this_test
#print axioms Lending.Probe.pooled
#print axioms Lending.Probe.this_test
