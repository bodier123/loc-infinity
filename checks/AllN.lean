module

import Goal
import Solution
meta import Merge.AllN.Test
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! `make alln` runs regressions. `make alln CERT=My.proof GATE=w` also
requires a closed theorem in Goal or Solution to meet the requested target. -/

open Filter Werner Werner.Merge Werner.AllN

-- The inverse example really is safe at every positive length.
example : Certified inverse := inverse_certified
example : ¬ Scaling inverse := inverse_rejected
example (n : ℕ) (hn : n ≤ 119) : Safe n 1 := safe_one.mpr (Pairs.through_119 hn)

-- Pure scalar tests. Nothing here presumes a model for these curves.
example : BeatsInverse (fun n => 1 / Real.sqrt n) ∧
    limsup (fun n : ℕ => 1 / Real.sqrt n) atTop = 0 := by
  have h : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨h.congr' ?_, (tendsto_const_nhds.div_atTop h).limsup_eq⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity),Real.mul_self_sqrt (by positivity)]

-- Unbounded on even lengths and zero on odd lengths.
example : let s := fun n : ℕ => if n % 2 = 0 then (1:ℝ) else 0
    UnboundedTotal s ∧ ¬ BeatsInverse s := by
  intro s
  constructor
  · intro C
    obtain ⟨m,hm⟩ := exists_nat_gt C
    refine ⟨2*m+2,by omega,?_⟩
    rw [show s (2*m+2) = 1 by unfold s; rw [if_pos (by omega)],mul_one]
    exact hm.le.trans (Nat.cast_le.mpr (by omega))
  · intro h
    obtain ⟨m,hm⟩ := beats_iff.mp h 1
    have bad := hm (2*m+1) (by omega)
    rw [show s (2*m+1) = 0 by unfold s; rw [if_neg (by omega)],mul_zero] at bad
    exact zero_lt_one.not_ge bad

-- The boundary can be reached from below, without any finite term equal to one.
example (h : Certified (fun n => 1 - 1 / (n : ℝ))) : localPowers wernerState := by
  have conv : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (nhds (1-0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  exact FixedW.localPowers ⟨h, by rw [conv.limsup_eq,sub_zero]⟩

open Lean Elab Command

-- Read a declaration by name. No user input is executed as Lean syntax.
-- Existential certificates must quantify the schedule itself, not an
-- assumption about the schedule or a conditional proof.
private meta def classify (env : Environment) (ty : Expr) : Option Gate := Id.run do
  let eq := Kernel.isDefEqGuarded env {}
  if eq ty (mkApp (mkConst ``Not) (mkConst ``LocEqSep)) then return some Gate.any
  if eq ty (mkApp (mkConst ``Not) (mkConst ``LocEqSep8)) then return some Gate.n12
  if eq ty (mkApp (mkConst ``localPowers) (mkConst ``wernerState)) then return some Gate.w
  -- The exact state formulations used for the independent questions.
  -- Read only the conclusions of the proved equivalences.
  for (gate, name) in [(Gate.scale, ``scaling_iff_states), (Gate.werner, ``someWerner_iff)] do
    if let some lemmaInfo := env.find? name then
      if lemmaInfo.type.isAppOfArity ``Iff 2 && eq ty lemmaInfo.type.appArg! then return some gate
  for (gate, name) in [(Gate.w, ``FixedW), (Gate.werner, ``SomeWerner), (Gate.scale, ``Scaling)] do
    if ty.isAppOfArity name 1 ||
        (ty.isAppOfArity ``Exists 2 && eq ty.appArg! (mkConst name)) then return some gate
  return none

private meta def targetGate : String → Option Gate
  | "scale" => some .scale
  | "werner" => some .werner
  | "w" => some .w
  | "n12" => some .n12
  | "any" => some .any
  | _ => none

-- Module imports can expose a proved constant with its body hidden. Check
-- the compiled proof's dependencies, including those behind module boundaries.
private meta def checkedType (name : Name) : CommandElabM Expr := do
  let some info := (← getEnv).find? name
    | throwError "Expected a theorem imported by Goal or Solution, got '{name}'"
  if info.isUnsafe || info.isPartial then
    throwError "Expected a safe proof, got '{name}'"
  for ax in ← collectAxioms name do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax} in {name}"
  return info.type

run_cmd do
  let env ← getEnv
  for (name, gate) in [(``Scaling, Gate.scale), (``SomeWerner, Gate.werner), (``FixedW, Gate.w)] do
    unless classify env (mkApp (mkConst name) (mkConst ``inverse)) == some gate do
      throwError "Wrong gate for {name}"
  unless classify env (mkApp (mkConst ``Not) (mkConst ``LocEqSep)) == some Gate.any &&
      classify env (mkApp (mkConst ``Not) (mkConst ``LocEqSep8)) == some Gate.n12 &&
      classify env (mkApp (mkConst ``localPowers) (mkConst ``wernerState)) == some Gate.w do
    throwError "Direct proofs must be accepted"
  for (name, gate) in [(``scaling_iff, Gate.scale), (``someWerner_iff, Gate.werner), (``fixedW_iff, Gate.w)] do
    let iffType := (← getConstInfo name).type
    unless classify env iffType.appFn!.appArg! == some gate do
      throwError "Failed existential check for {name}"
  for (name, gate) in [(``scaling_iff_states, Gate.scale), (``someWerner_iff, Gate.werner)] do
    let iffType := (← getConstInfo name).type
    unless classify env iffType.appArg! == some gate do
      throwError "Wrong direct conclusion for {name}"
  for name in [``scaling_iff_states, ``cofinal_below_iff, ``inverse_certified,
      ``Alignment.through_fifty, ``Pairs.through_119, ``refute_of_state, ``FixedW.localPowers, ``fixedW_iff, ``SomeWerner.refutes] do
    unless classify env (← checkedType name) == none do
      throwError "False positive for {name}"
  unless Gate.meets Gate.n12 Gate.any && !Gate.meets Gate.any Gate.n12 &&
      Gate.meets Gate.werner Gate.n12 && !Gate.meets Gate.n12 Gate.w && !Gate.meets Gate.werner Gate.w &&
      !Gate.meets Gate.scale Gate.n12 do throwError "Incorrect implication between gates"

run_cmd do
  -- Check the submitted theorem against the physical gate on every run.
  unless classify (← getEnv) (← checkedType ``AllCopies.scale) == some Gate.scale do
    throwError "AllCopies.scale no longer proves the scale statement"
  let input ← IO.getEnv "CERT"
  let want ← IO.getEnv "GATE"
  if input.isNone && want.isNone then
    logInfo "All-n regressions and the local AllCopies.scale precheck passed."
    return
  let some raw := input | throwError "Missing CERT=Fully.Qualified.theorem"
  let name := raw.toName
  let some gate := classify (← getEnv) (← checkedType name)
    | throwError "{name} needs a closed Scaling, SomeWerner, FixedW, localPowers wernerState, ¬ LocEqSep8 or ¬ LocEqSep proof"
  if let some target := want then
    let some g := targetGate target | throwError "Choose GATE=scale, werner, w, n12 or any"
    unless gate.meets g do throwError "{name} does not establish '{target}'"
  let label := match gate with
    | .scale => "scale"
    | .werner => "werner"
    | .w => "w"
    | .n12 => "n12"
    | .any => "any"
  logInfo m!"Local precheck only. Submit {name} for Comparator gate '{label}'."
