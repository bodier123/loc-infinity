import Challenge
import Traversal
import Merge.AllN.Criteria
import Merge.AllN.Counterexample
import Lean.Util.CollectAxioms

/- Audit client for the actual challenge types. The axiom audit at
the end rejects any dependence of the proofs on a challenge placeholder. -/
namespace Judge
open Lean Werner.AllN

def question : Gate → Prop
  | .scale => type_of% AllCopies.scale
  | .werner => type_of% AllCopies.werner
  | .w => type_of% AllCopies.w
  | .n12 => type_of% AllCopies.n12
  | .any => type_of% AllCopies.any

theorem question_iff_claim (g : Gate) : question g ↔ g.Claim := by
  cases g with
  | scale => exact scaling_iff_states.symm
  | werner => exact someWerner_iff.symm
  | w | n12 | any => exact Iff.rfl

theorem exact_question (g : Gate) : question g ↔ g.Intent :=
  (question_iff_claim g).trans g.claim_iff_intent

theorem consequence {g k : Gate} (ok : g.meets k) (proof : question g) : k.Intent :=
  k.claim_iff_intent.mp (Gate.sound ok ((question_iff_claim g).mp proof))

theorem solution {g : Gate} (fixed : g ≠ .scale) (proof : question g) :
    FiniteCounterexample :=
  Gate.counterexample fixed ((question_iff_claim g).mp proof)

def target : Gate → Name
  | .scale => ``AllCopies.scale
  | .werner => ``AllCopies.werner
  | .w => ``AllCopies.w
  | .n12 => ``AllCopies.n12
  | .any => ``AllCopies.any

def permitted : List Name := [``propext,``Classical.choice,``Quot.sound]

/- Model of a completed pair of checks, specialized to no definition holes.
The record of a theorem target or permitted axiom is its header. Other
records include the whole compared declaration. The graph and records are
at the level of parsed exports. -/
structure Run (g : Gate) (Record : Type) where
  challenge : Name → Record
  submission : Name → Record
  signatureEdges : Name → Name → Prop
  proofEdges : Name → Name → Prop
  isAxiom : Name → Prop
  seeds : List Name -- primitive targets and constants in all four header types
  compared : List Name
  inspected : List Name
  compareTrace : Walk signatureEdges ∅ seeds compared
  axiomTrace : Walk proofEdges ∅ [target g] inspected
  leanAccepted : Prop
  nanodaAccepted : Prop

namespace Run
variable {g : Gate} {Record : Type} (r : Run g Record)

/-- Checks on popped entries. Header comparisons precede the first walk. -/
def checks : Prop :=
  (∀ x ∈ target g :: permitted, r.challenge x = r.submission x) ∧
  (∀ x ∈ r.compared, r.challenge x = r.submission x) ∧
  (∀ x ∈ r.inspected, r.isAxiom x → x ∈ permitted)

def Support := {x : Name // x ∈ target g :: permitted ∨ Reach r.signatureEdges r.seeds x}

def restrict (env : Name → Record) : r.Support → Record := fun x => env x.val

def clean : Prop :=
  ∀ x, Reach r.proofEdges [target g] x → r.isAxiom x → x ∈ permitted

/-- Exactness of the two dependency checks on a complete trace. -/
theorem checks_iff : r.checks ↔
    r.restrict r.challenge = r.restrict r.submission ∧ r.clean := by
  unfold checks clean
  rw [r.compareTrace.check_iff, r.axiomTrace.check_iff]
  constructor
  · rintro ⟨hh,hd,ha⟩
    refine ⟨?_,ha⟩
    funext x
    exact x.property.elim (hh x.val) (hd x.val)
  · rintro ⟨he,ha⟩
    exact ⟨fun x h => congrFun he ⟨x,.inl h⟩,fun x h => congrFun he ⟨x,.inr h⟩,ha⟩

theorem no_sorry (ax : r.isAxiom ``sorryAx)
    (used : Reach r.proofEdges [target g] ``sorryAx) : ¬ r.checks := by
  intro passed
  exact (by decide : ``sorryAx ∉ permitted) ((r.checks_iff.mp passed).2 _ used ax)

/-- The two kernels must both return success. -/
def passed : Prop := r.checks ∧ r.leanAccepted ∧ r.nanodaAccepted

/-- Metatheoretic assumption on a kernel for this export. It concerns only
the submission, and says nothing about its agreement with the challenge. -/
def kernelSound (read : (r.Support → Record) → Prop) (accepted : Prop) : Prop :=
  accepted → r.clean → read (r.restrict r.submission)

/-- The reader and its domain model the denotation of the selected header
in its dependency environment. The source-level correspondence of a real
execution with the traces is a separate argument in paper/judge.tex. -/
theorem sound (read : (r.Support → Record) → Prop)
    (trusted : read (r.restrict r.challenge) ↔ question g)
    (kernel : r.kernelSound read r.leanAccepted ∨ r.kernelSound read r.nanodaAccepted)
    (pass : r.passed) : question g := by
  obtain ⟨ok,hL,hN⟩ := pass
  obtain ⟨same,cleanProof⟩ := r.checks_iff.mp ok
  apply trusted.mp
  rw [same]
  exact kernel.elim (fun k => k hL cleanProof) (fun k => k hN cleanProof)

theorem verdict (read : (r.Support → Record) → Prop)
    (trusted : read (r.restrict r.challenge) ↔ question g)
    (kernel : r.kernelSound read r.leanAccepted ∨ r.kernelSound read r.nanodaAccepted)
    (pass : r.passed) :
    g.Intent ∧ (∀ k, g.meets k → k.Intent) ∧ (g ≠ .scale → FiniteCounterexample) := by
  have h := r.sound read trusted kernel pass
  exact ⟨(exact_question g).mp h,fun _ ok => consequence ok h,fun hg => solution hg h⟩
end Run

open Lean.Elab.Command in
run_cmd do
  for n in [``question, ``exact_question, ``consequence, ``solution, ``Walk.check_iff,
            ``Run.checks_iff, ``Run.no_sorry, ``Run.sound, ``Run.verdict] do
    for ax in ← collectAxioms n do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
  logInfo "Checked the five challenge types and conditional soundness. No submission evaluated."

end Judge
