module

public import Solution.Steering.Twirl
public import Solution.Steering.Negative
public import QuantumLib.LeanQIT.Entanglement.PPT

/-!
# The NPT Werner state forced by unrestricted slow overlap

Only the new state is constrained to have quantum hidden responses.
The dimension may increase. Normalization preserves the ratio of the
swap expectation to the trace.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat)
open Werner.Alignment (exchange)

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

theorem npt_of_swap {ρ : MState (H × H)} (h : swapValue ρ.m < 0) : ¬ QIT.IsPPT ρ := by
  intro hp
  let v (x : H × H) : ℂ := if x.1 = x.2 then 1 else 0
  have e := Matrix.PosSemidef.dotProduct_mulVec_nonneg hp v
  apply h.not_ge
  simpa [swapValue,dotProduct,mulVec,Fintype.sum_prod_type,v,ite_mul,mul_ite]
    using (Complex.nonneg_iff.mp e).1

omit [Fintype H] in
theorem SymmetricForm.scale {T : Mat (H × H)} (h : SymmetricForm T) (c : ℝ) :
    SymmetricForm (c • T) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨c*a,c*b,by rw [smul_add,smul_smul,smul_smul]⟩

/-- One fixed physical state. All menu and power quantifiers are inside
the definition of Stable. -/
structure Witness (ρ : MState (H × H)) : Prop where
  form : SymmetricForm ρ.m
  swap : swapValue ρ.m < 0
  npt : ¬ QIT.IsPPT ρ
  stable : Stable ρ.m

def HasWerner : Prop :=
  ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (ρ : MState (H × H)), Witness ρ

theorem Negative.state {T : Mat (H × H)} (h : Negative T) :
    ∃ ρ : MState (H × H), Witness ρ ∧ swapValue ρ.m = T.trace.re⁻¹ * swapValue T := by
  obtain ⟨R,hr,hf,ht,hs⟩ := h.twirl
  have hp := hr.physical hf
  have ne : R ≠ 0 := by
    intro e
    have h0 := hr.2.2
    rw [e,swap_eval,map_zero] at h0
    exact (lt_irrefl _ h0)
  have ht0 := Probes.trace_pos hp ne
  let ρ := MState.normalizePSD R hp ht0.ne'
  have e : ρ.m = R.trace.re⁻¹ • R := MState.normalizePSD_matrix _ _ _
  have neg : swapValue ρ.m < 0 := by
    rw [e,swap_smul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ht0) hr.2.2
  exact ⟨ρ,⟨e.symm ▸ hf.scale _,neg,npt_of_swap neg,by
    rw [e]
    exact hr.2.1.scale (inv_nonneg.mpr ht0.le)⟩,by rw [e,swap_smul,ht,hs]⟩

theorem HasNegative.state (h : HasNegative) : HasWerner := by
  obtain ⟨H,_,_,T,hT⟩ := h
  obtain ⟨ρ,hρ,_⟩ := hT.state
  exact ⟨H,inferInstance,inferInstance,ρ,hρ⟩

theorem werner_of_slow {ρ : MState (H × D)} (h : Repetition.SlowPowers ρ)
    (he : ¬ QIT.IsSeparable.{0,0,0} ρ) : HasWerner := (negative_of_slow h he).state

theorem werner_of_counterexample (h : ¬ Merge.LocEqSep) : HasWerner :=
  (negative_of_counterexample h).state

theorem Witness.entangled {ρ : MState (H × H)} (h : Witness ρ) :
    ¬ QIT.IsSeparable.{0,0,0} ρ :=
  fun hs => h.npt (QIT.isPPT_of_isSeparable hs)

/-- Embed and twirl with *no change* in the normalized swap value. -/
theorem Witness.embed {ρ : MState (H × H)} (h : Witness ρ)
    {U : Matrix D H ℂ} (hu : Uᴴ * U = 1) :
    ∃ σ : MState (D × D), Witness σ ∧ swapValue σ.m = swapValue ρ.m := by
  have hn : Negative ρ.m := ⟨ρ.psd.isHermitian,h.stable,h.swap⟩
  have hm : Negative (move U ρ.m) := by
    simpa using (hn.orbit (w:=fun _ : Unit => 1) (fun _ => zero_le_one) (by simp)
      (U:=fun _ => U) (fun _ => hu)).1
  obtain ⟨σ,hσ,e⟩ := hm.state
  exact ⟨σ,hσ,by rwa [move_trace hu,move_swap hu,ρ.tr',Complex.one_re,inv_one,one_mul] at e⟩

end Werner.Steering
