module

public import Solution.Steering.Switch
public import Solution.Steering.Post
public import Solution.Repetition.Powers
public import Merge.AllN.Counterexample

/-!
# Negative swap from unrestricted whole-word overlap

No assumption about either party simulating a quantum measurement enters
this implication. Whether a steering test fails determines which lab of
the original state furnishes the new input space.
-/

@[expose] public noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace Werner.Steering
open Exclusion (Mat)

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

theorem inhabited_of_state (ρ : MState H) : Nonempty H := by
  by_contra! h
  have e := ρ.tr'
  simp [trace] at e

theorem of_simple {ρ : MState (H × K)} (h : Simple ρ.m) (he : ¬ QIT.IsSeparable.{0,0,0} ρ) :
    ∃ Z : Mat (H × H), Negative Z := by
  let _ : Nonempty H := (inhabited_of_state ρ).map Prod.fst
  let _ : Nonempty K := (inhabited_of_state ρ).map Prod.snd
  rw [separable_iff_matrices] at he
  obtain ⟨W,hw,hp,neg⟩ := matrix_witness ρ.psd.isHermitian ρ.tr' he
  exact ⟨post ρ.m W,post_herm ρ.psd.isHermitian hw,
    (h.stable ρ.tr').post_map hw hp,by rwa [post_swap]⟩

theorem negative_of_local {ρ : MState (H × K)} (loc : Merge.localPowersOn ρ)
    (he : ¬ QIT.IsSeparable.{0,0,0} ρ) : HasNegative := by
  by_cases h : Simple ρ.m
  · obtain ⟨Z,hZ⟩ := of_simple h he
    exact ⟨H,inferInstance,inferInstance,Z,hZ⟩
  exact switch_lab loc h

theorem negative_of_slow {ρ : MState (H × K)} (h : Repetition.SlowPowers ρ)
    (he : ¬ QIT.IsSeparable.{0,0,0} ρ) : HasNegative :=
  negative_of_local ((Repetition.powers_iff ρ).mp h) he

theorem negative_of_counterexample (h : ¬ Merge.LocEqSep) : HasNegative := by
  obtain ⟨_,_,_,_,_,_,ρ,hρ,he⟩ := AllN.any_iff_counterexample.mp h
  exact negative_of_local hρ he

end Werner.Steering
