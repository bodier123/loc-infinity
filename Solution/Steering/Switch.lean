module

public import Solution.Steering.Extract
public import Solution.ExclusionBell

/-!
# Switching the trusted lab in the steerable case
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Werner.Steering
open Exclusion (Mat Tables)

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

def Negative (Z : Mat (H × H)) : Prop :=
  Z.IsHermitian ∧ Stable Z ∧ swapValue Z < 0

def HasNegative : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (Z : Mat (D × D)), Negative Z

/-- The failed test may already involve an arbitrary power of ρ. -/
theorem switch_lab {ρ : MState (H × K)} (loc : Merge.localPowersOn ρ) (h : ¬ Simple ρ.m) :
    HasNegative := by
  unfold Simple at h
  push Not at h
  obtain ⟨n,_,X,A,_,_,_,_,_,M,G,hm,hg,hv,neg⟩ := h
  have htab (m : ℕ) [NeZero m] :
      Tables (Exclusion.copies (Fin m) (Exclusion.copies (Fin n) ρ.m)) := by
    let I := Fin m × Fin n
    have base : Tables (Exclusion.copies (Fin (Fintype.card I)) ρ.m) :=
      Exclusion.tables_on_words loc _ Fintype.card_pos
    have prod : Tables (Exclusion.copies I ρ.m) := Tables.rename (T:=ρ.m) base (Fintype.equivFin I)
    exact @Tables.blocks H K (Fin m) (Fin n) _ _ _ _ _ _ _ _ ρ.m prod
  obtain ⟨Z,hZ⟩ := of_failed_test (Exclusion.copies_psd ρ.psd)
    (Exclusion.copies_trace ρ.tr') htab hm hg hv neg
  exact ⟨Fin n → K,inferInstance,inferInstance,Z,hZ⟩

end Werner.Steering
