module

public import Merge.Current
public import Merge.OneCopy
public import Merge.Samples

@[expose] public section
/-! The one-copy construction closes the first block of the merged
program. The finite-frame obstruction below needs no supplied frame. -/
noncomputable section
namespace Werner.Merge

theorem one_majority {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM 1 A) :
    Majority Six.frame M := (majority_iff _ Six.frame_sampling M).mpr (Six.one_exact M)

theorem one_block : Block 1 :=
  ⟨Six.Seed,inferInstance,Six.frame,fun M => .inr (one_majority M)⟩

/-- Both the entanglement and arbitrary one-copy Bell locality are closed. -/
theorem one_verified :
    wernerState.m = candidate ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState ∧ AllMeasurementsLocal 1 :=
  ⟨witness.1,witness.2.2,Six.one_copy⟩

def Remaining : Prop := ∀ m : ℕ, 2 ≤ m → Block m

theorem remaining_iff : Remaining ↔ OpenInput := by
  constructor
  · intro later m hm
    by_cases h : m = 1
    · subst m; exact one_block
    exact later m (by omega)
  · exact fun h m hm => h m (by omega)

/-- The all-copy conclusion still takes its remaining premises. -/
theorem current_from_two (later : Remaining) :
    wernerState.m = candidate ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState ∧ localPowers wernerState ∧ ¬ LocEqSep8 :=
  current (remaining_iff.mp later)

theorem failure_test {m : ℕ} (hm : 0 < m) (bad : ¬ AllMeasurementsLocal m) :
    2 ≤ m ∧
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (M : WordPOVM m A),
      let F := Six.finiteFrame m
      ¬ Exact F M ∧ (m ≤ 725 → ¬ RayProof F M) ∧
      ∃ h : ListFn (Six.BlockSeed m) A, Centered F M h ∧
        ceiling F.μ h < value F.μ (signed F M) h ∧
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n credit,
          Evidence F.μ (value F.μ (signed F M) h) h (1/2) 2 n credit → credit ≤ 3*r^n := by
  have h : m ≠ 1 := by
    rintro rfl
    exact bad Six.one_copy
  exact ⟨by omega,necessary_at_failure bad (Six.finiteFrame m)⟩

/-- For the explicit product prior at any length the exact-law
criterion has both directions. Neither direction assumes Bell failure. -/
theorem product_majority_iff {A : Type} [Fintype A] [Nonempty A] {m : ℕ}
    (M : WordPOVM m A) : Majority (Six.finiteFrame m) M ↔ Exact (Six.finiteFrame m) M :=
  majority_iff _ (Six.words_sampling m) M

end Werner.Merge
