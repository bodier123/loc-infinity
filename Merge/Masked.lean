module

public import Merge.HaarShift

@[expose] public section
/-! The mask bound for full physical menus. At m = 1 the unit mask
reconstructs exactly the correlations of the original tensor power. -/
noncomputable section
open Finset
namespace Werner.Alignment
open Werner.Merge

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- Produce both comparisons and the signed score expansion for a fixed menu. -/
theorem quantum_tests (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (u : ℝ)
    (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u) :
    ∃ b : Finset (Fin n) → ℝ, Tests b ∧
      b ∅ = u-score (readout M D (patch ∅ scaledFlip (family 0))) f ∧
      ∀ S : Finset (Fin n), S.Nonempty →
        score (readout M D (patch S (candidate - family 0) (family 0))) f = -term b S := by
  apply tests_of_slacks M D (fun _ _ hb => symBlock_nonneg _ (slack_ray M D hb)) _ f u hu
  intro g r hr S _
  exact criticalBlock_slack M D g r S fun M' D' =>
    critical_slack (haar_shift (S → Letter)) M' D' g r hr zero_le_one le_rfl

theorem masked (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (readout M D (patch ∅ scaledFlip (family 0)) +
      ∑ S ∈ univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) := by
  refine masked_local _ (fun S => readout M D (patch S (candidate - family 0) (family 0)))
    univ m hm (by simpa using hn) ?_ ξ hξ
  intro f u hu
  obtain ⟨b,hb,h₀,e⟩ := quantum_tests M D f u hu
  exact ⟨b,hb,h₀,fun S _ hs => e S (card_pos.mp (hm.trans hs))⟩

theorem through_fifty (hn : n ≤ 50) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  have H := masked M D 1 le_rfl (by simpa using hn) (fun _ => 1) (by intro S; norm_num)
  have f : ((univ : Finset (Fin n)).powerset.filter fun S => 1 ≤ S.card) =
      univ.powerset.erase ∅ := by
    ext S
    simp [Nat.one_le_iff_ne_zero]
  have b : patch (∅ : Finset (Fin n)) scaledFlip (family 0) =
      patch ∅ (candidate - family 0) (family 0) := by
    ext i j : 1
    simp [patch]
  have e : (onWords wernerState n).m =
      ∑ S : Finset (Fin n), patch S (candidate - family 0) (family 0) := by
    have h := patch_expand (univ : Finset (Fin n)) (candidate - family 0) (family 0) 1 1
    simp only [one_smul,sub_add_cancel,one_pow,mul_one,powerset_univ] at h
    rw [← h]
    ext ⟨i,k⟩ ⟨j,l⟩ : 1
    simp [patch,onWords_apply,wernerState_matrix]
  rw [experiment_eq,← readout_state,e,map_sum]
  rw [f,powerset_univ,b] at H
  simp only [one_smul] at H
  rwa [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]

theorem local_fifty [DecidableEq A] [DecidableEq B] (hn : n ≤ 50)
    (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)) :
    QIT.Bell.IsLocal (measured (onWords wernerState n) M D) := by
  rw [← local_iff,← experiment_eq]
  exact through_fifty hn M D

end Werner.Alignment
