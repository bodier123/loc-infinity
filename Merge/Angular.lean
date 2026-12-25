module

public import Merge.Angular.Positive

@[expose] public section
/-! A binary obstruction to the pooled inequality for the actual Lending prior.
It uses the product projection of a *single* two-coordinate vector. This
differs from the two-word projection in Probe. -/

noncomputable section
open Finset
namespace Werner.Merge.Lending.Angular
variable {n : ℕ}

def scores (n : ℕ) : ListFn (Seeds n) Bool :=
  fun b => if b then testMap n (scoreMatrix n) else 0

theorem admissible (n : ℕ) : scores n ∈ testSpace n Bool := by
  intro b _
  cases b
  · exact ⟨0, map_zero (testMap n)⟩
  · exact ⟨scoreMatrix n, rfl⟩

/-- Negative signed first moment of the absolute score on the full prior. -/
theorem first_negative (hn : 4911135 ≤ n) :
    (law n).E (signedRow (binary n) true * |scores n true|) < 0 := by
  let F (z : Fin n → ℝ) := |variation id offset z|
  have h := push_product normalized x scaled bin site_law n F
  have neg : (∑ z : Seeds n, (∏ i, normalized (z i)) * |variation x (offset ∘ x) z|) < 0 :=
    h.trans_lt (bins_negative n hn)
  have scale (s) : weight s * q s = (193/1448) * normalized s := by
    unfold normalized units; ring
  rw [law, Six.discrete_apply]
  have termwise (z : Seeds n) :
      mass z * ((signedRow (binary n) true * |scores n true|) z) =
      (193/1448)^n * ((∏ i, normalized (z i)) * |variation x (offset ∘ x) z|) := by
    rw [ContinuousMap.mul_apply, ContinuousMap.abs_apply, alice_yes,
      show scores n true = testMap n (scoreMatrix n) from rfl, score_eval,
      mass, ← mul_assoc, ← prod_mul_distrib]
    simp only [scale, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]
  simp only [termwise, ← mul_sum]
  exact mul_neg_of_pos_of_neg (by positivity) neg

theorem binary_identity (n : ℕ) :
    signedTotal (signedRow (binary n)) (scores n) =
      (2:ℝ) • (signedRow (binary n) true * |scores n true| -
        signedRow (binary n) true ^ 2 * |scores n true|) := by
  ext z
  have row : ∑ b, signedRow (binary n) b z = 1 :=
    response_sum (alice n) (binary n) (fun _ _ => K_unit _) z
  rw [Fintype.sum_bool] at row
  have q₂ : signedRow (binary n) false z = 1 - signedRow (binary n) true z := by linarith
  have t : scores n false = 0 := rfl
  simp only [signedTotal, Fintype.sum_bool, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.abs_apply, t, ContinuousMap.zero_apply, sub_self,
    abs_zero, sub_zero, zero_sub, abs_neg, q₂]
  ring

/-- Both off-diagonal terms are included. Subtracting the square can only
decrease the already negative signed first moment. -/
theorem negative (hn : 4911135 ≤ n) :
    (law n).E (signedTotal (signedRow (binary n)) (scores n)) < 0 := by
  rw [binary_identity, map_smul, smul_eq_mul, map_sub]
  have sq := (law n).nonneg (signedRow (binary n) true ^ 2 * |scores n true|) (by
    intro z
    rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.abs_apply]
    exact mul_nonneg (sq_nonneg _) (abs_nonneg _))
  linarith only [sq, first_negative hn]

end Werner.Merge.Lending.Angular
