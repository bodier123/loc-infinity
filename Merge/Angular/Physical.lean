module

public import Merge.Angular
public import Merge.Matching

@[expose] public section
/-! Both lists in the obstruction can be obtained from actual binary
measurements. Bob uses a positive rescaling and a common shift. This is
still a test of the signed criterion, without a Bell-inequality claim. -/

noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending.Angular
variable {n : ℕ}

private theorem base_star (i j : Letter) : conj (base j i) = base i j := by
  simp only [base, unitEntry, map_sub, apply_ite (starRingEnd ℂ), map_one, map_zero,
    map_mul, map_ofNat, starRingEnd_self_apply, eq_comm (a := j) (b := i), and_comm]
  ring

private theorem shift_star (i j : Letter) : conj (shift j i) = shift i j := by
  simp only [shift, unitEntry, map_div₀, map_sub, map_mul, map_ofNat,
    apply_ite (starRingEnd ℂ), map_one, map_zero, base_star, eq_comm (a := j) (b := i)]

theorem score_hermitian (n : ℕ) : (scoreMatrix n).IsHermitian := by
  ext i j : 1
  simp only [scoreMatrix, term, productOp, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Complex.star_def, map_sum, map_prod]
  apply sum_congr rfl
  intro k _
  apply prod_congr rfl
  intro l _
  split
  · exact shift_star _ _
  · exact base_star _ _

/-- The full ordered sum is negative with Bob's ordinary answer
probabilities as the two scores (unit reward for a match). -/
theorem negative_binary (hn : 4911135 ≤ n) :
    ∃ D : WordPOVM n Bool, (law n).E (signedTotal (signedRow (binary n))
      (fun b => response (bob n) (D.effects b))) < 0 := by
  exact negative_matching (binary n) (scores n) (admissible n) (negative hn)

end Werner.Merge.Lending.Angular
