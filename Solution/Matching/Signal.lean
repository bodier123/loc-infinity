module

public import Solution.Matching.Detector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact operator identity of the sign menu

With scores doubled, the averaged effect at each coordinate is the
corresponding spin word. Each signal coordinate is measured by the
same finite menu.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators ComplexOrder ComplexConjugate

namespace Werner.Spin.Detector
open Limit
open Exclusion (box box_mul)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem block_left (d : Directions I) (a : Signs I) (x : Word I) :
    block d a x = sector d a * word d x := by
  have e : word d x * sector d a = sector d a * word d x := by
    simp only [word,sector,box_mul,letter_comm]
  rw [block,Matrix.mul_assoc,e,← Matrix.mul_assoc,sector_idem]

theorem block_sum (d : Directions I) (x : Word I) : (∑ a, block d a x) = word d x := by
  simp only [block_left,← Matrix.sum_mul,sector_total,Matrix.one_mul]

private theorem sandwich {H : Type} [Fintype H] [DecidableEq H]
    (P : Mat H) {A : Mat H} (ha : Aᴴ = A)
    (m : Signs H) {N : ℝ} (hn : 0 < N) :
    (𝔼 g, 𝔼 h, ∑ c, (2 * probe g h m c A) • ((8*N)⁻¹ • (P * ray g h m c * P))) =
      N⁻¹ • (P * A * P) := by
  have e (g h : Signs H) (c : Phase) :
      (2 * probe g h m c A) • ((8*N)⁻¹ • (P * ray g h m c * P)) =
      (2*(8*N)⁻¹) • (P * (probe g h m c A • ray g h m c) * P) := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_right_comm]
  simp only [e,← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,← smul_expect,
    ← mean_mul,← mul_mean,reconstruct m ha]
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  field_simp
  ring

theorem signal (d : Directions I) (x : Word I) :
    (𝔼 g, 𝔼 h, ∑ o, (2 * test d g h o x) • effect d g h o) = word d x := by
  have e (a : Signs I) (u : Reg I) :
      (𝔼 g, 𝔼 h, ∑ c, (2 * test d g h (a,u,c) x) • effect d g h (a,u,c)) =
        (4^(Fintype.card I):ℝ)⁻¹ • block d a x := by
    change (𝔼 g, 𝔼 h, ∑ c, (2 * probe g h (mask u) c (block d a x)) •
      ((8 * 4 ^ Fintype.card I:ℝ)⁻¹ • (sector d a * ray g h (mask u) c * sector d a))) = _
    rw [sandwich _ (block_adj d a x) _ (by positivity)]
    rw [block,← Matrix.mul_assoc,← Matrix.mul_assoc,sector_idem,Matrix.mul_assoc,
      sector_idem]
  simp only [Answer,Fintype.sum_prod_type,expect_sum_comm univ (univ : Finset (Signs I)),
    expect_sum_comm univ (univ : Finset (Reg I)),e]
  have sum (a : Signs I) :
      (∑ _ : Reg I, (4^(Fintype.card I):ℝ)⁻¹ • block d a x) = block d a x := by
    rw [sum_const,card_univ,reg_card,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,Nat.cast_ofNat,
      smul_inv_smul₀ (by positivity)]
  simp only [sum,block_sum]

end Werner.Spin.Detector
