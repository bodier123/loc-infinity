import Merge.Angular
import Merge.Normalize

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

private theorem shifted_binary {H : Op n} (hh : H.IsHermitian) :
    ∃ (D : POVM n Bool) (c : ℝ), 0 < c ∧ D.op true - D.op false = c • H := by
  let L := 1 + ∑ i, |hh.eigenvalues i|
  have hL : 0 < L := by unfold L; positivity
  let t := 1/(2*L)
  have ht : 0 < t := by unfold t; positivity
  have te : t*L = 1/2 := by unfold t; field_simp; ring
  have bound (i : Word n) : |hh.eigenvalues i| ≤ L := by
    unfold L
    exact le_add_of_nonneg_of_le zero_le_one (single_le_sum
      (f:=fun j => |hh.eigenvalues j|) (fun _ _ => abs_nonneg _) (mem_univ i))
  let D : POVM n Bool := {
    op := fun b => (1/2:ℝ) • (1:Op n) + (if b then t else -t) • H
    positive := by
      intro b
      apply shifted_positive hh
      intro i
      obtain ⟨p,q⟩ := abs_le.mp (bound i)
      cases b
      · simp only [Bool.false_eq_true, if_false, neg_mul, ← sub_eq_add_neg, ← te]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left q ht.le)
      · simp only [if_true, ← te, ← mul_add]
        exact mul_nonneg ht.le (by rw [add_comm]; exact neg_le_iff_add_nonneg.mp p)
    total := by
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, neg_smul]
      rw [add_add_add_comm,add_neg_cancel,add_zero,← add_smul]
      norm_num }
  refine ⟨D,t+t,by positivity,?_⟩
  simp [D, add_smul, sub_neg_eq_add]

/-- The full ordered sum is negative with Bob's ordinary answer
probabilities as the two scores (unit reward for a match). -/
theorem negative_binary (hn : 4911135 ≤ n) :
    ∃ D : POVM n Bool, (law n).E (signedTotal (signedRow (binary n))
      (fun b => response (bob n) (D.op b))) < 0 := by
  obtain ⟨D,c,hc,hd⟩ := shifted_binary (score_hermitian n)
  refine ⟨D,?_⟩
  let g := fun b => testMap n (D.op b)
  have diff (i j : Bool) : g i - g j = c • (scores n i - scores n j) := by
    have h : g true - g false = c • testMap n (scoreMatrix n) := by
      rw [show g true - g false = testMap n (D.op true - D.op false) by simp [g], hd, map_smul]
    cases i <;> cases j <;> simp [scores, h, ← neg_sub (g true)]
  have e : signedTotal (signedRow (binary n)) g =
      c • signedTotal (signedRow (binary n)) (scores n) := by
    ext z
    simp only [signedTotal, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.abs_apply, diff, ContinuousMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hc, mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change (law n).E (signedTotal _ g) < 0
  rw [e,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc (negative hn)

end Werner.Merge.Lending.Angular
