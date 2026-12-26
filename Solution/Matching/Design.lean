module

public import Solution.Matching.Frames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact first and second projection moments

Mix the coordinate plane with weight 1/7 and the slanted plane with
weight 6/7. Their diagonal contributions to the second moment cancel.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace Werner.Spin.Detector
open Limit (eps)
open Werner.Matching (sizeSq avg_pair)

theorem avg_frames (f : Frame → ℝ) :
    (𝔼 z, f (frames z)) =
    ((𝔼 π, f (plain π)) + 6 * (𝔼 π, 𝔼 r, 𝔼 s, f (slant π r s)))/7 := by
  have e (g : Fin 7 → ℝ) : (𝔼 i, g i) = (g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6)/7 := by
    rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_seven,Fintype.card_fin,Nat.cast_ofNat]
  simp only [Lottery,avg_pair]
  rw [e]
  simp +decide only [frames,if_true,if_false,Fintype.expect_const]
  ring

theorem plain_first (v : TestVec) :
    (𝔼 π, projected (plain π) v) = 3/5 * sizeSq v := by
  simp only [plain_mass,expect_add_distrib,avg_mass]
  ring

theorem plain_second (v : TestVec) :
    (𝔼 π, projected (plain π) v ^ 2) = 3/10 * (sizeSq v ^ 2 + diagSum v) := by
  have eq (a b c : ℝ) :
      (a+b+c)^2 = a^2+b^2+c^2+2*(a*b+a*c+b*c) := by ring
  simp only [plain_mass,eq,expect_add_distrib,← mul_expect,avg_square,
    avg_mixed v (by decide : (0:Axis) ≠ 1),avg_mixed v (by decide : (0:Axis) ≠ 3),
    avg_mixed v (by decide : (1:Axis) ≠ 3)]
  ring

private theorem signs_mean (a b c : ℝ) :
    (𝔼 r : Bool, 𝔼 s : Bool, (a + eps r * b + eps s * c)) = a := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,eps,Fintype.card_bool]
  norm_num
  ring

private theorem signs_second (t a b c : ℝ) :
    (𝔼 r, 𝔼 s, ((t+a)/2 + eps r * b + eps s * c)^2) =
      1/4*(t^2+2*t*a+a^2)+b^2+c^2 := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,eps,Fintype.card_bool]
  norm_num
  ring

theorem slant_first (v : TestVec) :
    (𝔼 π, 𝔼 r, 𝔼 s, projected (slant π r s) v) = 3/5 * sizeSq v := by
  simp only [slant_mass,signs_mean]
  simp only [div_eq_mul_inv,← expect_mul,expect_add_distrib,
    Fintype.expect_const,avg_mass]
  ring

theorem slant_second (v : TestVec) :
    (𝔼 π, 𝔼 r, 𝔼 s, projected (slant π r s) v ^ 2) =
      7/20 * sizeSq v ^ 2 - 1/20 * diagSum v + 1/10 * frob v := by
  simp only [slant_mass,signs_second,expect_add_distrib,← mul_expect,
    Fintype.expect_const,avg_mass,avg_square,avg_cross v (by decide : (1:Axis) ≠ 2),
    avg_cross v (by decide : (3:Axis) ≠ 4)]
  ring

theorem frames_first (v : TestVec) :
    (𝔼 z, projected (frames z) v) = 3/5 * sizeSq v := by
  rw [avg_frames (fun p => projected p v),plain_first,slant_first]
  ring

theorem frames_second (v : TestVec) :
    (𝔼 z, projected (frames z) v ^ 2) = 12/35 * sizeSq v ^ 2 + 3/35 * frob v := by
  rw [avg_frames (fun p => projected p v ^ 2),plain_second,slant_second]
  ring

theorem variance (v : TestVec) :
    9/350 * sizeSq v ^ 2 ≤ (𝔼 z, projected (frames z) v ^ 2) - (3/5 * sizeSq v)^2 := by
  rw [frames_second]
  linarith [frob_lower v]

end Werner.Spin.Detector
