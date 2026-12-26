module

public import Solution.Matching.Design
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A strict improvement over the second-moment estimate

A quadratic deficit in the tangent bound for the square root is paid
by the variance of the projected length, even for complex test vectors.
All numerical constants are rational.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace Werner.Spin.Detector
open Werner.Matching (sizeSq sizeSq_nonneg)

private theorem tangent {S Y : ℝ} (hs : 0 ≤ S) (hy : 0 ≤ Y) (hle : Y ≤ 2*S) :
    12*S*Real.sqrt S*Real.sqrt Y ≤ 12*S^2 + 6*S*(Y-S) - (Y-S)^2 := by
  have e : (Real.sqrt Y + Real.sqrt S)^2 ≤ 6*S := by
    nlinarith only [Real.sq_sqrt hs, Real.sq_sqrt hy, hle,
      sq_nonneg (Real.sqrt Y - Real.sqrt S)]
  have eq (a b : ℝ) : 12*(a^2)^2 + 6*a^2*(b^2-a^2) - (b^2-a^2)^2 -
      12*a^2*a*b = (b-a)^2 * (6*a^2 - (b+a)^2) := by ring
  have k := eq (Real.sqrt S) (Real.sqrt Y)
  rw [Real.sq_sqrt hs,Real.sq_sqrt hy] at k
  exact sub_nonneg.mp (k.ge.trans' (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr e)))

private theorem envelope (S x : ℝ) :
    12*S^2 + 6*S*(x/80) - (81/80)^2/14*x^2 ≤ 12*(4381/4374)*S^2 := by
  linarith only [sq_nonneg (x-1120/2187*S)]

def mass (a : ℝ) (v : TestVec) (z : Lottery) :=
  a + 27/16 * projected (frames z) v

private theorem shifted (a : ℝ) (v : TestVec) :
    (𝔼 z, (mass a v z - (a + sizeSq v))) = sizeSq v / 80 := by
  simp only [mass,expect_sub_distrib,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,frames_first]
  ring

private theorem shifted_square (a : ℝ) (v : TestVec) :
    (81/80)^2/14 * sizeSq v ^ 2 ≤ 𝔼 z, (mass a v z - (a + sizeSq v)) ^ 2 := by
  have e (z) : (mass a v z - (a + sizeSq v))^2 =
      (27/16)^2 * (projected (frames z) v)^2 -
       (2*(27/16)*sizeSq v) * projected (frames z) v + sizeSq v ^ 2 := by
    unfold mass
    ring
  simp only [e,expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const,frames_first]
  linarith only [variance v,sq_nonneg (sizeSq v)]

theorem length_avg {a : ℝ} (ha : 0 ≤ a) (v : TestVec) :
    (𝔼 z, Real.sqrt (mass a v z)) ≤ 4381/4374 * Real.sqrt (a + sizeSq v) := by
  let S := a + sizeSq v
  have hx := sizeSq_nonneg v
  have hs : 0 ≤ S := add_nonneg ha hx
  have hy (z : Lottery) : 0 ≤ mass a v z :=
    add_nonneg ha (mul_nonneg (by norm_num) (projected_nonneg _ _))
  have hle (z : Lottery) : mass a v z ≤ 2*S := by
    unfold mass S
    linarith [frames_le z v]
  rcases hs.eq_or_lt with he|he
  · apply expect_le univ_nonempty
    intro z _
    have hz : mass a v z = 0 := by linarith [hle z,hy z]
    rw [hz,Real.sqrt_zero]
    positivity
  have e : 12*S*Real.sqrt S * (𝔼 z, Real.sqrt (mass a v z)) ≤
      12*S^2 + 6*S*(𝔼 z, (mass a v z-S)) - (𝔼 z, (mass a v z-S)^2) := by
    have h := expect_le_expect (s:=univ) (fun z _ => tangent hs (hy z) (hle z))
    simpa only [← mul_expect,expect_sub_distrib,expect_add_distrib,Fintype.expect_const] using h
  have eq : 12*S*Real.sqrt S * (4381/4374 * Real.sqrt S) = 12*(4381/4374)*S^2 := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hs]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 12*S*Real.sqrt S by positivity)
  rw [eq]
  have h1 : (𝔼 z, (mass a v z-S)) = sizeSq v/80 := shifted a v
  have h2 : (81/80)^2/14 * sizeSq v^2 ≤ 𝔼 z, (mass a v z-S)^2 := shifted_square a v
  rw [h1] at e
  exact e.trans ((sub_le_sub_left h2 _).trans (envelope S _))

end Werner.Spin.Detector
