module

public import Solution.SpinBound
public import Solution.Matching.Game
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What the sign scores reconstruct

Polarize the sign identity on Hermitian matrices, then use the trace
pairing to recover the complete operator. This allows the sign tests
to be combined across two laboratories.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators ComplexOrder ComplexConjugate

namespace Werner.Spin.Detector
open Limit

variable {H X : Type} [Fintype H] [Fintype X]

omit [Fintype H] in
theorem mean_apply (f : X → Mat H) (i j : H) :
    (𝔼 x, f x) i j = 𝔼 x, f x i j := by
  simp only [expect,Matrix.smul_apply,Matrix.sum_apply]

theorem mean_trace (f : X → Mat H) : (𝔼 x, f x).trace = 𝔼 x, (f x).trace := by
  simp [expect]

omit [Fintype H] in
theorem mean_adj (f : X → Mat H) : (𝔼 x, f x)ᴴ = 𝔼 x, (f x)ᴴ := by
  simp [expect,conjTranspose_sum]

theorem mean_mul (f : X → Mat H) (B : Mat H) :
    (𝔼 x, f x) * B = 𝔼 x, f x * B := by
  simp only [expect,Matrix.smul_mul,Matrix.sum_mul]

theorem mul_mean (f : X → Mat H) (B : Mat H) :
    B * (𝔼 x, f x) = 𝔼 x, B * f x := by
  simp only [expect,Matrix.mul_smul,Matrix.mul_sum]

variable [DecidableEq H]

theorem crossed (m : Signs H) {A B : Mat H} (ha : Aᴴ = A) (hb : Bᴴ = B) :
    (𝔼 g, 𝔼 h, ∑ c, probe g h m c A * probe g h m c B) = 2 * (A*B).trace.re := by
  have e := probe_variance m (show (A+B)ᴴ = A+B by rw [conjTranspose_add,ha,hb])
  simp only [map_add,add_sq,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    expect_add_distrib,← mul_expect,probe_variance m ha,probe_variance m hb,Matrix.add_mul,
    Matrix.mul_add,trace_add,trace_mul_comm B A,Complex.add_re] at e
  linarith

theorem cross_ray (m : Signs H) {A B : Mat H} (ha : Aᴴ = A) (hb : Bᴴ = B) :
    (𝔼 g, 𝔼 h, ∑ c, probe g h m c A * (ray g h m c * B).trace.re) = 4 * (A*B).trace.re := by
  simp only [ray_trace _ _ _ _ hb,mul_add,sum_add_distrib,← Finset.sum_mul,probe_sum,
    zero_mul,zero_add,expect_add_distrib,crossed m ha hb]
  ring

omit [DecidableEq H] in
theorem tr_zero {A : Mat H} (h : Aᴴ = A) (ht : (A*A).trace.re = 0) : A = 0 := by
  rw [hs_eq h] at ht
  ext i j : 1
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp ht i (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp e j (mem_univ _))

theorem reconstruct (m : Signs H) {A : Mat H} (ha : Aᴴ = A) :
    (𝔼 g, 𝔼 h, ∑ c, probe g h m c A • ray g h m c) = (4:ℝ) • A := by
  let R := 𝔼 g, 𝔼 h, ∑ c, probe g h m c A • ray g h m c
  have hR : Rᴴ = R := by
    have herm (g h : Signs H) (c : Phase) : (ray g h m c)ᴴ = ray g h m c :=
      (ray_pos _ _ _ _).isHermitian.eq
    simp only [R,mean_adj,conjTranspose_sum,conjTranspose_smul,star_trivial,herm]
  have e (B : Mat H) (hb : Bᴴ = B) : ((R-(4:ℝ) • A) * B).trace.re = 0 := by
    simp only [R,Matrix.sub_mul,trace_sub,Complex.sub_re,mean_mul,Matrix.sum_mul,
      Matrix.smul_mul,mean_trace,trace_sum,trace_smul,Complex.re_expect,Complex.re_sum,
      Complex.real_smul,Complex.re_ofReal_mul,cross_ray m ha hb]
    ring
  apply sub_eq_zero.mp
  have h : (R-(4:ℝ) • A)ᴴ = R-(4:ℝ) • A := by simp [hR,ha]
  exact tr_zero h (e _ h)

end Werner.Spin.Detector
