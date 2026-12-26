module

public import Solution.Variation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local effects and linear relations

A lab records a uniformly chosen binary measurement. A positive multiple
of each requested rank-one matrix is among the effects. The rank-one
matrices used for tomography can be included along with any other
finite list of tests.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate Matrix Kronecker
namespace Werner.Probes
open Werner.Relations

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Vec (ι : Type) := ι → ℂ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def proj (v : Vec ι) : Mat ι := vecMulVec v (star v)

theorem proj_psd (v : Vec ι) : (proj v).PosSemidef :=
  posSemidef_vecMulVec_self_star _

def eval (M : Mat ι) : Mat ι →ₗ[ℝ] ℝ where
  toFun A := (A * M).trace.re
  map_add' _ _ := by rw [Matrix.add_mul,trace_add,Complex.add_re]
  map_smul' _ _ := by rw [Matrix.smul_mul,trace_smul]; simp [Complex.real_smul]

theorem eval_def (M A : Mat ι) : eval M A = (A * M).trace.re := rfl

theorem real_trace {A B : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  rw [← Complex.conj_eq_iff_im,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    ha.eq,hb.eq,Matrix.trace_mul_comm]

theorem eval_proj (v : Vec ι) (A : Mat ι) : eval (proj v) A = (star v ⬝ᵥ A *ᵥ v).re := by
  rw [eval_def,proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem psd_of_tests {A : Mat ι} (ha : A.IsHermitian) (h : ∀ v : Vec ι, 0 ≤ eval (proj v) A) :
    A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨ha,fun v => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩
  · rw [← eval_proj]; exact h _
  · have e := real_trace ha (proj_psd v).isHermitian
    rw [proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at e
    exact e.symm

def damping (v : Vec ι) := (1 + (proj v).trace.re)⁻¹

theorem damping_pos (v : Vec ι) : 0 < damping v :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Complex.nonneg_iff.mp (proj_psd v).trace_nonneg).1)

theorem proj_square (v : Vec ι) :
    proj v * proj v = (proj v).trace.re • proj v := by
  have e : ((proj v).trace.re : ℂ) = (proj v).trace := Complex.ext rfl
    (Complex.nonneg_iff.mp (proj_psd v).trace_nonneg).2
  have b : (proj v).trace.re • proj v = (proj v).trace • proj v := by
    ext i j : 1
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,e]
  rw [b,proj,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm,vecMulVec_smul]

variable [DecidableEq ι]

theorem rest_psd (v : Vec ι) : ((1 : Mat ι) - damping v • proj v).PosSemidef := by
  let a := damping v
  have h : a * (1 + (proj v).trace.re) = 1 :=
    inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (Complex.nonneg_iff.mp (proj_psd v).trace_nonneg).1).ne'
  let P := proj v
  have he : a^2 * P.trace.re + a^2 = a := by
    unfold P
    linarith only [congrArg (fun x => a*x) h]
  have eq : (1:Mat ι) - a • P =
      (1-a • P)ᴴ * (1-a • P) + (a^2) • P := by
    have hp := (proj_psd v).isHermitian
    have ha : (a • P).IsHermitian := hp.smul (by simp [IsSelfAdjoint])
    rw [conjTranspose_sub,conjTranspose_one,ha.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,show P * P = P.trace.re • P from proj_square v,
      smul_smul,smul_smul]
    calc
      _ = (1 : Mat ι) - a • P - a • P + a • P := by abel
      _ = _ := by
        conv_lhs => rhs; rw [← he,add_smul]
        rw [← sq a]
        abel
  rw [show (1 : Mat ι) - damping v • proj v = _ from eq]
  exact (posSemidef_conjTranspose_mul_self _).add ((proj_psd v).smul (sq_nonneg a))

abbrev Out (V : Finset (Vec ι)) := ↥V × Bool

def probe (V : Finset (Vec ι)) (i : Out V) : Mat ι :=
  (V.card:ℝ)⁻¹ • (if i.2 then damping i.1.val • proj i.1.val else 1 - damping i.1.val • proj i.1.val)

theorem probe_psd (V : Finset (Vec ι)) (i : Out V) : (probe V i).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ (V.card:ℝ)⁻¹)
  split
  · exact (proj_psd _).smul (damping_pos _).le
  · exact rest_psd _

theorem probe_sum {V : Finset (Vec ι)} (hv : V.Nonempty) : ∑ i, probe V i = 1 := by
  rw [Fintype.sum_prod_type]
  have e (v : ↥V) : ∑ b, probe V (v,b) = (V.card:ℝ)⁻¹ • (1:Mat ι) := by
    simp only [Fintype.sum_bool,probe,if_true,Bool.false_eq_true,if_false,← smul_add,
      add_sub_cancel]
  simp only [e,sum_const,card_univ,Fintype.card_coe,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,mul_inv_cancel₀ (show (V.card:ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr hv).ne'),
    one_smul]

theorem probe_test {V : Finset (Vec ι)} (v : ↥V) (A : Mat ι) :
    eval (probe V (v,true)) A =
      ((V.card:ℝ)⁻¹ * damping v.val) * eval (proj v.val) A := by
  simp only [eval_def,probe,if_true,Matrix.mul_smul,trace_smul,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

theorem prob_nonneg {V : Finset (Vec ι)} {A : Mat ι} (h : ∀ i, 0 ≤ eval (probe V i) A) :
    ∀ v ∈ V, 0 ≤ eval (proj v) A := by
  intro v hv
  have p := h (⟨v,hv⟩,true)
  rw [probe_test] at p
  have hc := card_pos.mpr (show V.Nonempty from ⟨v,hv⟩)
  exact nonneg_of_mul_nonneg_right p (mul_pos (by positivity) (damping_pos _))

end Werner.Probes
