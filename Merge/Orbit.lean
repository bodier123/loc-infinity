module

public import Merge.Frame
public import Dichotomy.Matrix

@[expose] public section
/-! Pair averages of arbitrary matrix tests on the six rays. -/
noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder Matrix
namespace Werner.Merge.Six

def P (z : Seed) : Op 1 := fun i j => entry z (i 0) (j 0)
def scoreAt (M : Op 1) (z : Seed) := (M * P z).trace.re

theorem eval_proj (M : Op 1) (z : Seed) :
    evalC (projector rays) M z = (M * P z).trace := by
  simp only [evalC,tensor,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    Fintype.prod_unique,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rfl

theorem signed_formula (M : Op 1) (z : Seed) :
    response (kernel rays) M z = (26*M.trace.re-27*scoreAt M z)/181 := by
  have key (i j : Word 1) : kernel rays default (i default) (j default) z =
      (26:ℂ)/181 * (1 : Op 1) i j - (27:ℂ)/181 * P z i j := by
    have ee : i 0 = j 0 ↔ i = j := by
      constructor
      · intro h; funext s; rwa [Subsingleton.elim s (0:Fin 1)]
      · exact fun e => congrFun e _
    change (26:ℂ)/181 * unitEntry (i 0) (j 0) * 1 - (27:ℂ)/181 * entry z (i 0) (j 0) = _
    simp only [mul_one,unitEntry,ee,Matrix.one_apply,P]
  have t : evalC (kernel rays) M z =
      (26:ℂ)/181 * M.trace - (27:ℂ)/181 * (M * P z).trace := by
    simp only [evalC,tensor,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      Fintype.prod_unique,smul_eq_mul,key]
    have e : M.trace = (M * 1).trace := by rw [Matrix.mul_one]
    rw [e]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [response,reC_eval,t,scoreAt]
  norm_num [Complex.mul_re]
  ring

theorem positive (M : Op 1) (hM : M.PosSemidef) (z : Seed) : 0 ≤ scoreAt M z := by
  rw [scoreAt,← eval_proj]
  exact bob_nonnegative _ _ hM _

theorem P_star (z : Seed) : (P z)ᴴ = P z := by
  ext i j
  simp only [P,Matrix.conjTranspose_apply,Complex.star_def,entry,map_mul,
    starRingEnd_self_apply,mul_comm]

theorem P_mul (z w : Seed) (i j : Word 1) : (P z * P w) i j =
    (ray z (i 0) * conj (ray w (j 0))) * (∑ a, ray w a * conj (ray z a)) := by
  rw [Matrix.mul_apply,mul_sum]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Letter)
  intro k
  change entry z (i 0) (k 0) * entry w (k 0) (j 0) =
    ray z (i 0) * conj (ray w (j 0)) * (ray w (k 0) * conj (ray z (k 0)))
  unfold entry
  ring

theorem P_idem (z : Seed) : P z * P z = P z := by
  ext i j
  rw [P_mul]
  change entry z (i 0) (j 0) * (∑ a, entry z a a) = _
  rw [unit,mul_one]; rfl

theorem pair_le (M : Op 1) (hM : M.PosSemidef) (c : Cell) (k : Axis) :
    scoreAt M (c,k,true) + scoreAt M (c,k,false) ≤ M.trace.re := by
  let A := P (c,k,true)
  let B := P (c,k,false)
  have ba : B * A = 0 := by
    ext i j
    unfold B A
    rw [P_mul,orthogonal,mul_zero]
    rfl
  have ab : A * B = 0 := by
    have e := congrArg Matrix.conjTranspose ba
    rw [conjTranspose_mul,conjTranspose_zero] at e
    simpa only [A,B,P_star] using e
  have proj : (1-A-B).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1-A-B)
    rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,
       show Aᴴ=A from P_star _,show Bᴴ=B from P_star _] at h
    have e : (1-A-B)*(1-A-B) = 1-A-B := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
        show A*A=A from P_idem _,show B*B=B from P_idem _,ba,ab]
      abel
    rwa [e] at h
  have t := Dichotomy.Mat.pay_pos hM proj
  simp only [Dichotomy.Mat.pay,Dichotomy.Mat.tr,Matrix.mul_sub,Matrix.mul_one,trace_sub,
    Complex.sub_re,A,B] at t
  unfold scoreAt
  linarith

theorem pair_same (M : Op 1) (c : Cell) (k : Axis) :
    scoreAt M (c,k,true) + scoreAt M (c,k,false) =
    scoreAt M (c,0,true) + scoreAt M (c,0,false) := by
  have e : P (c,k,true) + P (c,k,false) = P (c,0,true) + P (c,0,false) :=
    Matrix.ext fun _ _ => opposite _ _ _ _
  simp only [scoreAt,← Complex.add_re,← trace_add,← Matrix.mul_add,e]

theorem balanced (M : Op 1) (c : Cell) :
    ∑ k : Axis, (scoreAt M (c,k,true) - scoreAt M (c,k,false)) = 0 := by
  have e : ∑ k : Axis, (P (c,k,true) - P (c,k,false)) = 0 := by
    ext i j
    rw [Matrix.sum_apply]
    exact zero_diffs c (i 0) (j 0)
  simp only [scoreAt,← Complex.sub_re,← Complex.re_sum,← trace_sub,
    ← Matrix.mul_sub,← Matrix.trace_sum,← Finset.mul_sum,e,mul_zero,trace_zero,Complex.zero_re]

end Werner.Merge.Six
