module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Five spin directions on a pair of qubits
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder Kronecker Matrix
namespace Werner.Spin

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Bit := Fin 2
abbrev Lab := Bit × Bit
abbrev Axis := Fin 5
abbrev Joint := Lab × Lab

def X : Mat Bit := !![0,1;1,0]
def Y : Mat Bit := !![0,-Complex.I;Complex.I,0]
def Z : Mat Bit := !![1,0;0,-1]

def G : Axis → Mat Lab := ![X ⊗ₖ (1 : Mat Bit), Z ⊗ₖ (1 : Mat Bit),
  Y ⊗ₖ X, Y ⊗ₖ Y, Y ⊗ₖ Z]

private theorem pauli :
    Xᴴ = X ∧ Yᴴ = Y ∧ Zᴴ = Z ∧ X.trace = 0 ∧ Y.trace = 0 ∧ Z.trace = 0 ∧
    X*X = 1 ∧ Y*Y = 1 ∧ Z*Z = 1 ∧
    X*Y = Complex.I • Z ∧ Y*Z = Complex.I • X ∧ Z*X = Complex.I • Y ∧
    Y*X = (-Complex.I) • Z ∧ Z*Y = (-Complex.I) • X ∧ X*Z = (-Complex.I) • Y := by
  simp only [X,Y,Z]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_4 => simp only [trace,Bit,Fin.sum_univ_two,diag_apply]; simp
  case refine_5 => simp only [trace,Bit,Fin.sum_univ_two,diag_apply]; simp
  case refine_6 => simp only [trace,Bit,Fin.sum_univ_two,diag_apply]; simp
  all_goals
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Bit,Fin.sum_univ_two,Complex.I_mul_I]

theorem herm (i : Axis) : (G i)ᴴ = G i := by
  obtain ⟨a,b,c,_⟩ := pauli
  fin_cases i <;> simp [G,conjTranspose_kronecker,a,b,c]

theorem traceless (i : Axis) : (G i).trace = 0 := by
  obtain ⟨_,_,_,a,b,c,_⟩ := pauli
  fin_cases i <;> simp [G,trace_kronecker,a,b,c]

theorem invol (i : Axis) : G i * G i = 1 := by
  obtain ⟨_,_,_,_,_,_,a,b,c,_⟩ := pauli
  fin_cases i <;> simp [G,← mul_kronecker_mul,a,b,c]

theorem neg_left {A B : Type} (R : Mat A) (S : Mat B) :
    (-R) ⊗ₖ S = -(R ⊗ₖ S) := by
  ext i j : 1
  simp

theorem neg_right {A B : Type} (R : Mat A) (S : Mat B) :
    R ⊗ₖ (-S) = -(R ⊗ₖ S) := by
  ext i j : 1
  simp

set_option maxHeartbeats 650000 in
theorem anticomm {i j : Axis} (h : i ≠ j) : G i * G j = -(G j * G i) := by
  obtain ⟨_,_,_,_,_,_,_,yy,_,a,b,c,d,e,f⟩ := pauli
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | simp [G,← mul_kronecker_mul,a,b,c,d,e,f,yy,neg_left,neg_right,smul_kronecker,kronecker_smul]

theorem orthogonal (i j : Axis) :
    (G i * G j).trace = if i = j then 4 else 0 := by
  split
  next h => subst j; simp [invol,trace_one,Lab,Bit]
  next h =>
    have e : (G i * G j).trace = -(G i * G j).trace := by
      conv => lhs; rw [anticomm h,trace_neg,trace_mul_comm]
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    simp only [Complex.neg_re,Complex.neg_im] at er ei
    apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

theorem volume : G 0 * G 1 * G 2 * G 3 * G 4 = 1 := by
  obtain ⟨_,_,_,_,_,_,_,yy,zz,a,_,_,_,_,f⟩ := pauli
  simp [G,← mul_kronecker_mul,f,a,neg_left,yy,zz,smul_kronecker,
    kronecker_smul,smul_smul,Complex.I_mul_I]

def obs (v : Axis → ℝ) : Mat Lab := ∑ i, v i • G i

theorem obs_herm (v : Axis → ℝ) : (obs v)ᴴ = obs v := by
  simp [obs,conjTranspose_sum,herm]

theorem obs_trace (v : Axis → ℝ) : (obs v).trace = 0 := by
  simp [obs,trace_sum,traceless]

theorem obs_pair (v : Axis → ℝ) (i : Axis) :
    obs v * G i + G i * obs v = (v i) • 1 + (v i) • 1 := by
  simp only [obs,Matrix.sum_mul,Matrix.mul_sum,← sum_add_distrib,
    Matrix.smul_mul,Matrix.mul_smul]
  rw [sum_eq_single i]
  · simp [invol]
  · intro j _ h
    rw [anticomm h,smul_neg,neg_add_cancel]
  · simp

theorem obs_sq (v : Axis → ℝ) : obs v * obs v = (∑ i, v i ^ 2) • 1 := by
  suffices obs v * obs v + obs v * obs v = (∑ i, v i ^ 2) • (1:Mat Lab) +
      (∑ i, v i ^ 2) • (1:Mat Lab) by
    ext i j : 1
    have e := congrArg (fun m : Mat Lab => m i j) this
    simp only [Matrix.add_apply] at e
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rwa [two_mul,two_mul]
  calc
    _ = (∑ i, v i • (obs v * G i + G i * obs v)) := by
      simp only [smul_add,sum_add_distrib]
      congr 1
      · simp only [← Matrix.mul_smul,← Matrix.mul_sum]
        rfl
      · simp only [← Matrix.smul_mul,← Matrix.sum_mul]
        rfl
    _ = _ := by simp only [obs_pair,smul_add,smul_smul,← sq,sum_add_distrib,sum_smul]

def J : Mat Lab := (1 : Mat Bit) ⊗ₖ Y

theorem J_herm : Jᴴ = J := by
  simp only [J,conjTranspose_kronecker,conjTranspose_one,pauli.2.1]

theorem J_sq : J * J = 1 := by
  obtain ⟨_,_,_,_,_,_,_,yy,_⟩ := pauli
  simp [J,← mul_kronecker_mul,yy]

theorem twist (i : Axis) : J * G i * J = (G i)ᵀ := by
  have h : Xᵀ = X ∧ Yᵀ = -Y ∧ Zᵀ = Z := by
    refine ⟨?_,?_,?_⟩ <;> ext a b : 1 <;> fin_cases a <;> fin_cases b <;> simp [X,Y,Z]
  have tr (A B : Mat Bit) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
  obtain ⟨_,_,_,_,_,_,_,yy,_,a,b,_,d,e,_⟩ := pauli
  have yx : Y * X * Y = -X := by
    rw [d,Matrix.smul_mul,e,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_smul,one_smul]
  have yz : Y * Z * Y = -Z := by
    rw [b,Matrix.smul_mul,a,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  fin_cases i <;> simp [J,G,← mul_kronecker_mul,tr,h.1,h.2.1,h.2.2,yx,yz,yy,
    neg_left,neg_right]

end Werner.Spin
