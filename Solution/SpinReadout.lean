module

public import Solution.SpinRows
public import Solution.SpinState
import Mathlib.Tactic.FieldSimp

/-!
# Applying the corrected rows to matrices

Here K is the signed readout and Q is Bob's density matrix. The
correction changes no averages tested against Q, entry by entry.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Kronecker Matrix
namespace Werner.Spin

def K (u : Label) := (1/4:ℝ) • ((1:Mat Lab) + (21/20:ℝ) • obs (dir u))
def Q (u : Label) := (1/4:ℝ) • ((1:Mat Lab) + obs (dir u))

theorem K_herm (u : Label) : (K u)ᴴ = K u := by simp [K,obs_herm]

theorem K_trace (u : Label) : (K u).trace = 1 := by
  simp [K,obs_trace,Complex.real_smul,Lab,Bit]

theorem Q_trace (u : Label) : (Q u).trace = 1 := by
  simp [Q,obs_trace,Complex.real_smul,Lab,Bit]

theorem Q_pos (u : Label) : (Q u).PosSemidef := by
  have p := (posSemidef_conjTranspose_mul_self (1+obs (dir u))).smul
    (show (0:ℝ) ≤ 1/8 by norm_num)
  rw [conjTranspose_add,conjTranspose_one,obs_herm,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one,obs_sq,dir_sq,one_smul] at p
  convert p using 1
  ext i j : 1
  simp only [Q,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

def read (R : Mat Lab) (u : Label) := (R * K u).trace.re
def weight (R : Mat Lab) := R.trace.re / 4

theorem read_add (R S : Mat Lab) (u : Label) :
    read (R+S) u = read R u + read S u := by simp [read,Matrix.add_mul]

theorem read_one (u : Label) : read 1 u = 1 := by simp [read,K_trace]

theorem read_eval (R : Mat Lab) (u : Label) :
    read R u = weight R + 21/80 * dot (vec R) (dir u) := by
  have e : (R * obs (dir u)).trace.re = dot (vec R) (dir u) := by
    simp only [obs,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.real_smul,
      Complex.re_sum,Complex.re_ofReal_mul,dot,vec]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [read,weight,K,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,trace_smul,
    trace_add,Complex.real_smul,Complex.re_ofReal_mul,Complex.add_re,e]
  ring

def normalizedPole {R : Mat Lab} (h : R.PosSemidef) : Pole where
  x := vec (R.trace.re⁻¹ • R)
  unit := by
    obtain ⟨a,b⟩ := Complex.nonneg_iff.mp h.trace_nonneg
    by_cases c : R.trace.re = 0
    · simp [c,vec]
    · refine vec_bound (h.smul (inv_nonneg.mpr a)) ?_
      rw [trace_smul,Complex.real_smul,Complex.ofReal_inv]
      have d : (R.trace.re:ℂ) = R.trace := Complex.ext rfl b
      rw [← d,Complex.ofReal_re,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr c)]

theorem weight_nonneg {R : Mat Lab} (h : R.PosSemidef) : 0 ≤ weight R :=
  div_nonneg (Complex.nonneg_iff.mp h.trace_nonneg).1 (by norm_num)

theorem pole_read {R : Mat Lab} (h : R.PosSemidef) (u : Label) :
    weight R * (1 + 21/20 * (normalizedPole h).atLabel u) = read R u := by
  by_cases c : R.trace.re = 0
  · have d := (Complex.nonneg_iff.mp h.trace_nonneg).2
    have e := h.trace_eq_zero_iff.mp (Complex.ext c d.symm)
    simp [e,weight,read]
  · rw [read_eval]
    have e : (normalizedPole h).atLabel u = R.trace.re⁻¹ * dot (vec R) (dir u) := by
      simp only [normalizedPole,Pole.atLabel,dot,vec,Matrix.smul_mul,trace_smul,
        Complex.real_smul,Complex.re_ofReal_mul,Finset.mul_sum,mul_assoc]
    rw [e,weight]
    field_simp
    ring

variable {A : Type} [Fintype A] {R : A → Mat Lab}
  (h : ∀ a, (R a).PosSemidef) (n : ∑ a, R a = 1)

theorem read_sum (R : A → Mat Lab) (u : Label) :
    ∑ a, read (R a) u = read (∑ a, R a) u := by
  simp only [read,Matrix.sum_mul,trace_sum,Complex.re_sum]

include n in
theorem weight_sum : ∑ a, weight (R a) = 1 := by
  simp [weight,← sum_div,← Complex.re_sum,← trace_sum,n,Lab,Bit]

def menu : Menu A where
  w a := weight (R a)
  p a := normalizedPole (h a)
  pos a := weight_nonneg (h a)
  total := weight_sum n
  mean u := by
    have e : ∑ a, weight (R a) * (1 + 21/20 * (normalizedPole (h a)).atLabel u) = 1 := by
      simp only [pole_read,read_sum,n,read_one]
    simp only [mul_add,mul_one,mul_left_comm (weight _) (21/20),sum_add_distrib,
      ← Finset.mul_sum,weight_sum n] at e
    linarith

theorem original_read (a : A) (u : Label) : (menu h n).original a u = read (R a) u :=
  pole_read (h a) u

theorem row_mass (a : A) : ∑ u, (menu h n).row a u = ∑ u, read (R a) u := by
  simpa only [mul_one,original_read] using (menu h n).no_change a (fun _ => 1)
    (fun p => by simp [Pole.fix_sum])

theorem row_moment (a : A) (i : Axis) :
    ∑ u, (menu h n).row a u * dir u i = ∑ u, read (R a) u * dir u i := by
  simpa only [original_read] using (menu h n).no_change a (fun u => dir u i)
    (fun p => p.fix_dir i)

theorem readout (a : A) : ∑ u, (menu h n).row a u • Q u = ∑ u, read (R a) u • Q u := by
  have e (w : Label → ℝ) : ∑ u, w u • Q u =
      (1/4:ℝ) • ((∑ u, w u) • (1:Mat Lab) + ∑ i, (∑ u, w u * dir u i) • G i) := by
    simp only [Q,smul_comm (w _) (1/4:ℝ),← Finset.smul_sum,obs,smul_add,sum_add_distrib]
    congr 2
    · rw [sum_smul]
    · simp only [Finset.smul_sum,smul_smul,sum_smul]
      rw [sum_comm]
  rw [e,e,row_mass h n]
  simp only [row_moment h n]

theorem obs_sum : ∑ u, obs (dir u) = 0 := by
  unfold obs
  rw [sum_comm]
  simp only [← sum_smul,dir_sum,zero_smul,sum_const_zero]

theorem sum_k {T : Type} [Fintype T] (f : T → Mat Lab) (B : Mat Lab) :
    (∑ t, f t) ⊗ₖ B = ∑ t, f t ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]

theorem k_sum {T : Type} [Fintype T] (A : Mat Lab) (g : T → Mat Lab) :
    A ⊗ₖ (∑ t, g t) = ∑ t, A ⊗ₖ g t := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]

theorem obs_cross : (∑ u, obs (dir u) ⊗ₖ obs (dir u)) = (16/5:ℝ) • score := by
  simp only [obs,sum_k,k_sum,smul_kronecker,kronecker_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  unfold score pair
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [← sum_smul,dir_pair,ite_smul]

theorem signed_decomposition :
    (1/16:ℝ) • ∑ u, K u ⊗ₖ Q u = state (21/100) := by
  simp only [K,Q,smul_kronecker,kronecker_smul,add_kronecker,kronecker_add,one_kronecker_one,
    ← Finset.smul_sum,sum_add_distrib,← sum_k,← k_sum,obs_sum,obs_cross]
  simp only [zero_kronecker,kronecker_zero,add_zero,zero_add,smul_zero,sum_const,card_univ,
    Label,Fintype.card_fin]
  ext i j : 1
  simp only [state,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,nsmul_eq_mul (α:=ℂ),Nat.cast_ofNat]
  ring

end Werner.Spin
