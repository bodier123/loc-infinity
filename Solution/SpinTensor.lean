module

public import Solution.SpinReadout
public import Solution.Products

/-!
# The sign mixture at arbitrary lengths

The signed formula factors on products of Hermitian matrices. For a
joint effect, it gives all the moments that a positive row must match.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate Kronecker Matrix
namespace Werner.Spin
open Exclusion (box box_mul copies box_psd)

abbrev Reg (I : Type) := I → Lab
abbrev Hidden (I : Type) := I → Label

variable {I : Type} [Fintype I] [DecidableEq I]

theorem tr_box (R : I → Mat Lab) : (box R).trace = ∏ i, (R i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,box,Fintype.prod_sum]

omit [DecidableEq I] in
theorem adj_box (R : I → Mat Lab) (h : ∀ i, (R i)ᴴ = R i) :
    (box R)ᴴ = box R := by
  ext i j : 1
  simp only [conjTranspose_apply,box,star_prod]
  exact prod_congr rfl fun s _ => congrArg (fun X : Mat Lab => X (i s) (j s)) (h s)

theorem Qbox_trace (u : Hidden I) : (box (Q ∘ u)).trace = 1 := by simp [tr_box,Q_trace]

omit [DecidableEq I] in
theorem Qbox_pos (u : Hidden I) : (box (Q ∘ u)).PosSemidef :=
  box_psd fun i => Q_pos (u i)

theorem Kbox_trace (u : Hidden I) : (box (K ∘ u)).trace = 1 := by simp [tr_box,K_trace]

omit [DecidableEq I] in
theorem Kbox_adj (u : Hidden I) : (box (K ∘ u))ᴴ = box (K ∘ u) :=
  adj_box _ (fun i => K_herm (u i))

theorem trace_real {H : Type} [Fintype H] {A B : Mat H}
    (a : Aᴴ = A) (b : Bᴴ = B) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  have e := trace_conjTranspose (A * B)
  rw [conjTranspose_mul,b,a,trace_mul_comm] at e
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp e.symm).symm

def signed (u : Hidden I) : Mat (Reg I) →ₗ[ℝ] ℝ where
  toFun M := (M * box (K ∘ u)).trace.re
  map_add' M N := by simp [Matrix.add_mul]
  map_smul' c M := by simp [Complex.real_smul]

theorem signed_one (u : Hidden I) : signed u 1 = 1 := by
  change ((1:Mat (Reg I)) * box (K ∘ u)).trace.re = _
  rw [Matrix.one_mul,Kbox_trace,Complex.one_re]

theorem signed_box (R : I → Mat Lab) (h : ∀ i, (R i)ᴴ = R i) (u : Hidden I) :
    signed u (box R) = ∏ i, read (R i) (u i) := by
  change (box R * box (K ∘ u)).trace.re = _
  apply Complex.ofReal_injective
  rw [trace_real (adj_box R h) (Kbox_adj u),box_mul,tr_box,Complex.ofReal_prod]
  exact prod_congr rfl fun s _ => (trace_real (h s) (K_herm (u s))).symm

def prior (I : Type) [Fintype I] : ℝ := ∏ _i : I, (1/16:ℝ)

theorem prior_sum (I : Type) [Fintype I] [DecidableEq I] :
    ∑ _u : Hidden I, prior I = 1 := by
  have e := Fintype.prod_sum (κ := fun _ : I => Label) (fun _ _ => (1/16:ℝ))
  rw [show (∑ _ : Label, (1/16:ℝ)) = 1 by simp [Label]] at e
  exact e.symm.trans (by simp)

theorem decomposition (I : Type) [Fintype I] [DecidableEq I] :
    copies I (state (21/100)) = prior I • ∑ u : Hidden I, box (K ∘ u) ⊗ₖ box (Q ∘ u) := by
  rw [← signed_decomposition]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [copies,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,kronecker_apply,
    prod_mul_distrib,Fintype.prod_sum,box,Function.comp_apply,prior,Complex.ofReal_prod]

def moments : (Hidden I → ℝ) →ₗ[ℝ] Mat (Reg I) where
  toFun p := ∑ u, p u • box (Q ∘ u)
  map_add' p q := by simp [add_smul,sum_add_distrib]
  map_smul' c p := by simp [Finset.smul_sum,smul_smul]

theorem moments_prod (p : I → Label → ℝ) :
    moments (fun u : Hidden I => ∏ i, p i (u i)) =
      box (fun i => ∑ v, p i v • Q v) := by
  ext i j : 1
  simp only [moments,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_prod,box,Function.comp_apply,Fintype.prod_sum,
    prod_mul_distrib]

def target : Mat (Reg I) →ₗ[ℝ] Mat (Reg I) :=
  moments.comp (LinearMap.pi fun u => signed u)

theorem target_eq (M : Mat (Reg I)) : target M = moments (fun u => signed u M) := rfl

theorem target_box (R : I → Mat Lab) (h : ∀ i, (R i)ᴴ = R i) :
    target (box R) = box (fun i => ∑ v, read (R i) v • Q v) := by
  simp only [target_eq,signed_box R h]
  exact moments_prod fun i v => read (R i) v

theorem moment_test (p : Hidden I → ℝ) (D : Mat (Reg I)) :
    (D * moments p).trace.re = ∑ u, p u * (D * box (Q ∘ u)).trace.re := by
  simp only [moments,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul]

theorem simulate {M : Mat (Reg I)} (hm : Mᴴ = M) {p : Hidden I → ℝ}
    (e : moments p = target M) (D : Mat (Reg I)) :
    ((M ⊗ₖ D) * copies I (state (21/100))).trace.re =
      prior I * ∑ u, p u * (D * box (Q ∘ u)).trace.re := by
  rw [← moment_test,e,target_eq,moment_test,decomposition]
  simp only [Matrix.mul_smul,Matrix.mul_sum,trace_smul,trace_sum,← mul_kronecker_mul,
    trace_kronecker,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  change _ = (M * box (K ∘ u)).trace.re * _
  rw [← Complex.re_ofReal_mul,trace_real hm (Kbox_adj u)]

end Werner.Spin
