module

public import Werner.Bell
public import QuantumLib.LeanQIT.Core.Measurement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
/-! Complex-valued matrices, POVMs and a normalized shared ray law.
Only the single-site two-design moments and a product identity are inputs.
The signed representation of W^n follows by a calculation, not an axiom. -/
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Werner

abbrev Letter := Fin 8
abbrev Word (n : ℕ) := Fin n → Letter
abbrev Op (n : ℕ) := Matrix (Word n) (Word n) ℂ

open scoped Matrix MatrixOrder in
theorem psd_iff_gram {n : ℕ} {A : Op n} :
    A.PosSemidef ↔ ∃ B : Op n, A = Bᴴ * B :=
  Matrix.nonneg_iff_posSemidef.symm.trans CStarAlgebra.nonneg_iff_eq_star_mul_self

def unitEntry (i j : Letter) : ℂ := if i = j then 1 else 0
/-- Matrix entry (i,j),(k,l) of (23 I - 3 F)/1448. -/
def W (i j k l : Letter) : ℂ :=
  (23*unitEntry i k*unitEntry j l-3*unitEntry i l*unitEntry j k)/1448

def Wpow {n : ℕ} (i j k l : Word n) : ℂ := ∏ s, W (i s) (j s) (k s) (l s)

/-- Tr[(M ⊗ B) W^n] in the computational basis. -/
def born {n : ℕ} (M B : Op n) : ℝ :=
  (∑ i, ∑ k, ∑ j, ∑ l, M i k * B j l * Wpow k l i j).re

/-- QuantumLib measurements on n local registers. -/
abbrev WordPOVM (n : ℕ) (A : Type) [Fintype A] := _root_.POVM A (Word n)

variable {X Y A B Ω : Type} [TopologicalSpace Ω] {n : ℕ}
variable [Fintype A] [Fintype B]

def experiment (M : X → WordPOVM n A) (D : Y → WordPOVM n B) : Behavior X Y A B :=
  fun ⟨a,b,x,y⟩ => born ((M x).effects a) ((D y).effects b)

def reC (f : C(Ω,ℂ)) : C(Ω,ℝ) :=
  ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
def imC (f : C(Ω,ℂ)) : C(Ω,ℝ) :=
  ⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩
@[simp] theorem reC_eval (f : C(Ω,ℂ)) (z : Ω) : reC f z = (f z).re := rfl
@[simp] theorem imC_eval (f : C(Ω,ℂ)) (z : Ω) : imC f z = (f z).im := rfl

def Mean.complex (μ : Mean Ω) : C(Ω,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟨μ.E (reC f),μ.E (imC f)⟩
  map_add' f g := by
    have h1 : reC (f+g) = reC f+reC g := by ext; simp
    have h2 : imC (f+g) = imC f+imC g := by ext; simp
    apply Complex.ext <;> simp [h1,h2]
  map_smul' a f := by
    have h1 : reC (a • f) = a.re • reC f - a.im • imC f := by ext; simp [Complex.mul_re]
    have h2 : imC (a • f) = a.re • imC f + a.im • reC f := by ext; simp [Complex.mul_im]
    apply Complex.ext <;> simp [h1,h2,Complex.mul_re,Complex.mul_im]

abbrev Rays (Ω : Type) [TopologicalSpace Ω] (n : ℕ) := Fin n → Letter → C(Ω,ℂ)

def projector (v : Rays Ω n) (s : Fin n) (i k : Letter) : C(Ω,ℂ) :=
  ⟨fun z => v s i z * conj (v s k z),
    (v s i).continuous.mul (Complex.continuous_conj.comp (v s k).continuous)⟩

def kernel (v : Rays Ω n) (s : Fin n) (i k : Letter) : C(Ω,ℂ) :=
  ((26:ℂ)/181 * unitEntry i k) • (1 : C(Ω,ℂ)) -
    ((27:ℂ)/181) • projector v s i k

abbrev Site (Ω : Type) [TopologicalSpace Ω] (n : ℕ) :=
  Fin n → Letter → Letter → C(Ω,ℂ)
def tensor (H : Site Ω n) (i k : Word n) := ∏ s, H s (i s) (k s)

/-- Independent-design data, without assuming any Bell-local conclusions. -/
structure Frame (Ω : Type) [TopologicalSpace Ω] (n : ℕ) where
  μ : Mean Ω
  v : Rays Ω n
  unit : ∀ s z, ∑ i, projector v s i i z = 1
  first : ∀ s i k, μ.complex (projector v s i k) = unitEntry i k / 8
  second : ∀ s i k j l, μ.complex (projector v s i k * projector v s j l) =
    (unitEntry i k*unitEntry j l + unitEntry i l*unitEntry j k)/72
  product : ∀ i k j l : Word n, μ.complex
    (∏ s, kernel v s (i s) (k s) * projector v s (j s) (l s)) =
    ∏ s, μ.complex (kernel v s (i s) (k s) * projector v s (j s) (l s))

namespace Frame
variable (F : Frame Ω n)

theorem one_site (s : Fin n) (i k j l : Letter) :
    F.μ.complex (kernel F.v s i k * projector F.v s j l) = W i j k l := by
  rw [kernel,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,map_sub,map_smul,map_smul,
      F.first,F.second,smul_eq_mul,smul_eq_mul,W]
  ring

theorem tensor_moment (i k j l : Word n) :
    F.μ.complex (tensor (kernel F.v) i k * tensor (projector F.v) j l) = Wpow i j k l := by
  unfold tensor
  rw [← prod_mul_distrib,F.product]
  simp only [F.one_site,Wpow]

theorem trace_kernel (s : Fin n) (z : Ω) : ∑ i, kernel F.v s i i z = 1 := by
  simp only [kernel,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,unitEntry,ite_true,mul_one,sum_sub_distrib,
    ← mul_sum,F.unit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Frame

def evalC (H : Site Ω n) (M : Op n) : C(Ω,ℂ) :=
  ∑ i, ∑ k, M i k • tensor H k i

def response (H : Site Ω n) (M : Op n) : C(Ω,ℝ) := reC (evalC H M)

theorem response_sum (H : Site Ω n) (M : WordPOVM n A)
    (ht : ∀ s z, ∑ i, H s i i z = 1) (z : Ω) :
    ∑ a, response H (M.effects a) z = 1 := by
  have he : ∑ a, evalC H (M.effects a) = ∑ i : Word n, tensor H i i := by
    unfold evalC
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [← Finset.sum_smul,← Matrix.sum_apply,M.sum_eq_one,Matrix.one_apply,ite_smul,
      one_smul,zero_smul]
    simp
  have hi : (∑ i : Word n, tensor H i i) z = 1 := by
    simp only [ContinuousMap.sum_apply,tensor,ContinuousMap.prod_apply]
    rw [← Fintype.prod_sum (fun s i => H s i i z)]
    simp [ht]
  simp only [response,reC_eval,← Complex.re_sum,← ContinuousMap.sum_apply,he,hi,Complex.one_re]

theorem eval_real (H : Site Ω n) (M : Op n) (hM : M.IsHermitian)
    (hH : ∀ s i j z, conj (H s i j z) = H s j i z) (z : Ω) :
    (evalC H M z).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    tensor,ContinuousMap.prod_apply,map_sum,map_mul,map_prod,hH]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  have h : conj (M k i) = M i k := hM.apply i k
  rw [h]

theorem project_herm (v : Rays Ω n) (s : Fin n) (i j : Letter) (z : Ω) :
    conj (projector v s i j z) = projector v s j i z := by
  change conj (v s i z * conj (v s j z)) = v s j z * conj (v s i z)
  rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem kernel_herm (v : Rays Ω n) (s : Fin n) (i j : Letter) (z : Ω) :
    conj (kernel v s i j z) = kernel v s j i z := by
  simp only [kernel,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,map_sub,map_mul,map_div₀,map_ofNat,map_one,project_herm]
  by_cases h : i = j
  · subst j; simp [unitEntry]
  · simp [unitEntry,h,Ne.symm h]

theorem bob_nonnegative (v : Rays Ω n) (M : Op n) (h : M.PosSemidef) (z : Ω) :
    0 ≤ response (projector v) M z := by
  let u : Word n → ℂ := fun i => ∏ s, v s (i s) z
  have hv := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg u)).1
  have he : evalC (projector v) M z = star u ⬝ᵥ M.mulVec u := by
    simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      tensor,ContinuousMap.prod_apply,dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,
      mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    change M i k * (∏ s, v s (k s) z * conj (v s (i s) z)) =
      conj (u i) * (M i k * u k)
    rw [prod_mul_distrib]
    simp only [u,map_prod]
    ring
  rw [response,reC_eval,he]; exact hv

def bobResponse (F : Frame Ω n) (D : Y → WordPOVM n B) : Bob Ω Y B where
  p y b := response (projector F.v) ((D y).effects b)
  nonneg y b := bob_nonnegative _ _ ((D y).pos b)
  norm y := response_sum _ (D y) F.unit


def responseMap (L : Site Ω n) : Op n →ₗ[ℝ] C(Ω,ℝ) where
  toFun H := response L H
  map_add' H K := by
    ext z
    simp [response,evalC,add_smul,sum_add_distrib]
  map_smul' c H := by
    ext z
    simp only [response,reC_eval,evalC,Matrix.smul_apply,ContinuousMap.smul_apply, RingHom.id_apply, Complex.real_smul,smul_eq_mul]
    simp only [mul_smul, ← Finset.smul_sum, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem reproduce_of_moments (μ : Mean Ω) (L R : Site Ω n)
    (starL : ∀ s i k z, conj (L s i k z) = L s k i z)
    (moments : ∀ i k j l, μ.complex (tensor L i k * tensor R j l) = Wpow i j k l)
    (M D : Op n) (hm : M.IsHermitian) :
    born M D = μ.E (response L M * response R D) := by
  have hh : μ.complex (evalC L M * evalC R D) =
      ∑ i, ∑ k, ∑ j, ∑ l, M i k * D j l * Wpow k l i j := by
    simp only [evalC,sum_mul]
    simp only [mul_sum,map_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,moments,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  have e : reC (evalC L M * evalC R D) =
      response L M * response R D := by
    ext z
    simp only [response,reC_eval,ContinuousMap.mul_apply,Complex.mul_re,
      eval_real L M hm starL,zero_mul,sub_zero]
  rw [born,← hh,← e]; rfl

theorem signed_identity (F : Frame Ω n) (M D : Op n) (hM : M.IsHermitian) :
    born M D = F.μ.E (response (kernel F.v) M * response (projector F.v) D) :=
  reproduce_of_moments F.μ _ _ (kernel_herm F.v) F.tensor_moment M D hM

/-- Fully specified concrete target. This definition itself asserts no result. -/
def AllMeasurementsLocal (n : ℕ) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : X → WordPOVM n A) (D : Y → WordPOVM n B),
    InLocalHull (experiment M D)

/-- This interface singles out the remaining analytic obligation: one ordered
pair of effects against an arbitrary array of real score differences. -/
def WeightedPairs (F : Frame Ω n) : Prop :=
  ∀ {Y B : Type} [Fintype Y] [Fintype B] (D : Y → WordPOVM n B)
    (M N : Op n), M.PosSemidef → N.PosSemidef →
    ∀ g : Y → B → ℝ,
      Certified F.μ n (response (kernel F.v) M)
        |response (kernel F.v) N * (∑ y, ∑ b, g y b • (bobResponse F D).p y b)|

theorem local_W_of_weighted_pairs (F : Frame Ω n) (hn : n ≤ 231)
    (analysis : WeightedPairs F) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  let p x a := response (kernel F.v) ((M x).effects a)
  apply local_of_certificates (experiment M D) F.μ (bobResponse F D) p hn
  · exact fun x => response_sum _ (M x) F.trace_kernel
  · exact fun x a y b => signed_identity F _ _ ((M x).pos a).isHermitian
  · intro g x i j
    have he : answerScore (bobResponse F D) g x i - answerScore (bobResponse F D) g x j =
        ∑ y, ∑ b, (g (i,b,x,y) - g (j,b,x,y)) • (bobResponse F D).p y b := by
      simp only [answerScore,sub_smul,sum_sub_distrib]
    rw [he]
    exact analysis D _ _ ((M x).pos i) ((M x).pos j)
      (fun y b => g (i,b,x,y)-g (j,b,x,y))

end Werner
