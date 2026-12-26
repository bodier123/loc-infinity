module

public import Solution.SpinTensor

/-!
# Correlated perturbations of spin measurements

A local perturbation is a tuple of Hermitian matrices. Only the sum of
the whole measurement needs to be normalized. Positivity of the hidden
response only needs a one-sided estimate on sixteen linear tests.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Spin
open Exclusion (box)

structure Perturb (B : Type) [Fintype B] where
  R : B → Mat Lab
  D : B → Mat Lab
  pos : ∀ b, (R b).PosSemidef
  total : ∑ b, R b = 1
  herm : ∀ b, (D b)ᴴ = D b
  lower : ∀ b u, -(weight (R b) / 100) ≤ read (D b) u

variable {B : Type} [Fintype B]

namespace Perturb
variable (P : Perturb B)

def eff (b : B) := P.R b + P.D b

theorem eff_adj (b : B) : (P.eff b)ᴴ = P.eff b := by
  rw [eff,conjTranspose_add,(P.pos b).isHermitian.eq,P.herm]

def ans (b : B) (u : Label) := (menu P.pos P.total).row b u + read (P.D b) u

theorem ans_pos (b : B) (u : Label) : 0 ≤ P.ans b u := by
  have h : weight (P.R b) / 100 ≤ (menu P.pos P.total).row b u :=
    (menu P.pos P.total).row_pos b u
  exact neg_le_iff_add_nonneg'.mp ((neg_le_neg h).trans (P.lower b u))

theorem ans_total (u : Label) : ∑ b, P.ans b u = ∑ b, read (P.eff b) u := by
  simp only [ans,eff,read_add,sum_add_distrib,Menu.row_sum,read_sum,P.total,read_one]

theorem ans_moment (b : B) :
    ∑ u, P.ans b u • Q u = ∑ u, read (P.eff b) u • Q u := by
  simp only [ans,eff,read_add,add_smul,sum_add_distrib,readout P.pos P.total]

end Perturb

variable {I A Ω : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype Ω]

structure Response (M : A → Mat (Reg I)) where
  prob : A → Hidden I → ℝ
  pos : ∀ a u, 0 ≤ prob a u
  total : ∀ u, ∑ a, prob a u = signed u (∑ a, M a)
  moment : ∀ a, moments (prob a) = target (M a)

namespace Response

def products (P : I → Perturb B) :
    Response (fun b : I → B => box (fun i => (P i).eff (b i))) where
  prob b u := ∏ i, (P i).ans (b i) (u i)
  pos b u := prod_nonneg fun i _ => (P i).ans_pos (b i) (u i)
  total u := by
    rw [map_sum,← Fintype.prod_sum (κ:=fun _ : I => B) (fun i b => (P i).ans b (u i))]
    simp only [Perturb.ans_total,Fintype.prod_sum]
    exact sum_congr rfl fun b _ =>
      (signed_box _ (fun i => (P i).eff_adj (b i)) u).symm
  moment b := by
    rw [target_box _ (fun i => (P i).eff_adj (b i)),moments_prod (fun i => (P i).ans (b i))]
    simp only [Perturb.ans_moment]

def mix {M : Ω → A → Mat (Reg I)} (w : Ω → ℝ) (pos : ∀ v, 0 ≤ w v)
    (p : ∀ v, Response (M v)) :
    Response (fun a => ∑ v, w v • M v a) where
  prob a := ∑ v, w v • (p v).prob a
  pos a u := by
    rw [Finset.sum_apply]
    exact sum_nonneg fun v _ => mul_nonneg (pos v) ((p v).pos a u)
  total u := by
    simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul]
    rw [sum_comm, sum_comm (f:= fun a v => w v * signed u (M v a))]
    simp only [← Finset.mul_sum,Response.total,map_sum]
  moment a := by simp only [map_sum,map_smul,Response.moment]

def process {M : B → Mat (Reg I)} (p : Response M)
    (g : B → A → ℝ) (pos : ∀ b a, 0 ≤ g b a) (norm : ∀ b, ∑ a, g b a = 1) :
    Response (fun a => ∑ b, g b a • M b) where
  prob a := ∑ b, g b a • p.prob b
  pos a u := by
    rw [Finset.sum_apply]
    exact sum_nonneg fun b _ => mul_nonneg (pos b a) (p.pos b u)
  total u := by
    rw [sum_comm (f:= fun a b => g b a • M b)]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_smul,norm,one_smul]
    rw [sum_comm]
    simp only [← Finset.sum_mul,norm,one_mul,p.total]
  moment a := by simp only [map_sum,map_smul,p.moment]

end Response

/-- Each setting may use its own expansion and its own answer map. Neither
the individual products nor their factors need to be POVMs. -/
def correlated (P : Ω → I → Perturb B) (w : Ω → ℝ) (g : Ω → (I → B) → A → ℝ) (a : A) :=
  ∑ v, w v • ∑ b, g v b a • box (fun i => (P v i).eff (b i))

def correlated_response (P : Ω → I → Perturb B) (w : Ω → ℝ) (g : Ω → (I → B) → A → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hg : ∀ v b a, 0 ≤ g v b a) (hn : ∀ v b, ∑ a, g v b a = 1) :
    Response (correlated P w g) :=
  Response.mix w hw fun v => (Response.products (P v)).process (g v) (hg v) (hn v)

end Werner.Spin
