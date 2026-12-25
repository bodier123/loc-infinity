module

public import Merge.TwoRays
public import Merge.PhaseMoments
public import Merge.PhasePool

@[expose] public section
/-! A finite signed representation for every tensor power of W.
The second laboratory uses ordinary product rays throughout. -/
noncomputable section
open Finset
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending
variable {n : ℕ}

def law (n : ℕ) := Six.discrete mass mass_nn (mass_sum n)
def alice (n : ℕ) : Site (Seeds n) n :=
  fun s i j => ⟨fun z => K (z s) i j, continuous_of_discreteTopology⟩
def raysB (n : ℕ) : Rays (Seeds n) n :=
  fun s i => ⟨fun z => bobAt (z s) i, continuous_of_discreteTopology⟩
def bob (n : ℕ) := projector (raysB n)

theorem joint_moment (i k j l : Word n) :
    (law n).complex (tensor (alice n) i k * tensor (bob n) j l) = Wpow i j k l := by
  rw [law,Six.discrete_complex]
  simp only [tensor,ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  exact iid_moment weight K Q moment i k j l

theorem reproduce (M D : Op n) (hm : M.IsHermitian) :
    born M D = (law n).E (response (alice n) M * response (bob n) D) :=
  reproduce_of_moments (law n) (alice n) (bob n) (fun _ _ _ _ => K_star _ _ _) joint_moment M D hm

theorem beta (D : Op n) (z : Seeds n) : response (bob n) D z = H D z := by
  simp only [response,reC_eval,evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,tensor,ContinuousMap.prod_apply]
  rfl

theorem expand_complex (M : Op n) (z : Seeds n) :
    evalC (alice n) M z =
      ∑ f : Mask n, (factor f:ℂ) *
        (∑ i, ∑ j, M i j * ∏ s, pr (selectRay f z s) (j s) (i s)) :=
  expand_two (alice n) M z coef (fun s => rayAt (z s)) (by intros; rfl)

theorem expand (M : Op n) (z : Seeds n) :
    response (alice n) M z = ∑ f : Mask n, factor f * X M f z := by
  simp only [response,reC_eval,expand_complex,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,X,pureVal]

theorem pair_eq (M N D : Op n) :
    (law n).E (response (alice n) M * response (alice n) N * |response (bob n) D|) =
      ∑ f, ∑ g, factor f * factor g * table M N D f g := by
  rw [law,Six.discrete_apply]
  simp only [ContinuousMap.mul_apply,ContinuousMap.abs_apply,expand,beta,table,integrand]
  have e (z : Seeds n) : mass z * (((∑ f, factor f * X M f z) *
      ∑ g, factor g * X N g z) * |H D z|) =
      ∑ f, ∑ g, factor f * factor g * (mass z * (X M f z * X N g z * |H D z|)) := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro g _
    ring
  simp only [e]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_comm]

theorem pair_nonneg (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (budget : 30*n ≤ 161) :
    0 ≤ (law n).E (response (alice n) M * response (alice n) N * |response (bob n) D|) :=
  (pair_eq M N D).symm ▸ table_bound M N D hm hn budget

end Werner.Merge.Lending
