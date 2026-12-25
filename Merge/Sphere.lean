import Merge.Sphere.Table
import Merge.Sphere.Site
import Merge.Lending

/-! A second, independent finite representation of W. This follows the
tensor expansion in PhaseLaw with a uniform prior and different rays
and coefficients. The first signed criterion in Goal still uses Lending.law. -/

noncomputable section
open Finset
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Sphere
open Lending (Mask pr pureVal)
variable {n : ℕ}

local instance : TopologicalSpace Seed := ⊥
local instance : DiscreteTopology Seed := ⟨rfl⟩

def mass (_ : Samples n) := ∏ _ : Fin n, weight
theorem mass_nn (z : Samples n) : 0 ≤ mass z :=
  prod_nonneg fun _ _ => weight_pos.le

theorem mass_sum (n : ℕ) : ∑ z : Samples n, mass z = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (_ : Seed) => weight)]
  simp only [weight_sum,prod_const_one]

def bobAt (s : Seed) := ray s.1 (direction s.2)

def law (n : ℕ) := Six.discrete mass mass_nn (mass_sum n)
def alice (n : ℕ) : Site (Samples n) n :=
  fun s i j => ⟨fun z => K (z s) i j, continuous_of_discreteTopology⟩
def raysB (n : ℕ) : Rays (Samples n) n :=
  fun s i => ⟨fun z => bobAt (z s) i, continuous_of_discreteTopology⟩
def bob (n : ℕ) := projector (raysB n)

theorem joint_moment (i k j l : Word n) :
    (law n).complex (tensor (alice n) i k * tensor (bob n) j l) = Wpow i j k l := by
  rw [law,Six.discrete_complex]
  simp only [tensor,ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  change (∑ z : Samples n, (mass z:ℂ) * ((∏ s, K (z s) (i s) (k s)) *
     ∏ s, Q (z s) (j s) (l s))) = _
  simp only [mass,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s t => (weight:ℂ) * (K t (i s) (k s) * Q t (j s) (l s)))]
  simp only [moment,Wpow]

theorem reproduce (M D : Op n) (hm : M.IsHermitian) :
    born M D = (law n).E (response (alice n) M * response (bob n) D) := by
  have hh : (law n).complex (evalC (alice n) M * evalC (bob n) D) =
      ∑ i, ∑ k, ∑ j, ∑ l, M i k * D j l * Wpow k l i j := by
    simp only [evalC,sum_mul]
    simp only [mul_sum,map_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,joint_moment,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  have e : reC (evalC (alice n) M * evalC (bob n) D) =
      response (alice n) M * response (bob n) D := by
    ext z
    simp only [response,reC_eval,ContinuousMap.mul_apply,Complex.mul_re,
      eval_real (alice n) M hm (fun _ _ _ _ => K_star _ _ _),zero_mul,sub_zero]
  rw [born,← hh,← e]; rfl

theorem beta (D : Op n) (z : Samples n) : response (bob n) D z = H D z := by
  simp only [response,reC_eval,evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,tensor,ContinuousMap.prod_apply]
  rfl


private theorem split_K (s : Seed) (i j : Letter) :
    K s i j = ∑ b : Bool, (coeff b:ℂ)*pr (atBit s b) i j := by
  simp only [K,Q,atBit,pick,coeff,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  push_cast
  ring

theorem expand_complex (M : Op n) (z : Samples n) :
    evalC (alice n) M z =
      ∑ f : Mask n, (amp f:ℂ) *
        (∑ i, ∑ j, M i j * ∏ s, pr (choice f z s) (j s) (i s)) := by
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    tensor,ContinuousMap.prod_apply,mul_sum]
  rw [sum_comm (f:=fun (f : Mask n) (i : Word n) =>
    ∑ j, (amp f:ℂ) * (M i j * ∏ s, pr (choice f z s) (j s) (i s)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f:=fun (f : Mask n) (j : Word n) =>
    (amp f:ℂ) * (M i j * ∏ s, pr (choice f z s) (j s) (i s)))]
  apply sum_congr rfl
  intro j _
  change M i j * (∏ s, K (z s) (j s) (i s)) = _
  simp_rw [split_K]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [prod_mul_distrib,amp,Complex.ofReal_prod,choice]
  ring

theorem expand (M : Op n) (z : Samples n) :
    response (alice n) M z = ∑ f : Mask n, amp f * X M f z := by
  simp only [response,reC_eval,expand_complex,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,X,pureVal]

theorem pair_nonnegative (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (h : n = 29) :
    0 ≤ (law n).E (response (alice n) M * response (alice n) N * |response (bob n) D|) := by
  rw [law,Six.discrete_apply]
  simp only [ContinuousMap.mul_apply,ContinuousMap.abs_apply,expand,beta,mass,← mul_sum]
  apply mul_nonneg (prod_nonneg (fun _ _ => weight_pos.le))
  apply (table_safe M N D hm hn h).trans_eq
  have row (z : Samples n) : ((∑ f, amp f * X M f z) *
      ∑ g, amp g * X N g z) * |H D z| =
      ∑ f, ∑ g, amp f * amp g * term M N D f g z := by
    simp only [sum_mul,mul_sum,term]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro g _
    ring
  simp only [row]
  simp only [table,mul_sum]
  conv_rhs =>
    rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_comm]

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]
def testMap (n : ℕ) : Op n →ₗ[ℝ] C(Samples n,ℝ) where
  toFun D := response (bob n) D
  map_add' D E := by
    ext z
    simp [response,evalC,add_smul,sum_add_distrib]
  map_smul' c D := by
    ext z
    simp only [response,reC_eval,evalC,Matrix.smul_apply,smul_assoc,← Finset.smul_sum,
      ContinuousMap.smul_apply,RingHom.id_apply,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]
    simp only [mul_smul,← Finset.smul_sum,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def answers (D : Y → POVM n B) : Bob (Samples n) Y B where
  p y b := response (bob n) ((D y).op b)
  nonneg y b := bob_nonnegative (raysB n) _ ((D y).positive b)
  norm y := response_sum _ (D y) (fun _ _ => Q_unit _)

def testSpace (n : ℕ) (A : Type) := Submodule.pi (Set.univ : Set A)
  (fun _ => LinearMap.range (testMap n))
def signedRow (M : POVM n A) : ListFn (Samples n) A := fun i => response (alice n) (M.op i)

variable [Nonempty A]

theorem row_le (h : n = 29) (M : POVM n A)
    (r : ListFn (Samples n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r := by
  change (law n).E (∑ i, response (alice n) (M.op i) * r i) ≤ (law n).E (Swap.top r)
  refine Werner.support (law n) (signedRow M) r (Swap.top r) (response_sum (alice n) M (fun _ _ => K_unit _)) (le_top r) ?_
  intro i j
  have a : r i ∈ LinearMap.range (testMap n) := hr i (Set.mem_univ _)
  have b : r j ∈ LinearMap.range (testMap n) := hr j (Set.mem_univ _)
  obtain ⟨D,hd⟩ := (LinearMap.range (testMap n)).sub_mem a b
  rw [← hd]
  exact pair_nonnegative _ _ D (M.positive i) (M.positive j) h

theorem common_row (h : n = 29) (M : POVM n A) :
    ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A, J.law r = value (law n) (signedRow M) r :=
  extend _ _ _ (row_le h M)

theorem of_pairs (h : n = 29) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  apply local_of_rows _ (law n) (answers D)
  intro g x
  rw [score_identity _ (law n) (answers D) (fun y => signedRow (M y))
    (fun x a y b => reproduce _ _ ((M x).positive a).isHermitian)]
  apply row_le h (M x) (answerScore (answers D) g x)
  intro a _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ ⟨(D y).op b, rfl⟩

/-- No restrictions on the joint POVMs within either lab. -/
theorem local_29 : AllMeasurementsLocal 29 := of_pairs rfl

end Werner.Merge.Sphere
