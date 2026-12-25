module

public import Merge.Sphere.Table
public import Merge.Sphere.Site
public import Merge.Lending

@[expose] public section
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
  exact iid_moment (fun _ => weight) K Q moment i k j l

theorem reproduce (M D : Op n) (hm : M.IsHermitian) :
    born M D = (law n).E (response (alice n) M * response (bob n) D) :=
  reproduce_of_moments (law n) (alice n) (bob n) (fun _ _ _ _ => K_star _ _ _) joint_moment M D hm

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
        (∑ i, ∑ j, M i j * ∏ s, pr (choice f z s) (j s) (i s)) :=
  expand_two (alice n) M z coeff (fun s => atBit (z s)) (fun s i j => split_K (z s) i j)

theorem expand (M : Op n) (z : Samples n) :
    response (alice n) M z = ∑ f : Mask n, amp f * X M f z := by
  simp only [response,reC_eval,expand_complex,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,X,pureVal]

theorem pair_margin (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (h : n ≤ 30) :
    1/400 * (law n).E (|response (alice n) M * response (alice n) N| * |response (bob n) D|) ≤
      (law n).E (response (alice n) M * response (alice n) N * |response (bob n) D|) := by
  let p (z : Samples n) :=
    ((∑ f, amp f * X M f z) * ∑ g, amp g * X N g z) * |H D z|
  have row (z : Samples n) : p z = ∑ f, ∑ g, amp f * amp g * term M N D f g z := by
    simp only [p,sum_mul,mul_sum,term]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro g _
    ring
  have t := sum_margin amp (term M N D) (term_nn _ _ _ hm hn) p row
    (by norm_num : (0:ℝ) ≤ 1/400) (table_margin M N D hm hn h)
  rw [law,Six.discrete_apply,Six.discrete_apply]
  simp only [ContinuousMap.mul_apply,ContinuousMap.abs_apply,expand,beta,mass,← mul_sum]
  rw [mul_left_comm]
  simp only [p,abs_mul,abs_abs] at t ⊢
  exact mul_le_mul_of_nonneg_left t (prod_nonneg (fun _ _ => weight_pos.le))

theorem pair_nonnegative (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (h : n ≤ 30) :
    0 ≤ (law n).E (response (alice n) M * response (alice n) N * |response (bob n) D|) :=
  le_trans (mul_nonneg (by norm_num) ((law n).nonneg _ fun _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _))) (pair_margin M N D hm hn h)

variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]
def testMap (n : ℕ) : Op n →ₗ[ℝ] C(Samples n,ℝ) := responseMap (bob n)

def answers (D : Y → WordPOVM n B) : Bob (Samples n) Y B where
  p y b := response (bob n) ((D y).effects b)
  nonneg y b := bob_nonnegative (raysB n) _ ((D y).pos b)
  norm y := response_sum _ (D y) (fun _ _ => Q_unit _)

def testSpace (n : ℕ) (A : Type) := matrixTests (testMap n) A
def signedRow (M : WordPOVM n A) : ListFn (Samples n) A := fun i => response (alice n) (M.effects i)

variable [Nonempty A]

theorem row_le (h : n ≤ 30) (M : WordPOVM n A)
    (r : ListFn (Samples n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r :=
  row_of_pairs _ _ (response_sum _ M (fun _ _ => K_unit _)) (testMap n)
    (fun i j D => pair_nonnegative _ _ D (M.pos i) (M.pos j) h) r hr

/-- The simultaneous solution retains 2/401 of the clipped probability
row. This is an inequality of positive functionals on all test lists. -/
theorem repair (h : n ≤ 30) (M : WordPOVM n A) :
    ∃ J : Joint (law n) A, (∀ r ∈ testSpace n A, J.law r = value (law n) (signedRow M) r) ∧
      ∀ r, (∀ i z, 0 ≤ r i z) → 2/401*value (law n)
        (clip (signedRow M) (response_sum _ M (fun _ _ => K_unit _))) r ≤ J.law r := by
  rw [show (2:ℝ)/401 = retained (399/800) by norm_num [retained]]
  apply matrix_repair (law n) (testMap n) (signedRow M) _ (by norm_num) (by norm_num)
  intro i j D
  rw [show 1-2*((399:ℝ)/800) = 1/400 by norm_num]
  exact pair_margin _ _ D (M.pos i) (M.pos j) h

theorem common_row (h : n ≤ 30) (M : WordPOVM n A) :
    ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A, J.law r = value (law n) (signedRow M) r := by
  obtain ⟨J,e,_⟩ := repair h M
  exact ⟨J,e⟩

theorem of_pairs (h : n ≤ 30) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  exact local_of_matrix_rows _ (law n) (answers D) (fun y => signedRow (M y)) (testMap n)
    (fun x a y b => reproduce _ _ ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b, rfl⟩) fun x => row_le h (M x)

/-- No restrictions on the joint POVMs within either lab. -/
theorem local_30 : AllMeasurementsLocal 30 := of_pairs le_rfl

end Werner.Merge.Sphere
