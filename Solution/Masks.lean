module

public import Solution.Products
public import Solution.Coverage
import Mathlib.Tactic.Linarith

/-!
# Keeping the likely patterns of Bob's projections

Each mask F records the sites on which Bob missed the requested
projection. Masks give orthogonal projections. Keep the ones of
charge less than one. The mean charge bounds the discarded mass.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder
namespace Werner.Exclusion

variable {H K I Y Z : Type} [Fintype H] [Fintype K] [Fintype I]
  [DecidableEq H] [DecidableEq K] [DecidableEq I]
  {T : Mat (H × K)} {r : ℕ} {q : Y → ℝ} {θ : ℝ}

/-- A program on Bob's side. The vectors with a given label can be
any subset of the projected space. Together they span that space. -/
structure Program (K Y Z : Type) [Fintype K] where
  Q : Y → Mat K
  pos : ∀ y, (Q y).PosSemidef
  sq : ∀ y, Q y * Q y = Q y
  X : Y → Z → Set (Vec K)
  fix : ∀ y z v, v ∈ X y z → Q y *ᵥ v = v
  span : ∀ y v, Q y *ᵥ v ∈ Submodule.span ℂ {u | ∃ z, u ∈ X y z}

namespace Program
variable (p : Program K Y Z) (w : I → Y)

def miss (y : Y) := 1 - p.Q y

theorem pos_miss (y : Y) : (p.miss y).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1-p.Q y)
  rw [conjTranspose_sub,conjTranspose_one,(p.pos y).isHermitian.eq,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,p.sq,sub_self,sub_zero] at h
  exact h

theorem miss_hit (y : Y) : p.miss y * p.Q y = 0 := by
  rw [miss,Matrix.sub_mul,Matrix.one_mul,p.sq,sub_self]

theorem hit_miss (y : Y) : p.Q y * p.miss y = 0 := by
  rw [miss,Matrix.mul_sub,Matrix.mul_one,p.sq,sub_self]

theorem miss_sq (y : Y) : p.miss y * p.miss y = p.miss y := by
  conv_lhs => rhs; rw [miss]
  rw [Matrix.mul_sub,Matrix.mul_one,p.miss_hit,sub_zero]

def error (T : Mat (H × K)) (y : Y) := marginal T (p.miss y)

theorem error_nonneg (ht : T.PosSemidef) (y) : 0 ≤ p.error T y :=
  marginal_pos ht (p.pos_miss y)

theorem error_eq (h1 : T.trace = 1) (y) : p.error T y = 1 - marginal T (p.Q y) := by
  rw [error,miss,map_sub,marginal_one _ h1]

theorem error_le (ht : T.PosSemidef) (h1 : T.trace = 1) (y) : p.error T y ≤ 1 := by
  rw [p.error_eq h1]
  exact sub_le_self _ (marginal_pos ht (p.pos y))

def factor (F : Finset I) (i : I) : Mat K :=
  if i ∈ F then p.miss (w i) else p.Q (w i)

omit [Fintype I] in
theorem factor_pos (F : Finset I) (i : I) : (p.factor w F i).PosSemidef := by
  unfold factor
  split
  · exact p.pos_miss _
  · exact p.pos _

def mask (F : Finset I) := box (p.factor w F)

theorem mask_pos (F : Finset I) : (p.mask w F).PosSemidef := box_psd (p.factor_pos w F)

theorem mask_sum : ∑ F, p.mask w F = 1 := by
  have e := box_expand (univ : Finset I) (fun i => p.miss (w i)) (fun i => p.Q (w i))
    (fun _ => 0)
  have h y : p.miss y + p.Q y = 1 := sub_add_cancel _ _
  simp only [mem_univ,if_true,h,box_one,powerset_univ] at e
  exact e.symm

theorem mask_sq (F : Finset I) : p.mask w F * p.mask w F = p.mask w F := by
  rw [mask,box_mul]
  congr 1
  funext i
  unfold factor
  split
  · exact p.miss_sq _
  · exact p.sq _

theorem mask_disjoint {F G : Finset I} (hne : F ≠ G) :
    p.mask w F * p.mask w G = 0 := by
  have diff : ∃ i, ¬ (i ∈ F ↔ i ∈ G) := by
    by_contra! h
    exact hne (Finset.ext h)
  obtain ⟨i,hi⟩ := diff
  have e : p.factor w F i * p.factor w G i = 0 := by
    unfold factor
    split_ifs
    · tauto
    · exact p.miss_hit _
    · exact p.hit_miss _
    · tauto
  rw [mask,mask,box_mul]
  ext x y : 1
  exact prod_eq_zero (mem_univ i) (congrArg (fun A : Mat K => A (x i) (y i)) e)

variable [Fintype Y] [DecidableEq Y]

section
variable (t : Tilt q r θ) (w : I → Y)

def accept := ∑ F : Finset I with t.charge w F < 1, p.mask w F

theorem accept_pos : (p.accept t w).PosSemidef :=
  Matrix.posSemidef_sum _ fun F _ => p.mask_pos w F

theorem accept_mask {F : Finset I} (hf : t.charge w F < 1) :
    p.accept t w * p.mask w F = p.mask w F := by
  rw [accept,Matrix.sum_mul,sum_eq_single_of_mem F (mem_filter.mpr ⟨mem_univ F,hf⟩)]
  · exact p.mask_sq w F
  · exact fun _ _ hn => p.mask_disjoint w hn

theorem accept_sq : p.accept t w * p.accept t w = p.accept t w := by
  conv_lhs => rhs; rw [accept]
  rw [Matrix.mul_sum]
  exact sum_congr rfl fun F hf => p.accept_mask t w (mem_filter.mp hf).2

end

theorem cost (ht : T.PosSemidef) (h1 : T.trace = 1)
    (t : Tilt (p.error T) r θ) :
    marginal (copies I T) (1 - p.accept t w) ≤ θ^(Fintype.card I) := by
  let g i := p.error T (w i) * t.g (w i) true
  let h i := (1-p.error T (w i)) * t.g (w i) false
  have miss (i) : 1 - p.error T (w i) = marginal T (p.Q (w i)) := by
    rw [p.error_eq h1,sub_sub_cancel]
  have eq (F : Finset I) :
      marginal (copies I T) (p.mask w F) * t.charge w F =
        (∏ i ∈ F, g i) * ∏ i ∈ univ \ F, h i := by
    rw [mask,marginal_box ht (p.factor_pos w F),Tilt.charge,← prod_mul_distrib]
    unfold factor
    have e (i : I) : marginal T (if i ∈ F then p.miss (w i) else p.Q (w i)) *
        t.g (w i) (decide (i ∈ F)) = if i ∈ F then g i else h i := by
      by_cases hi : i ∈ F
      · simp only [hi,if_true,decide_true,g,error]
      · simp only [hi,if_false,decide_false,h,miss]
    simp only [e,prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]
  have keep : 1 - p.accept t w =
      ∑ F : Finset I with ¬ t.charge w F < 1, p.mask w F := by
    rw [sub_eq_iff_eq_add,add_comm,accept,sum_filter_add_sum_filter_not,p.mask_sum]
  have nn (F) : 0 ≤ marginal (copies I T) (p.mask w F) :=
    marginal_pos (copies_psd ht) (p.mask_pos _ _)
  have gn y b : 0 ≤ t.g y b := (by norm_num : (0:ℝ) ≤ 1/2).trans (t.gLo y b)
  have pos i : 0 ≤ g i + h i := add_nonneg
    (mul_nonneg (p.error_nonneg ht _) (gn _ _))
    (mul_nonneg (sub_nonneg.mpr (p.error_le ht h1 _)) (gn _ _))
  have final : ∏ i, (g i + h i) ≤ θ^(Fintype.card I) := by
    simpa only [prod_const,card_univ] using prod_le_prod (s:=univ)
      (fun i _ => pos i) (fun i _ => t.misses (w i))
  rw [keep,map_sum]
  refine le_trans ?_ final
  rw [prod_add,powerset_univ]
  simp_rw [← eq]
  exact (sum_le_sum (fun F hf => le_mul_of_one_le_right (nn F)
    (le_of_not_gt (mem_filter.mp hf).2))).trans (sum_le_univ_sum_of_nonneg fun F =>
      mul_nonneg (nn F) (prod_nonneg fun _ _ => gn _ _))

end Program
end Werner.Exclusion
