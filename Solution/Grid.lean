module

public import Solution.Phase
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Controlling small values on phase grids

After multiplication by the square of the phase, the response on a moving
ray is a polynomial of degree at most four. Inverting every five-row
Vandermonde matrix on a finite grid gives a positive threshold. It can
depend on the grid. It is independent of further rotations of the grid.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexConjugate
namespace Werner.Triad

variable {m : ℕ}

abbrev Five (m : ℕ) := Fin 5 ↪ Fin m

def gridMat (e : Five m) := vandermonde (fun i => node (e i).val)

def price (e : Five m) := ∑ i, ∑ j, ‖(gridMat e)⁻¹ i j‖

theorem price_nn (e : Five m) : 0 ≤ price e :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem interpolate (e : Five m) (a : Coeff) {r : ℝ}
    (h : ∀ j, ‖poly a (node (e j).val)‖ ≤ r) : size a ≤ price e * r := by
  let M := gridMat e
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr
    (node_inj.comp (Fin.val_injective.comp e.injective)))
  have hv : M⁻¹ *ᵥ (M *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec,nonsing_inv_mul _ hd,Matrix.one_mulVec]
  unfold size price
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  conv => lhs; rw [← hv]
  rw [Matrix.mulVec,dotProduct,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

def cut (m : ℕ) := (1 + ∑ e : Five m, price e)⁻¹

theorem cut_pos (m : ℕ) : 0 < cut m :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => price_nn _))

private theorem price_cut (e : Five m) : price e * cut m < 1 := by
  have h := single_le_sum (f:=price) (fun _ _ => price_nn _) (mem_univ e)
  rw [cut,← div_eq_mul_inv,div_lt_one (by linarith [price_nn e])]
  linarith

/-- At most four nodes of a rotated grid have a small value. -/
theorem small_count {x} (hx : Shape x) (m : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    #{i : Fin m | |x (node i.val * w)| < cut m} ≤ 4 := by
  classical
  let s := univ.filter (fun i : Fin m => |x (node i.val * w)| < cut m)
  change s.card ≤ 4
  by_contra! h
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 5) (β:=↥s)
    (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let e : Five m := b.trans (Function.Embedding.subtype _)
  obtain ⟨a,ha,he⟩ := hx
  let v : Coeff := fun j => w^(j:ℕ) * a j
  have vs : size v = 1 := by simpa [size,v,norm_mul,hw] using ha
  have hv (j : Fin 5) : ‖poly v (node (e j).val)‖ ≤ cut m := by
    have u : ‖node (e j).val * w‖ = 1 := by rw [norm_mul,node_unit,hw,one_mul]
    have p : |x (node (e j).val * w)| < cut m := (mem_filter.mp (b j).property).2
    rw [he _ u] at p
    simpa only [poly,v,mul_pow,mul_assoc] using p.le
  exact (price_cut e).not_ge (vs ▸ interpolate e v hv)

def small (r u : ℝ) : ℝ := if |u| < r then 1 else 0

theorem small_nn (r u : ℝ) : 0 ≤ small r u := by unfold small; split <;> norm_num

theorem small_sum {x} (hx : Shape x) (m : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    (∑ i : Fin m, small (cut m) (x (node i.val * w))) ≤ 4 := by
  unfold small
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast small_count hx m w hw

end Werner.Triad
