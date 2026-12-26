module

public import Solution.Marginals.Filter
public import Solution.Marginals.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A single map coefficient in every dimension

Embed using a common isometry on both sides. To set the coefficient of
the swap after twirling, use two *different* output subspaces with a
specified overlap. Only a single input at a time is used in this step.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Marginals
open Exclusion (Mat)
open Steering
open Werner.Alignment (exchange)

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

private theorem cross (A B : Matrix D H ℂ) :
    (A ⊗ₖ B) * exchange H = exchange D * (B ⊗ₖ A) := by
  ext i j : 1
  have e (k : D × D) : i = k.swap ↔ i.swap = k := by
    constructor <;> intro h
    · rw [h,Prod.swap_swap]
    · rw [← h,Prod.swap_swap]
  simp [Matrix.mul_apply,exchange,mul_ite,e,mul_comm]

theorem tune_form {A B : Matrix D H ℂ} {r : ℝ}
    (ha : A * Aᴴ = 1) (hb : B * Bᴴ = r • (1 : Mat D)) (hab : A * Bᴴ = 1)
    (a b : ℝ) :
    applyFilters A B (a • (1 : Mat (H × H)) + b • exchange H) =
      (a*r) • (1 : Mat (D × D)) + b • exchange D := by
  have hba : B * Aᴴ = 1 := by
    simpa using congrArg Matrix.conjTranspose hab
  rw [applyFilters,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,cross,Matrix.mul_assoc (exchange D),
    conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    ha,hb,hba,hab,one_kronecker_one,Matrix.mul_one,Matrix.kronecker_smul,one_kronecker_one,
    smul_smul]

private abbrev Room (H D : Type) := H ⊕ (D ⊕ D)

private def embedLeft (H D : Type) [DecidableEq H] [DecidableEq D] :
    Matrix (Room H D) H ℂ := fun j i => if j = Sum.inl i then 1 else 0

private def first (H D : Type) [DecidableEq H] [DecidableEq D] :
    Matrix D (Room H D) ℂ := fun i j => if j = Sum.inr (Sum.inl i) then 1 else 0

private def second (H D : Type) [DecidableEq H] [DecidableEq D] :
    Matrix D (Room H D) ℂ := fun i j => if j = Sum.inr (Sum.inr i) then 1 else 0

private theorem left_iso : (embedLeft H D)ᴴ * embedLeft H D = 1 := by
  ext i j : 1
  simp [Matrix.mul_apply,embedLeft,Matrix.one_apply,eq_comm]

private theorem pair {r : ℝ} (hr : 1 ≤ r) :
    ∃ A B : Matrix D (Room H D) ℂ, A * Aᴴ = 1 ∧ B * Bᴴ = r • (1 : Mat D) ∧
      A * Bᴴ = 1 := by
  let c := Real.sqrt (r-1)
  have hc : c*c = r-1 := Real.mul_self_sqrt (by linarith)
  let A := first H D
  let C := second H D
  have ha : A * Aᴴ = 1 := by
    ext i j : 1
    simp [A,first,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  have hb : C * Cᴴ = 1 := by
    ext i j : 1
    simp [C,second,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  have hab : A * Cᴴ = 0 := by
    ext i j : 1
    simp [A,C,first,second,Matrix.mul_apply]
  have hba : C * Aᴴ = 0 := by
    simpa using congrArg Matrix.conjTranspose hab
  refine ⟨A,A + c • C,ha,?_,?_⟩
  · simp only [conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,ha,hb,hab,hba,
      smul_zero,add_zero,zero_add,smul_smul,hc,sub_smul,one_smul]
    abel
  · simp [Matrix.mul_smul,Matrix.mul_add,ha,hab]

/-- The strength may be selected once, independently of the dimension. -/
theorem uniform_kernel {ρ : MState (H × H)} (h : Witness ρ)
    {p : ℝ} (hp : 0 < p) (he : p ≤ -swapValue ρ.m) (D : Type)
    [Fintype D] [DecidableEq D] : Splits (kernel D p) := by
  obtain ⟨σ,hw,hs⟩ := h.embed (left_iso (H:=H) (D:=D))
  obtain ⟨a,b,hf,ha,hb,hc⟩ := coefficients hw
  rw [hs] at hc
  let r := (-b)/(p*a)
  have hr : 1 ≤ r := (one_le_div (mul_pos hp ha)).mpr
    ((mul_le_mul_of_nonneg_right he ha.le).trans hc)
  obtain ⟨A,B,hA,hB,hAB⟩ := pair (H:=H) (D:=D) hr
  have h0 := (splits_of_stable hw.stable).filter A B
  rw [hf,tune_form hA hB hAB] at h0
  have pos : 0 < a*r := mul_pos ha (lt_of_lt_of_le zero_lt_one hr)
  have e : (a*r)*p = -b := by
    unfold r
    field_simp
  have f : (a*r) • (1 : Mat (D × D)) + b • exchange D = (a*r) • kernel D p := by
    rw [kernel,smul_sub,smul_smul,e,neg_smul,sub_neg_eq_add]
  rw [f] at h0
  have hh := h0.scale (inv_nonneg.mpr pos.le)
  rwa [smul_smul,inv_mul_cancel₀ pos.ne',one_smul] at hh

theorem kernel_of_counterexample (h : ¬ Merge.LocEqSep) :
    ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ, 0 < p → p ≤ s →
      ∀ (D : Type) [Fintype D] [DecidableEq D], Splits (kernel D p) := by
  obtain ⟨H,_,_,ρ,hw⟩ := werner_of_counterexample h
  exact ⟨_,neg_pos.mpr hw.swap,fun p hp he => uniform_kernel hw hp he⟩

end Werner.Marginals
