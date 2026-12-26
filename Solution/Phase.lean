module

public import Solution.Three
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quartic responses and their normalization
-/
@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Triad

abbrev Coeff := Fin 5 → ℂ

def size (a : Coeff) := ∑ j, ‖a j‖

def poly (a : Coeff) (z : ℂ) := ∑ j : Fin 5, z^(j:ℕ) * a j

def Shape (x : ℂ → ℝ) : Prop :=
  ∃ a : Coeff, size a = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → |x z| = ‖poly a z‖

def Line (x : ℂ → ℝ) : Prop :=
  ∃ a : Coeff, ∀ z : ℂ, ‖z‖ = 1 → |x z| = ‖poly a z‖

theorem Shape.le {x} (hx : Shape x) {z : ℂ} (hz : ‖z‖ = 1) : |x z| ≤ 1 := by
  obtain ⟨a,ha,he⟩ := hx
  rw [he z hz]
  unfold poly
  apply (norm_sum_le _ _).trans
  simpa only [size,norm_mul,norm_pow,hz,one_pow,one_mul] using ha.le

theorem Line.normalize {x} (hx : Line x) :
    ∃ s : ℝ, 0 ≤ s ∧ ∃ y, Shape y ∧ ∀ z : ℂ, ‖z‖ = 1 → x z = s * y z := by
  obtain ⟨a,he⟩ := hx
  have hs : 0 ≤ size a := sum_nonneg fun _ _ => norm_nonneg _
  rcases hs.eq_or_lt with h|h
  · have hz : ∀ j, a j = 0 := by
      intro j
      exact norm_le_zero_iff.mp ((single_le_sum (f:=fun i => ‖a i‖)
        (fun _ _ => norm_nonneg _) (mem_univ j)).trans h.ge)
    refine ⟨0,le_rfl,fun _ => 1,⟨Pi.single 0 1,?_,?_⟩,?_⟩
    · simp [size,Pi.single_apply,apply_ite norm]
    · intro z _
      simp [poly,Pi.single_apply,mul_ite]
    · intro z hu
      rw [zero_mul,← abs_eq_zero,he z hu]
      simp [poly,hz]
  · refine ⟨size a,hs,fun z => x z / size a,
      ⟨fun j => a j / size a,?_,?_⟩,fun z _ => (mul_div_cancel₀ _ h.ne').symm⟩
    · simp only [size,norm_div,Complex.norm_real,Real.norm_eq_abs,← sum_div]
      change size a / |size a| = 1
      rw [abs_of_pos h,div_self h.ne']
    · intro z hu
      rw [abs_div,he z hu,abs_of_pos h]
      simp only [poly,← mul_div_assoc,← sum_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos h]

/-- Rational parametrization avoids a choice of logarithm for the phases. -/
def node (n : ℕ) : ℂ := (1 + (n:ℂ)*Complex.I) / (1 - (n:ℂ)*Complex.I)

private theorem node_den (n : ℕ) : (1 - (n:ℂ)*Complex.I) ≠ 0 := by
  intro e
  have t := congrArg Complex.re e
  simp at t

theorem node_unit (n : ℕ) : ‖node n‖ = 1 := by
  have h : conj (1 - (n:ℂ)*Complex.I) = 1 + (n:ℂ)*Complex.I := by simp [sub_eq_add_neg]
  rw [node, norm_div,← h,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (node_den n))]

theorem node_inj : Function.Injective node := by
  intro i j e
  have hh := (div_eq_div_iff (node_den i) (node_den j)).mp e
  have hi := congrArg Complex.im hh
  simp only [Complex.mul_im,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.add_im,Complex.sub_im,
    Complex.I_im,Complex.I_re] at hi
  exact Nat.cast_injective (R:=ℝ) (by linarith)

end Werner.Triad
