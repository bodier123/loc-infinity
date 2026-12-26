module

public import Solution.Matching.Rotate
public import Solution.Matching.Jensen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-port calculation for the spin game

Use a six-dimensional real score space. The scalar coordinate is
unchanged. The five other coordinates are the rotated triple scaled
by the square root of 27/16.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace Werner.Spin.Detector
open Limit (Triple Letter letter active)
open Werner.Matching (sizeSq)
open Werner.Matching.Game (Change LengthBound transfer port)

abbrev Color := Option Axis
def gain : ℝ := Real.sqrt (27/16)
theorem gain_sq : gain ^ 2 = 27/16 := Real.sq_sqrt (by norm_num)

def weights (q : Lottery → Frame) : Change Lottery Color Letter
  | _,none,none => 1
  | _,none,some _ => 0
  | _,some _,none => 0
  | z,some i,some j => gain * q z j i

def observable : Color → Mat Lab
  | none => 1
  | some i => (3*gain/5) • G i

theorem weight_length (q : Lottery → Frame) (z : Lottery) (h : Color → ℂ) :
    sizeSq (transfer (weights q) z h) =
      Complex.normSq (h none) + 27/16 * projected (q z) (h ∘ some) := by
  have h0 : transfer (weights q) z h none = h none := by
    simp [transfer,Color,Fintype.sum_option,weights]
  have hj (j : Triple) : transfer (weights q) z h (some j) =
      (gain:ℂ) * amp (q z j) (h ∘ some) := by
    simp only [transfer,Color,Fintype.sum_option,weights,Complex.ofReal_zero,zero_mul,zero_add,
      Complex.ofReal_mul,amp,Function.comp_apply,mul_assoc,Finset.mul_sum]
  simp only [sizeSq,Letter,Fintype.sum_option,h0,hj,Complex.normSq_mul,Complex.normSq_ofReal,
    ← sq,gain_sq,← Finset.mul_sum,projected]

theorem weights_bound {q : Lottery → Frame}
    (hq : ∀ z l, q z l = frames z l ∨ q z l = -frames z l) :
    LengthBound (weights q) (4381/4374) := by
  intro h
  have e (z : Lottery) := projected_sign (hq z) (h ∘ some)
  have eq : sizeSq h = Complex.normSq (h none) + sizeSq (h ∘ some) := by
    rw [sizeSq,Fintype.sum_option]; rfl
  simp only [weight_length,e,eq]
  exact length_avg (Complex.normSq_nonneg _) _

private theorem avg_scale {X : Type} [Fintype X] (a : X → ℝ) (M : Mat Lab) :
    (𝔼 z, a z • M) = (𝔼 z, a z) • M := by
  simp only [expect,Finset.sum_smul,smul_assoc]

theorem weights_port {q : Lottery → Frame} {U : Lottery → Mat Lab}
    (hq : ∀ z l, q z l = frames z l ∨ q z l = -frames z l)
    (hu : ∀ z, U z * (U z)ᴴ = 1)
    (hr : ∀ z l, U z * active 0 l * (U z)ᴴ = obs (q z l)) (c : Color) :
    (𝔼 z, port U (letter 0) (weights q) z c) = observable c := by
  cases c with
  | none =>
    simp [port,Letter,Fintype.sum_option,weights,letter,hu,observable]
  | some i =>
    have hi : Isotropic q := isotropic fun v => by
      simp only [projected_sign (hq _),frames_first]
    have e (z : Lottery) :
        port U (letter 0) (weights q) z (some i) =
          ∑ j, (gain * ∑ l, q z l i * q z l j) • G j := by
      simp only [port,Letter,Fintype.sum_option,weights,zero_smul,zero_add,
        letter,hr,obs,Finset.smul_sum,smul_smul,Finset.mul_sum,Finset.sum_smul,mul_assoc gain]
      rw [sum_comm]
    simp only [e,expect_sum_comm,avg_scale,← mul_expect,hi i,mul_ite,mul_zero,ite_smul,
      zero_smul,Fintype.sum_ite_eq,observable]
    congr 1
    ring

theorem spin_port :
    ∃ (U : Lottery → Mat Lab) (D : Change Lottery Color Letter),
      (∀ z, U z * (U z)ᴴ = 1) ∧
      (∀ c, (𝔼 z, port U (letter 0) D z c) = observable c) ∧
      LengthBound D (4381/4374) := by
  choose U q hu hr hq using fun z => realize (frames z) (frames_ortho z)
  exact ⟨U,weights q,hu,weights_port hq hu hr,weights_bound hq⟩

end Werner.Spin.Detector
