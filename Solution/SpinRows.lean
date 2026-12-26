module

public import Solution.SpinFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A context-dependent positive row on the sign ensemble

The correction has zero mass and zero vector moment. We center it over
all the outcomes of a POVM to preserve row sums. The resulting positive
margin is uniform over all numbers of outcomes.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Spin

structure Pole where
  x : Axis → ℝ
  unit : (∑ i, x i ^ 2) ≤ 1

namespace Pole

def atLabel (p : Pole) (u : Label) : ℝ := dot p.x (dir u)

theorem interval (p : Pole) (u : Label) :
    -1 ≤ p.atLabel u ∧ p.atLabel u ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ p.x (dir u)
  rw [dir_sq,mul_one] at h
  change (p.atLabel u)^2 ≤ _ at h
  constructor <;> nlinarith [p.unit]

theorem unique (p : Pole) {u v : Label} (h : p.atLabel u < -39/50)
    (k : p.atLabel v < -39/50) : u = v := by
  by_contra e
  have d : dot (dir u) (dir v) ≤ 1/5 := by
    rcases dir_diff e with hd|hd <;> linarith
  have a : (∑ i, (dir u i + dir v i)^2) ≤ 12/5 := by
    simp only [add_sq,sum_add_distrib,dir_sq,mul_assoc,← Finset.mul_sum]
    unfold dot at d
    linarith
  have b := sum_mul_sq_le_sq_mul_sq univ p.x (fun i => dir u i + dir v i)
  simp only [mul_add,sum_add_distrib] at b
  have c : (p.atLabel u + p.atLabel v)^2 ≤ 12/5 := b.trans <|
    (mul_le_mul_of_nonneg_left a (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (by linarith [p.unit])
  nlinarith

open Classical in
def fix (p : Pole) (v : Label) :=
  if h : ∃ u, p.atLabel u < -39/50 then bump h.choose v else 0

theorem fix_sum (p : Pole) : (∑ u, p.fix u) = 0 := by
  classical
  unfold fix
  by_cases e : ∃ u, p.atLabel u < -39/50 <;> simp [e,bump_sum]

theorem fix_dir (p : Pole) (i : Axis) : (∑ u, p.fix u * dir u i) = 0 := by
  classical
  unfold fix
  by_cases e : ∃ u, p.atLabel u < -39/50 <;> simp [e,bump_moment]

theorem fix_eq {p : Pole} {u : Label} (h : p.atLabel u < -39/50) :
    p.fix u = 1 := by
  have e : ∃ v, p.atLabel v < -39/50 := ⟨u,h⟩
  unfold fix
  rw [dif_pos e,unique p e.choose_spec h,bump_self]

theorem fix_other {p : Pole} {u : Label} (h : ¬p.atLabel u < -39/50) :
    -(1/5) ≤ p.fix u ∧ p.fix u ≤ 1/5 := by
  unfold fix
  split
  next e => exact bump_other (fun he => h (he ▸ e.choose_spec))
  next => norm_num

theorem fix_upper (p : Pole) (u : Label) :
    p.fix u ≤ 13/20 - 9/20 * p.atLabel u := by
  by_cases h : p.atLabel u < -39/50
  · rw [fix_eq h]
    linarith
  · linarith [(fix_other h).2,(p.interval u).2]

theorem margin (p : Pole) (u : Label) {b : ℝ} (hb : b ≤ 13/20) :
    1/100 ≤ 1 + (21/20)*p.atLabel u + (1/5)*(p.fix u - b) := by
  by_cases h : p.atLabel u < -39/50
  · rw [fix_eq h]
    linarith [(p.interval u).1]
  · linarith [(fix_other h).1]

end Pole

variable {A : Type} [Fintype A]

structure Menu (A : Type) [Fintype A] where
  w : A → ℝ
  p : A → Pole
  pos : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  mean : ∀ u, ∑ a, w a * (p a).atLabel u = 0

namespace Menu
variable (M : Menu A)

def center (u : Label) := ∑ a, M.w a * (M.p a).fix u

def original (a : A) (u : Label) :=
  M.w a * (1 + 21/20 * (M.p a).atLabel u)

def row (a : A) (u : Label) :=
  M.w a * (1 + 21/20 * (M.p a).atLabel u + 1/5 * ((M.p a).fix u - M.center u))

theorem center_le (u : Label) : M.center u ≤ 13/20 := by
  have h := sum_le_sum (s:=univ) (fun a _ =>
    mul_le_mul_of_nonneg_left ((M.p a).fix_upper u) (M.pos a))
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (M.w _) (9/20),
    ← Finset.sum_mul,← Finset.mul_sum,M.total,M.mean,mul_zero,one_mul,sub_zero] at h
  exact h

theorem row_pos (a : A) (u : Label) : M.w a / 100 ≤ M.row a u := by
  have h := mul_le_mul_of_nonneg_left ((M.p a).margin u (M.center_le u)) (M.pos a)
  simpa only [← mul_div_assoc,mul_one,row] using h

theorem row_sum (u : Label) : ∑ a, M.row a u = 1 := by
  simp only [row,mul_add,mul_one,mul_left_comm (M.w _) (21/20),mul_left_comm (M.w _) (1/5),
    mul_sub,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,M.total,M.mean,
    ← Finset.sum_mul,one_mul,mul_zero,add_zero]
  unfold center
  ring

theorem no_change (a : A) (V : Label → ℝ)
    (hv : ∀ p : Pole, (∑ u, p.fix u * V u) = 0) :
    (∑ u, M.row a u * V u) = ∑ u, M.original a u * V u := by
  have h : (∑ u, M.center u * V u) = 0 := by
    simp only [center,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← Finset.mul_sum,hv,mul_zero,sum_const_zero]
  have r (u : Label) :
      M.row a u * V u = M.original a u * V u +
      (M.w a / 5) * ((M.p a).fix u * V u - M.center u * V u) := by
    unfold row original
    ring
  simp only [r,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,hv,h,sub_zero,
    mul_zero,add_zero]

end Menu
end Werner.Spin
