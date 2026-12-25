import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact finite certificates for the 12-point estimate. Use coordinates
(2 cos θ, 2 sin θ). The six possible chord lengths and the tangent give
seven quadratic forms. Sylvester's criterion is proved by completing squares. -/
noncomputable section
open Real
namespace Werner.Merge.Lending.Twelve

def twelve (r : ℝ) (f : ℝ → ℝ → ℝ) :=
  f 2 0 + f (-2) 0 + (f 0 2 + f 0 (-2)) +
    (f 1 r + f 1 (-r)) + (f (-1) r + f (-1) (-r)) +
    (f r 1 + f r (-1)) + (f (-r) 1 + f (-r) (-1))

def q (a b t x y : ℝ) :=
  27*(a*x+b*y)^2 - 32*(a^2+b^2) + 92*t*(a*x+b*y) + 108*t^2

def chord (r u v a b t : ℝ) :=
  twelve r (fun x y => q a b t x y * |u*(2-x) + v*y|)

def form (A B C D E F a b t : ℝ) :=
  A*a^2 + 2*B*a*b + 2*C*a*t + D*b^2 + 2*E*b*t + F*t^2

theorem form_nn {A B C D E F : ℝ} (a b t : ℝ) (h₁ : 0 < A)
    (h₂ : 0 < A*D-B^2) (h₃ : 0 ≤ A*D*F + 2*B*C*E - C^2*D - A*E^2 - B^2*F) :
    0 ≤ form A B C D E F a b t := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos h₁ h₂)
  unfold form
  linarith only [mul_nonneg h₂.le (sq_nonneg (A*a+B*b+C*t)),
    sq_nonneg ((A*D-B^2)*b + (A*E-B*C)*t),mul_nonneg (mul_nonneg h₁.le h₃) (sq_nonneg t)]

set_option maxHeartbeats 1000000

private theorem bounds {r : ℝ} (h : r^2 = 3) : r^3 = 3*r ∧ r^4 = 9 := by
  constructor
  · rw [pow_succ,h]
  · rw [show 4=2*2 by rfl,pow_mul,h]; norm_num

local macro "verify_form" h:ident l:ident u:ident : tactic =>
  `(tactic| (
    dsimp only [chord,twelve]
    repeat' first
      | (rw [abs_of_nonneg]; rotate_left; linarith only [($h),($l),($u)])
      | (rw [abs_of_nonpos]; rotate_left; linarith only [($h),($l),($u)])
    unfold q form
    ring_nf
    try simp only [($h),(bounds $h).1,(bounds $h).2]
    all_goals ring))

local macro "verify_minors" h:ident : tactic =>
  `(tactic| (apply form_nn <;> ring_nf <;>
    (try simp only [($h),(bounds $h).1]) <;> linarith))

theorem case0 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r 1 0 a b t := by
  have e : chord r 1 0 a b t =
      form 528 0 (-1104) 528 0 2592 a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

theorem case1 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r 0 1 a b t := by
  have e : chord r 0 1 a b t =
      form (68-20*r) 0 0 (284+196*r) 0 (432*r+864) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

theorem case2 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r (2-r) 1 a b t := by
  have e : chord r (2-r) 1 a b t =
      form (676-324*r) (-324+108*r) (-736+368*r) (28+324*r) 368 1728 a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

theorem case3 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (_u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r 1 r a b t := by
  have e : chord r 1 r a b t =
      form (68*r+440) (-324) (-368-184*r) (440+284*r) (552+368*r) (864*r+2160) a b t := by
    verify_form h l _u
  rw [e]
  verify_minors h

theorem case4 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r 1 1 a b t := by
  have e : chord r 1 1 a b t =
      form (88*r+440) (-324+108*r) (-920) (88*r+440) 920 (432*r+2160) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

theorem case5 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r r 1 a b t := by
  have e : chord r r 1 a b t =
      form (392+332*r) (324-216*r) (-736*r-552) (-40+548*r) (184*r+736) (864+2160*r) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

theorem case6 {r : ℝ} (h : r^2 = 3) (l : 17/10 ≤ r) (_u : r ≤ 18/10)
    (a b t : ℝ) : 0 ≤ chord r (r+2) 1 a b t := by
  have e : chord r (r+2) 1 a b t =
      form (528*r+1056) 0 (-2208-1104*r) (528*r+1056) 1104 (2592*r+5184) a b t := by
    verify_form h l _u
  rw [e]
  verify_minors h

end Werner.Merge.Lending.Twelve
