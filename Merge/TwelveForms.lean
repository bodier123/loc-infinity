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

/-- Prices for the two changes at a site. A positive refund may only
be used after summing all labels of a normalized response. -/
structure Prices where
  base : ℝ
  move : ℝ
  refund : ℝ

def pairPrice : Prices := ⟨23,4,0⟩
def rowPrice : Prices := ⟨161,30,30⟩

def q (P : Prices) (a b t x y : ℝ) :=
  (P.base + P.move)*(a*x+b*y)^2 - 8*P.move*(a^2+b^2) +
    4*(P.base-P.refund)*t*(a*x+b*y) + 4*(P.base+P.move-2*P.refund)*t^2

def chord (P : Prices) (r u v a b t : ℝ) :=
  twelve r (fun x y => q P a b t x y * |u*(2-x) + v*y|)

def form (A B C D E F a b t : ℝ) :=
  A*a^2 + 2*B*a*b + 2*C*a*t + D*b^2 + 2*E*b*t + F*t^2

theorem form_nn {A B C D E F : ℝ} (a b t : ℝ) (h₁ : 0 < A)
    (h₂ : 0 < A*D-B^2) (h₃ : 0 ≤ A*D*F + 2*B*C*E - C^2*D - A*E^2 - B^2*F) :
    0 ≤ form A B C D E F a b t := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos h₁ h₂)
  unfold form
  linarith only [mul_nonneg h₂.le (sq_nonneg (A*a+B*b+C*t)),
    sq_nonneg ((A*D-B^2)*b + (A*E-B*C)*t),mul_nonneg (mul_nonneg h₁.le h₃) (sq_nonneg t)]

set_option maxHeartbeats 2000000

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
    simp only [pairPrice,rowPrice]
    ring_nf
    try simp only [($h),(bounds $h).1,(bounds $h).2]
    all_goals ring))

local macro "verify_minors" h:ident : tactic =>
  `(tactic| (apply form_nn <;> ring_nf <;>
    (try simp only [($h),(bounds $h).1]) <;> linarith))

structure Certified (P : Prices) : Prop where
  even : 3*P.move ≤ P.base
  fixed : 2*P.refund ≤ P.base+P.move
  case0 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) 1 0 a b t
  case1 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) 0 1 a b t
  case2 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) (2-√3) 1 a b t
  case3 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) 1 √3 a b t
  case4 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) 1 1 a b t
  case5 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) √3 1 a b t
  case6 : ∀ (a b t : ℝ), 0 ≤ chord P (√3) (√3+2) 1 a b t

private theorem pair_case0 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r 1 0 a b t := by
  have e : chord pairPrice r 1 0 a b t =
      form 528 0 (-1104) 528 0 2592 a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem pair_case1 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r 0 1 a b t := by
  have e : chord pairPrice r 0 1 a b t =
      form (68-20*r) 0 0 (284+196*r) 0 (432*r+864) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem pair_case2 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r (2-r) 1 a b t := by
  have e : chord pairPrice r (2-r) 1 a b t =
      form (676-324*r) (-324+108*r) (-736+368*r) (28+324*r) 368 1728 a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem pair_case3 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (_u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r 1 r a b t := by
  have e : chord pairPrice r 1 r a b t =
      form (68*r+440) (-324) (-368-184*r) (440+284*r) (552+368*r) (864*r+2160) a b t := by
    verify_form h l _u
  rw [e]
  verify_minors h

private theorem pair_case4 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r 1 1 a b t := by
  have e : chord pairPrice r 1 1 a b t =
      form (88*r+440) (-324+108*r) (-920) (88*r+440) 920 (432*r+2160) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem pair_case5 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r r 1 a b t := by
  have e : chord pairPrice r r 1 a b t =
      form (392+332*r) (324-216*r) (-736*r-552) (-40+548*r) (184*r+736) (864+2160*r) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem pair_case6 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (_u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord pairPrice r (r+2) 1 a b t := by
  have e : chord pairPrice r (r+2) 1 a b t =
      form (528*r+1056) 0 (-2208-1104*r) (528*r+1056) 1104 (2592*r+5184) a b t := by
    verify_form h l _u
  rw [e]
  verify_minors h

theorem pair_certified : Certified pairPrice := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have l : 1732/1000 ≤ √3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have u : √3 ≤ 1733/1000 := by nlinarith
  exact ⟨by norm_num [pairPrice], by norm_num [pairPrice],
    pair_case0 h l u,
    pair_case1 h l u,
    pair_case2 h l u,
    pair_case3 h l u,
    pair_case4 h l u,
    pair_case5 h l u,
    pair_case6 h l u⟩

private theorem row_case0 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r 1 0 a b t := by
  have e : chord rowPrice r 1 0 a b t =
      form 3408 0 (-6288) 3408 0 12576 a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem row_case1 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r 0 1 a b t := by
  have e : chord rowPrice r 0 1 a b t =
      form (372-196*r) 0 0 (1900+1332*r) 0 (2096*r+4192) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem row_case2 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r (2-r) 1 a b t := by
  have e : chord rowPrice r (2-r) 1 a b t =
      form (4564-2292*r) (-2292+764*r) (-4192+2096*r) (-20+2292*r) 2096 8384 a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem row_case3 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (_u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r 1 r a b t := by
  have e : chord rowPrice r 1 r a b t =
      form (372*r+2840) (-2292) (-2096-1048*r) (2840+1900*r) (3144+2096*r) (4192*r+10480) a b t := by
    verify_form h l _u
  rw [e]
  verify_minors h

private theorem row_case4 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r 1 1 a b t := by
  have e : chord rowPrice r 1 1 a b t =
      form (568*r+2840) (-2292+764*r) (-5240) (568*r+2840) 5240 (2096*r+10480) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem row_case5 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r r 1 a b t := by
  have e : chord rowPrice r r 1 a b t =
      form (2664+2076*r) (2292-1528*r) (-4192*r-3144) (-392+3604*r) (1048*r+4192) (4192+10480*r) a b t := by
    verify_form h l u
  rw [e]
  verify_minors h

private theorem row_case6 {r : ℝ} (h : r^2 = 3) (l : 1732/1000 ≤ r) (_u : r ≤ 1733/1000)
    (a b t : ℝ) : 0 ≤ chord rowPrice r (r+2) 1 a b t := by
  have e : chord rowPrice r (r+2) 1 a b t =
      form (3408*r+6816) 0 (-12576-6288*r) (3408*r+6816) 6288 (12576*r+25152) a b t := by
    verify_form h l _u
  rw [e]
  verify_minors h

theorem row_certified : Certified rowPrice := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have l : 1732/1000 ≤ √3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have u : √3 ≤ 1733/1000 := by nlinarith
  exact ⟨by norm_num [rowPrice], by norm_num [rowPrice],
    row_case0 h l u,
    row_case1 h l u,
    row_case2 h l u,
    row_case3 h l u,
    row_case4 h l u,
    row_case5 h l u,
    row_case6 h l u⟩

end Werner.Merge.Lending.Twelve
