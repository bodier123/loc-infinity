module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Three orthogonal rays

For a fixed Bob ray, Alice's reference is the average of the other two.
The signed step extrapolates this average away from Bob's ray. In comparisons
the two reference draws must be independent. The absolute value goes inside
their average, which pays for every change of sign on a triple bounded away
from zero.
-/

@[expose] public noncomputable section
open Finset
namespace Werner.Triad

abbrev Tri := Fin 3 → ℝ

def mid (x : Tri) (j : Fin 3) := (x (j+1) + x (j+2))/2

def mag (x : Tri) (j : Fin 3) := mid (fun i => |x i|) j

def move (t : ℝ) (x : Tri) (j : Fin 3) := (1+t)*mid x j - t*x j

def fee (b u : ℝ) := (1-b)*|u| - u

def before (b : ℝ) (x y h : Tri) (j : Fin 3) :=
  ((1-b) * (mag x j * mag y j) - mid x j * mid y j) * |h j|

def after (t b : ℝ) (x y h : Tri) (j : Fin 3) :=
  fee b (move t x j * move t y j) * |h j|

def bill (b : ℝ) (x y h : Tri) := ∑ j, before b x y h j

def result (t b : ℝ) (x y h : Tri) := ∑ j, after t b x y h j

def mass (x y h : Tri) := ∑ j, mag x j * mag y j * |h j|

def Bound (x : Tri) := ∀ j, |x j| ≤ 1

def Away (r : ℝ) (x : Tri) := ∀ j, r ≤ |x j|

def Regular (r : ℝ) (x y h : Tri) := Away r x ∧ Away r y ∧ Away r h

def Aligned (x : Tri) := (∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0)

theorem mag_le (x : Tri) (j : Fin 3) : |mid x j| ≤ mag x j := by
  unfold mag mid
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

theorem mag_nonneg (x : Tri) (j : Fin 3) : 0 ≤ mag x j :=
  (abs_nonneg _).trans (mag_le x j)

theorem Bound.upper {x : Tri} (hx : Bound x) (j : Fin 3) : mag x j ≤ 1 := by
  unfold mag mid
  linarith only [hx (j+1), hx (j+2)]

theorem Away.lower {x : Tri} {r : ℝ} (hx : Away r x) (j : Fin 3) : r ≤ mag x j := by
  unfold mag mid
  linarith only [hx (j+1), hx (j+2)]

theorem mass_nn (x y h : Tri) : 0 ≤ mass x y h :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mag_nonneg _ _) (mag_nonneg _ _)) (abs_nonneg _)

theorem mass_lower {x y h : Tri} {r : ℝ} (hr : 0 ≤ r) (reg : Regular r x y h) :
    r^3 ≤ mass x y h := by
  have : r*r* r ≤ mag x 0 * mag y 0 * |h 0| :=
    mul_le_mul (mul_le_mul (reg.1.lower _) (reg.2.1.lower _) hr (mag_nonneg _ _))
      (reg.2.2 0) hr (mul_nonneg (mag_nonneg _ _) (mag_nonneg _ _))
  rw [show r^3 = r*r*r by ring]
  exact this.trans (single_le_sum (f := fun j => mag x j * mag y j * |h j|)
    (fun j _ => mul_nonneg (mul_nonneg (mag_nonneg _ _) (mag_nonneg _ _))
      (abs_nonneg _)) (mem_univ _))

theorem bill_change (x y h : Tri) (a b : ℝ) :
    bill b x y h = bill a x y h - (b-a) * mass x y h := by
  unfold bill mass
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold before; ring

private theorem drift {x y : Tri} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : Bound x) (hy : Bound y) (j : Fin 3) :
    |move t x j * move t y j - (1+t)^2 * (mid x j * mid y j)| ≤ 5*t := by
  have hxt : |(1+t)*mid x j| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1+t)]
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ 1+t)
      ((mag_le _ _).trans (hx.upper j))).trans (by linarith)
  have hyt : |(1+t)*mid y j| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1+t)]
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ 1+t)
      ((mag_le _ _).trans (hy.upper j))).trans (by linarith)
  have he : |move t x j| ≤ 3 := by
    apply (abs_sub _ _).trans
    rw [abs_mul t, abs_of_nonneg ht]
    linarith only [hxt, ht', mul_le_of_le_one_right ht (hx j)]
  rw [show move t x j * move t y j - (1+t)^2 * (mid x j * mid y j) =
    -(move t x j * (t*y j)) - (t*x j) * ((1+t)*mid y j) by unfold move; ring]
  apply (abs_sub _ _).trans
  rw [abs_neg, abs_mul, abs_mul (t*x j), abs_mul t, abs_mul t, abs_of_nonneg ht]
  have a := mul_le_mul he (mul_le_of_le_one_right ht (hy j)) (by positivity) (by norm_num)
  have b := mul_le_mul (mul_le_of_le_one_right ht (hx j)) hyt (by positivity) (by positivity)
  linarith only [a,b]

private theorem fee_close {b u v d : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd : |u-v| ≤ d) : fee b u ≤ fee b v + 2*d := by
  have ea : |u| - |v| ≤ d := (le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans hd)
  have ev := (neg_le_abs _).trans hd
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr hb'),ev,
    mul_nonneg hb ((abs_nonneg _).trans hd)]

private theorem fee_scale {s : ℝ} (hs : 0 ≤ s) (b v : ℝ) :
    fee b (s*v) = s * fee b v := by
  unfold fee
  rw [abs_mul,abs_of_nonneg hs]
  ring

def loss (x y h : Tri) (j : Fin 3) :=
  (mag x j * mag y j - |mid x j| * |mid y j|) * |h j|

theorem loss_nn (x y h : Tri) (j : Fin 3) : 0 ≤ loss x y h j :=
  mul_nonneg (sub_nonneg.mpr (mul_le_mul (mag_le _ _) (mag_le _ _) (abs_nonneg _)
    (mag_nonneg _ _))) (abs_nonneg _)

private theorem general {x y h : Tri} {t b : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hx : Bound x) (hy : Bound y) (hh : Bound h) (j : Fin 3) :
    after t b x y h j ≤ (1+t)^2 * before b x y h j + 10*t - loss x y h j/2 := by
  have p := fee_close hb (show b ≤ 1 by linarith) (drift ht ht' hx hy j)
  rw [fee_scale (sq_nonneg _)] at p
  have q := mul_le_mul_of_nonneg_right p (abs_nonneg (h j))
  have h1 : 1/2 ≤ (1+t)^2 * (1-b) := by
    have h2 : (1:ℝ) ≤ (1+t)^2 := by nlinarith
    nlinarith only [hb',mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1-b)]
  have comp := mul_le_mul_of_nonneg_right h1 (loss_nn x y h j)
  have bound := mul_le_of_le_one_right ht (hh j)
  unfold after before
  conv at q => rhs; rw [fee, abs_mul]
  unfold loss at comp ⊢
  linarith only [q,comp,bound]


private theorem shrink {x : Tri} {t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r)
    (hx : Bound x) (hx' : Away r x) (ha : Aligned x) (j : Fin 3) :
    0 ≤ move t x j * ((1+t) * mid x j) ∧ |move t x j| ≤ |(1+t)*mid x j| := by
  have hm := hx'.lower j
  have hu : t * |x j| ≤ t := mul_le_of_le_one_right ht (hx j)
  have hn := mul_nonneg ht (mag_nonneg x j)
  have h0 : t * |x j| ≤ (1+t)*mag x j := by linarith
  unfold move
  rcases ha with hp|hp
  · have me : mag x j = mid x j := by simp [mag,mid,abs_of_nonneg,hp]
    rw [me,abs_of_nonneg (hp _)] at h0
    have np := mul_nonneg ht (hp j)
    have hh := sub_nonneg.mpr h0
    refine ⟨mul_nonneg hh (np.trans h0), ?_⟩
    rw [abs_of_nonneg hh,abs_of_nonneg (np.trans h0)]
    exact sub_le_self _ np
  · have me : mag x j = - mid x j := by
      simp only [mag,mid,abs_of_nonpos (hp _)]
      ring
    rw [me,abs_of_nonpos (hp _),mul_neg,mul_neg,neg_le_neg_iff] at h0
    have np := mul_nonpos_of_nonneg_of_nonpos ht (hp j)
    have hh := sub_nonpos.mpr h0
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hh (h0.trans np), ?_⟩
    rw [abs_of_nonpos hh,abs_of_nonpos (h0.trans np)]
    linarith only [np]

private theorem fee_shrink {u v b d : ℝ} (hb : 0 ≤ b) (hd : |u-v| ≤ d)
    (hs : 0 ≤ u*v) (hu : |u| ≤ |v|) : fee b u ≤ fee b v + b*d := by
  have diff : |v| - |u| ≤ d :=
    (le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans (by rwa [abs_sub_comm]))
  have nx : |u|-u ≤ |v|-v := by
    rcases le_or_gt 0 u with e | e
    · rw [abs_of_nonneg e]
      linarith only [le_abs_self v]
    · have n : v ≤ 0 := le_of_not_gt fun hn => (mul_neg_of_neg_of_pos e hn).not_ge hs
      rw [abs_of_nonpos e.le,abs_of_nonpos n] at hu ⊢
      linarith only [hu]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left diff hb,nx]

private theorem good {x y h : Tri} {t b r : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hx : Bound x) (hy : Bound y) (hh : Bound h) (hr : t ≤ r)
    (reg : Regular r x y h) (ax : Aligned x) (ay : Aligned y) (j : Fin 3) :
    after t b x y h j ≤ (1+t)^2 * before b x y h j + 5*b*t := by
  obtain ⟨sx,ex⟩ := shrink ht hr hx reg.1 ax j
  obtain ⟨sy,ey⟩ := shrink ht hr hy reg.2.1 ay j
  have p := fee_shrink hb (drift ht ht' hx hy j)
    (by linarith only [mul_nonneg sx sy])
    (by rw [show (1+t)^2 * (mid x j * mid y j) =
            ((1+t)*mid x j)*((1+t)*mid y j) by ring, abs_mul, abs_mul]
        exact mul_le_mul ex ey (abs_nonneg _) (abs_nonneg _))
  rw [fee_scale (sq_nonneg _)] at p
  have q := mul_le_mul_of_nonneg_right p (abs_nonneg (h j))
  have comp := mul_nonneg
    (mul_nonneg (sq_nonneg (1+t)) (by linarith : 0 ≤ 1-b)) (loss_nn x y h j)
  have bound := mul_le_of_le_one_right (mul_nonneg hb ht) (hh j)
  unfold after before
  conv at q => rhs; rw [fee, abs_mul]
  unfold loss at comp
  linarith only [q,comp,bound]

private theorem mixed {x : Tri} {r : ℝ} (hx : Away r x) (na : ¬ Aligned x) :
    ∃ j, r ≤ mag x j - |mid x j| := by
  have find : ∃ j, x (j+1) * x (j+2) ≤ 0 := by
    by_contra! p
    apply na
    have h₀ : 0 < x 1 * x 2 := p 0
    have h₁ : 0 < x 2 * x 0 := p 1
    rcases mul_pos_iff.mp h₀ with h|h <;> rcases mul_pos_iff.mp h₁ with k|k
    · left; intro j; fin_cases j
      exact k.2.le
      exact h.1.le
      exact h.2.le
    · exact (h.2.trans k.1).false.elim
    · exact (k.1.trans h.2).false.elim
    · right; intro j; fin_cases j
      exact k.2.le
      exact h.1.le
      exact h.2.le
  obtain ⟨j,hj⟩ := find
  refine ⟨j,?_⟩
  have a := hx (j+1)
  have b := hx (j+2)
  simp only [mag,mid]
  rcases mul_nonpos_iff.mp hj with ⟨h,k⟩|⟨h,k⟩
  · rw [abs_of_nonneg h] at a ⊢
    rw [abs_of_nonpos k] at b ⊢
    rw [le_sub_comm,abs_le]; constructor <;> linarith
  · rw [abs_of_nonpos h] at a ⊢
    rw [abs_of_nonneg k] at b ⊢
    rw [le_sub_comm,abs_le]; constructor <;> linarith

private theorem paid {x y h : Tri} {r : ℝ} (hr : 0 ≤ r) (reg : Regular r x y h)
    (na : ¬ Aligned x) : r^3 ≤ ∑ j, loss x y h j := by
  obtain ⟨j,hj⟩ := mixed reg.1 na
  have he := mul_le_mul hj (reg.2.1.lower j) hr (sub_nonneg.mpr (mag_le _ _))
  have hg : r*r ≤ mag x j * mag y j - |mid x j| * |mid y j| := by
    linarith only [he,mul_le_mul_of_nonneg_left (mag_le y j) (abs_nonneg (mid x j))]
  have hh := mul_le_mul hg (reg.2.2 j) hr ((mul_nonneg hr hr).trans hg)
  rw [show r^3 = r*r*r by ring]
  exact hh.trans (single_le_sum (f := loss x y h) (fun i _ => loss_nn x y h i) (mem_univ _))

theorem coarse {x y h : Tri} {t b : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hx : Bound x) (hy : Bound y) (hh : Bound h) :
    result t b x y h ≤ (1+t)^2 * bill b x y h + 30*t - (∑ j, loss x y h j)/2 := by
  have p := sum_le_sum (s:=univ) (fun j _ => general ht ht' hb hb' hx hy hh j)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at p
  have ed : (∑ j, loss x y h j / 2) = (∑ j, loss x y h j) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [ed] at p
  unfold result bill
  push_cast at p
  linarith only [p]

theorem fine {x y h : Tri} {t b r : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hx : Bound x) (hy : Bound y) (hh : Bound h)
    (hr : t ≤ r) (hs : 60*t ≤ r^3) (reg : Regular r x y h) :
    result t b x y h ≤ (1+t)^2 * bill b x y h + 15*b*t := by
  by_cases ha : Aligned x ∧ Aligned y
  · have p := sum_le_sum (s:=univ) (fun j _ => good ht ht' hb hb' hx hy hh hr reg ha.1 ha.2 j)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at p
    unfold result bill
    push_cast at p
    linarith only [p]
  have q : r^3 ≤ ∑ j, loss x y h j := by
    by_cases ax : Aligned x
    · have p := paid (ht.trans hr) (show Regular r y x h from ⟨reg.2.1,reg.1,reg.2.2⟩)
        (fun ay => ha ⟨ax,ay⟩)
      simpa only [loss, mul_comm (mag y _), mul_comm |mid y _|] using p
    · exact paid (ht.trans hr) reg ax
  linarith only [coarse ht ht' hb hb' hx hy hh,hs,q,mul_nonneg hb ht]

end Werner.Triad
