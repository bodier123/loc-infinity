module

public import Merge.CutSum
public import Merge.TwelveWave

@[expose] public section
/-! An improvement available only for the full sum. All effects in a
single POVM give a balanced family of first harmonics. Across every cut
of its labels the additional signed kernel has nonnegative total. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Twelve
open Wheel

variable {A : Type} [Fintype A]

private theorem balanced {a : A → ℝ} {u : A → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∑ i, a i * (1 + (z*u i).re) = 1) :
    ∑ i, (a i:ℂ)*u i = 0 := by
  have e (z : ℂ) (hz : ‖z‖ = 1) : (∑ i, a i) + (z * ∑ i, (a i:ℂ)*u i).re = 1 := by
    rw [mul_sum]
    simpa only [mul_add,mul_one,sum_add_distrib,Complex.re_sum,mul_left_comm z (_:ℂ),
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add] using h z hz
  have h₀ := e 1 norm_one
  have h₁ := e (-1) (by simp)
  have h₂ := e Complex.I Complex.norm_I
  simp only [one_mul,neg_mul,Complex.neg_re,Complex.I_mul_re] at h₀ h₁ h₂
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

private theorem one_cut {a b : ℝ} {z u : ℂ} (ha : ‖u‖ ≤ a) (hb : ‖u‖ ≤ b)
    (hz : ‖z‖ = 1) :
    0 ≤ a*b + (u*conj (-u)).re + a*(z*(-u)).re + b*(z*u).re := by
  have m : |(z*u).re| ≤ ‖u‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,hz,one_mul])
  rw [map_neg,mul_neg,Complex.neg_re,Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_re,
    mul_neg,Complex.neg_re]
  rcases le_total a b with h|h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ha)
        (add_nonneg ((norm_nonneg _).trans hb) (norm_nonneg u)),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (abs_le.mp m).1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hb)
        (add_nonneg ((norm_nonneg _).trans ha) (norm_nonneg u)),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (abs_le.mp m).2)]

private theorem bonus_sum (a : A → ℝ) (u : A → ℂ) (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hm : ∑ i, (a i:ℂ)*u i = 0)
    (z : ℂ) (hz : ‖z‖ = 1) (r : A → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * bonus (u i) (u j) z * |r i-r j| := by
  classical
  let v (i) := (a i:ℂ)*u i
  let p (S : Finset A) := ∑ i ∈ S, a i
  let w (S : Finset A) := ∑ i ∈ S, v i
  have le (S : Finset A) : ‖w S‖ ≤ p S := by
    apply (norm_sum_le S v).trans
    apply sum_le_sum
    intro i _
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i)]
    exact mul_le_of_le_one_right (ha i) (hu i)
  apply cut_sum (fun i j => a i * a j * bonus (u i) (u j) z)
  intro S
  have e : w Sᶜ = -w S := eq_neg_of_add_eq_zero_right
    ((sum_add_sum_compl S v).trans hm)
  have le' := le Sᶜ
  rw [e,norm_neg] at le'
  have sumid (T : Finset A) :
      (∑ i ∈ S, ∑ j ∈ T, a i*a j*bonus (u i) (u j) z) =
      p S*p T + (w S*conj (w T)).re + p S*(z*w T).re + p T*(z*w S).re := by
    rw [sum_comm,mul_comm (p T)]
    simp only [w,p,map_sum,mul_sum,sum_mul,Complex.re_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [v,bonus,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [sumid,e]
  exact one_cut (le S) le' hz

def part (x y r : A → ℝ) := ∑ i, ∑ j, x i*y j*|r i-r j|

theorem phase_row (x r : A → ℂ → ℝ)
    (hx : ∀ i, Wave (x i)) (hr : ∀ i j, Wave (fun z => r i z - r j z))
    (nn : ∀ i z, ‖z‖ = 1 → 0 ≤ x i z) (norm : ∀ z, ‖z‖ = 1 → ∑ i, x i z = 1) :
    let t (v w : ℂ) := part (fun i => x i v) (fun i => x i w) (fun i => r i w)
    (∑ d, (t (-tick d) (tick d) +
      part (fun i => x i (tick d)) (fun i => x i (-tick d)) (fun i => r i (tick d)))) ≤
      161/15 * ∑ d, t (tick d) (tick d) := by
  choose a u ha hu X using (fun i => unit_wave (hx i) (nn i))
  have hm := balanced (a:=a) (u:=u) (fun z hz => by simp_rw [← X _ _ hz]; exact norm z hz)
  have nt (d) : ‖tick d‖ = 1 := by
    have e := tick_sq d
    rw [← Complex.sq_norm] at e
    nlinarith [norm_nonneg (tick d)]
  let L (i j : A) (d : Dial) := a i*a j*diff rowPrice (u i) (u j) (tick d) *
    |r i (tick d)-r j (tick d)|
  let B (i j : A) (d : Dial) := a i*a j*bonus (u i) (u j) (tick d) *
    |r i (tick d)-r j (tick d)|
  have fee (i j) : 0 ≤ ∑ d, L i j d := by
    obtain ⟨c,p,h⟩ := hr i j
    have e := mul_nonneg (mul_nonneg (ha i) (ha j))
      (price_nn row_certified p c (hu i) (hu j))
    simpa only [L,h _ (nt _),price,mul_sum,mul_assoc] using e
  have gain (d) : 0 ≤ ∑ i, ∑ j, B i j d :=
    bonus_sum a u ha hu hm (tick d) (nt d) (fun i => r i (tick d))
  have cost : 0 ≤ ∑ d, ∑ i, ∑ j, L i j d := by
    rw [sum_comm]
    apply sum_nonneg
    intro i _
    rw [sum_comm]
    exact sum_nonneg fun j _ => fee i j
  have credit := sum_nonneg (s:=univ) (fun d _ => gain d)
  dsimp only [part]
  apply sub_nonneg.mp
  apply le_trans (show 0 ≤ (1/15:ℝ)*(∑ d, ∑ i, ∑ j, L i j d) +
    2*(∑ d, ∑ i, ∑ j, B i j d) from
      add_nonneg (mul_nonneg (by norm_num) cost) (mul_nonneg (by norm_num) credit))
  apply le_of_eq
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have neg : ‖-tick d‖ = 1 := by rw [norm_neg,nt]
  simp only [L,B,X _ _ (nt d),X _ _ neg,diff,rowPrice,neg_mul,Complex.neg_re]
  ring

end Werner.Merge.Lending.Twelve
