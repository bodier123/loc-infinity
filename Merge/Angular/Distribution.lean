module

public import Merge.Angular.Bins
public import Merge.ProbeTotals

@[expose] public section
/-!
The seven bins are the full signed marginal, not a conditioning on flat sites.
Averaging over one quarter phase leaves a four-term sum. The sixth roots
then give one such sum on three cuts and three such sums on the other four.
The ordered coordinate pairs give an additional mass at 1.
-/

noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Angular

def α : ℂ := Six.third 1
def cosine (s : SiteSeed) := (conj α * Probe.phase s).re
def x (s : SiteSeed) := 1 - cosine s

/-- Response of the one-site projector onto (e₀ + α e₁)/√2. -/
def q (s : SiteSeed) : ℝ := match s.1 with
  | .inl _ => (1 + Probe.gain s * cosine s)/8
  | .inr (i,_) => if i = 0 ∨ i = 1 then 1/2 else 0

private def wheel (f : ℝ → ℝ) (z : ℂ) :=
  f z.re + f (-z.re) + f z.im + f (-z.im)

private theorem wheel_fourth (f : ℝ → ℝ) (z b : ℂ) (h : b^4 = 1) :
    wheel f (b*z) = wheel f z := by
  have e : (b-1)*(b+1)*((b-Complex.I)*(b+Complex.I)) = 0 := by
    rw [show (b-Complex.I)*(b+Complex.I) = b^2 + 1 by
      rw [mul_comm, ← sq_sub_sq, sq Complex.I, Complex.I_mul_I,sub_neg_eq_add]]
    linear_combination h
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at e
  rcases e with (e | e) | (e | e) <;> rw [e] <;>
    simp [wheel, Complex.I_mul_re, Complex.I_mul_im] <;> ring

private theorem noise_sum (a : Cut) (p : Hex) (f : ℝ → ℝ) :
    (∑ r, f (cosine (.inl (a,r),p))) =
      (Fintype.card Six.Noise:ℝ)/4 * wheel f (conj α * (if cut a 1 then 1 else point p)) := by
  let z (r : Six.Noise) := conj α * Probe.phase (.inl (a,r),p)
  let t := conj α * (if cut a 1 then 1 else point p)
  have rot (r) : z (turn 1 r) = Complex.I * z r := by
    have e := Probe.quarter_phase (.inl (a,r),p)
    change conj α * Probe.phase (Probe.quarter (.inl (a,r),p)) = _
    rw [e, mul_left_comm]
  have perm (g : ℂ → ℝ) : (∑ r, g (z r)) = ∑ r, g (Complex.I * z r) := by
    simp_rw [← rot]
    exact (Equiv.sum_comp (turn 1) (fun r => g (z r))).symm
  have w (r) : wheel f (z r) = wheel f t := by
    rw [show z r = (Six.ph (r 1) * conj (Six.ph (r 0))) * t by
      unfold z t; rw [Probe.phase_flat]; ring]
    apply wheel_fourth
    rw [mul_pow, ← map_pow, Probe.ph4, Probe.ph4, map_one, one_mul]
  have e := sum_congr (s₁ := univ) rfl (fun r _ => w r)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  have u := perm (fun v => f v.re)
  have v := perm (fun v => f v.im)
  have j := perm (fun v => f (-v.im))
  simp only [Complex.I_mul_re, Complex.I_mul_im, wheel, sum_add_distrib] at u v j e
  change (∑ r, f (z r).re) = (Fintype.card Six.Noise:ℝ)/4 * wheel f t
  unfold wheel
  linarith only [e, u, v, j]

private def slant (f : ℝ → ℝ) := f (1/2) + f (-1/2) + f (√3/2) + f (-√3/2)
private def axes (f : ℝ → ℝ) := f 1 + f (-1) + 2*f 0

private theorem wheel_sum (a : Cut) (f : ℝ → ℝ) :
    (∑ r, ∑ p, f (cosine (.inl (a,r),p))) =
      (Fintype.card Six.Noise:ℝ)/4 *
      (if cut a 1 then 6 * slant f else 4 * slant f + 2 * axes f) := by
  rw [sum_comm]
  simp only [noise_sum, ← mul_sum]
  have neg (z) : wheel f (-z) = wheel f z := by simp [wheel]; ring
  have w₁ : wheel f (conj α) = slant f := by
    norm_num [α, Six.third, wheel, slant]
    ring_nf
  have w₂ : wheel f α = slant f := by
    norm_num [α, Six.third, wheel, slant]
    ring_nf
  have w₃ : wheel f 1 = axes f := by simp [wheel, axes]; ring
  have t₀ : conj α * Six.third 0 = conj α := by rw [show Six.third 0 = 1 by rfl, mul_one]
  have t₁ : conj α * Six.third 1 = 1 := by rw [mul_comm]; exact Six.third_unit 1
  have t₂ : conj α * Six.third 2 = α := by
    apply Complex.ext <;> simp +decide [α, Six.third, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  cases ha : cut a 1
  · simp only [Bool.false_eq_true, if_false, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, point, Six.angle, if_true, mul_neg, neg, t₀, t₁, t₂, w₁, w₂, w₃]
    ring
  · simp [w₁, Hex, Six.Axis, nsmul_eq_mul]

private def plus (f : ℝ → ℝ) (c : ℝ) := (1+c)*f (1-c)
private def minus (f : ℝ → ℝ) (c : ℝ) := (1-81/80*c)*f (1-c)

def units (s : SiteSeed) := 15204 * (weight s * q s)

private theorem per_cut (a : Cut) (f : ℝ → ℝ) :
    (∑ r, ∑ p, units (.inl (a,r),p) * f (x (.inl (a,r),p))) =
    if cut a 1 then 60 * slant (plus f)
    else 40 * slant (minus f) + 20 * axes (minus f) := by
  let g := if cut a 1 then plus f else minus f
  have e (r p) : units (.inl (a,r),p) * f (x (.inl (a,r),p)) =
      (40 / (Fintype.card Six.Noise:ℝ)) * g (cosine (.inl (a,r),p)) := by
    have b : cut a 0 = true := by revert a; decide
    simp only [units, q, x, weight, sceneWeight, Probe.gain, b, g]
    split <;> simp only [plus, minus] <;> ring
  have nn : (Fintype.card Six.Noise:ℝ) ≠ 0 := by positivity
  simp only [e, ← mul_sum, wheel_sum]
  unfold g
  split <;> field_simp <;> ring

private theorem diagonal (f : ℝ → ℝ) :
    (∑ d : Letter × Letter, ∑ p, units (.inr d,p) * f (x (.inr d,p))) = 441/2 * f 1 := by
  have e (i j : Letter) (p : Hex) :
      units (.inr (i,j),p) * f (x (.inr (i,j),p)) =
      (if i=0 ∨ i=1 then ((if i=j then 0 else 21/8) * f 1) else 0) := by
    simp only [units, x, cosine, Probe.phase_zero, mul_zero, Complex.zero_re, sub_zero,
      q, weight, sceneWeight]
    split_ifs <;> ring
  rw [Fintype.sum_prod_type]
  simp only [e, sum_const, card_univ, nsmul_eq_mul,
    show (Fintype.card Hex : ℝ) = 6 by norm_num [Hex, Six.Axis], ← mul_sum]
  simp +decide [Letter, Fin.sum_univ_succ]
  ring

/-- Full one-site identity, valid for an arbitrary test of x. -/
theorem seven_bins (f : ℝ → ℝ) :
    (∑ s, units s * f (x s)) = ∑ i, count i * f (bin i) := by
  have e (a : Cut) : (if cut a 1 then 60 * slant (plus f)
      else 40 * slant (minus f) + 20 * axes (minus f)) =
      (if cut a 1 then (1:ℝ) else 0) * (60 * slant (plus f)) +
      (1-(if cut a 1 then (1:ℝ) else 0)) * (40 * slant (minus f) + 20 * axes (minus f)) := by
    split <;> ring
  have cc : (∑ a : Cut, if cut a 1 then (1:ℝ) else 0) = 3 := by
    have b : ∀ a, cut a 0 = true := by decide
    have h := cuts_count 1 0 (by decide)
    simp only [b] at h
    exact_mod_cast h
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, diagonal, Fintype.sum_prod_type]
  simp only [per_cut, e, sum_add_distrib, ← sum_mul, sum_sub_distrib, cc, sum_const,
    card_univ, nsmul_eq_mul]
  norm_num [Cut, Fin.sum_univ_succ, count, bin, slant, axes, plus, minus]
  ring_nf

def normalized (s : SiteSeed) := units s / (4053/2)

theorem site_law (f : ℝ → ℝ) :
    (∑ s, normalized s * f (x s)) = ∑ i, scaled i * f (bin i) := by
  simp only [normalized, scaled, div_mul_eq_mul_div, ← sum_div, seven_bins]

end Werner.Merge.Lending.Angular
