module

public import Merge.OneCopy

@[expose] public section
/-! A local estimate on a phase circle.  Products of two affine tests
have no alternating component on the regular hexagon. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending
open Six

abbrev Hex := Axis × Bool
def point (p : Hex) := angle p.1 p.2
def parity (p : Hex) : ℝ := if p.2 then 1 else -1

theorem point_unit (p : Hex) : ‖point p‖ = 1 := by
  have h := angle_unit p.1 p.2
  rw [Complex.mul_conj'] at h
  have e : ‖point p‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (point p)]

theorem spread {p q : Hex} (ne : p ≠ q) : ‖point p + point q‖ ≤ 7/4 := by
  suffices h : Complex.normSq (point p + point q) ≤ 3 by
    rw [← Complex.sq_norm] at h
    nlinarith
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  have e : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases a <;> fin_cases c <;> cases b <;> cases d <;>
    norm_num [Axis] at ne
  all_goals norm_num [point,angle,third,Axis,Complex.normSq_apply] <;> nlinarith

def Wave (f : ℂ → ℝ) : Prop :=
  ∃ (t : ℝ) (c : ℂ), ∀ z, ‖z‖ = 1 → f z = t + (z*c).re

theorem wave_cap {x : ℂ → ℝ} {t : ℝ} {c : ℂ}
    (h : ∀ z, ‖z‖ = 1 → x z = t + (z*c).re)
    (pos : ∀ z, ‖z‖ = 1 → 0 ≤ x z) : ‖c‖ ≤ t := by
  by_cases e : c = 0
  · simpa [h 1 (norm_one),e] using pos 1 norm_one
  let z := -conj c / (‖c‖ : ℂ)
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr e
  have hz : ‖z‖ = 1 := by simp [z,norm_div,hn]
  have hz' : z*c = -(‖c‖:ℂ) := by
    rw [show z*c = -(c*conj c)/(‖c‖:ℂ) by unfold z; ring,Complex.mul_conj']
    rw [neg_div, sq, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
  have p := pos z hz
  rw [h z hz,hz',Complex.neg_re,Complex.ofReal_re] at p
  linarith

theorem wave_bound {x : ℂ → ℝ} (hx : Wave x) (pos : ∀ z, ‖z‖ = 1 → 0 ≤ x z) :
    ∃ t : ℝ, (∀ p, x (-(point p)) = 2*t - x (point p)) ∧
      ∀ p q, p ≠ q → t/4 ≤ x (point p) + x (point q) := by
  obtain ⟨t,c,h⟩ := hx
  have cap := wave_cap h pos
  refine ⟨t,?_,?_⟩
  · intro p
    rw [h _ (by simp [point_unit]),h _ (point_unit p),neg_mul,Complex.neg_re]
    ring
  · intro p q ne
    rw [h _ (point_unit p),h _ (point_unit q)]
    have u := Complex.re_le_norm (-((point p + point q)*c))
    rw [Complex.neg_re,norm_neg,norm_mul,add_mul,Complex.add_re] at u
    linarith [mul_le_mul_of_nonneg_right (spread ne) (norm_nonneg c)]

theorem alternating {y h : ℂ → ℝ} (hy : Wave y) (hh : Wave h) :
    ∑ p, parity p * (y (point p) * h (point p)) = 0 := by
  obtain ⟨a,b,hb⟩ := hy
  obtain ⟨c,d,hd⟩ := hh
  rw [Fintype.sum_prod_type]
  have eq (k : Axis) : (∑ t : Bool, parity (k,t) * (y (point (k,t))*h (point (k,t)))) =
      2*a*(third k*d).re + 2*c*(third k*b).re := by
    rw [Fintype.sum_bool,hb _ (point_unit _),hd _ (point_unit _),hb _ (point_unit _),
      hd _ (point_unit _)]
    simp only [parity,point,angle,ite_true,Bool.false_eq_true,ite_false,neg_mul,Complex.neg_re]
    ring
  simp only [eq,sum_add_distrib,← mul_sum,← Complex.re_sum,← sum_mul,third_sum,zero_mul,
    Complex.zero_re,mul_zero,add_zero]

/-- A zero sum cannot place more than half of its absolute mass at one point. -/
theorem cover {ι : Type} [Fintype ι] [DecidableEq ι] (x g : ι → ℝ) (a : ℝ)
    (hz : ∑ i, g i = 0) (hp : ∀ i j, i ≠ j → 2*a ≤ x i + x j) :
    a*(∑ i, |g i|) ≤ ∑ i, x i*|g i| := by
  by_cases e : ∀ i, a ≤ x i
  · rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (e i) (abs_nonneg _)
  push Not at e
  obtain ⟨i,hi⟩ := e
  let s := (univ : Finset ι).erase i
  have hg : |g i| ≤ ∑ j ∈ s, |g j| := by
    have t := abs_sum_le_sum_abs g s
    rwa [show s.sum g = -g i by rw [show s = univ.erase i from rfl,
      sum_erase_eq_sub (mem_univ i),hz,zero_sub],abs_neg] at t
  have h : (2*a-x i)*(∑ j ∈ s, |g j|) ≤ ∑ j ∈ s, x j*|g j| := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (by linarith [hp j i (mem_erase.mp hj).1]) (abs_nonneg _)
  rw [← add_sum_erase _ (fun j => |g j|) (mem_univ i),
    ← add_sum_erase _ (fun j => x j*|g j|) (mem_univ i)]
  unfold s at *
  linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hi.le)]

theorem phase_loan (x y h : ℂ → ℝ) (hx : Wave x) (hy : Wave y) (hh : Wave h)
    (px : ∀ z, ‖z‖ = 1 → 0 ≤ x z) (py : ∀ z, ‖z‖ = 1 → 0 ≤ y z) :
    (∑ p, x (-point p) * y (point p) * |h (point p)|) ≤
    15 * ∑ p, x (point p) * y (point p) * |h (point p)| := by
  obtain ⟨t,op,lt⟩ := wave_bound hx px
  have c := cover (fun p => x (point p)) _ (t/8) (alternating hy hh)
    (fun p q ne => by linarith [lt p q ne])
  have s (p : Hex) : |parity p| = 1 := by unfold parity; split <;> norm_num
  simp only [abs_mul,s,one_mul,abs_of_nonneg (py _ (point_unit _)),← mul_assoc] at c
  simp only [op,sub_mul,sum_sub_distrib]
  simp only [mul_assoc,← mul_sum] at c ⊢
  linarith
end Werner.Merge.Lending
