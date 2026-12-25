module

public import Merge.PhaseTwelve

@[expose] public section
/-! On twelfth roots, two scalar functions have degree-four formulas
after averaging over a quarter turn. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe

def a₁ : ℝ := (2+√3)/3
def b₁ : ℝ := (1-√3)/3
def a₃ : ℝ := (5+3*√3)/12
def b₃ : ℝ := (7-3*√3)/12

theorem root_formula (z : ℂ) (hu : ‖z‖=1) (h : z^12 = 1) :
    |z.im| + |z.re| = a₁ + b₁*(z^4).re ∧
    |z.im|^3 + |z.re|^3 = a₃ + b₃*(z^4).re := by
  have q : z.re^2+z.im^2=1 := by
    have t := Complex.sq_norm z
    rw [hu,Complex.normSq_apply] at t; linarith
  have im : (z^6).im = 0 := by
    have r : (z^6-1)*(z^6+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp r with u|u
    · rw [sub_eq_zero.mp u,Complex.one_im]
    · rw [eq_neg_of_add_eq_zero_left u]; simp
  have f : (z.re*z.im) * ((3*z.re^2-z.im^2)*(z.re^2-3*z.im^2)) = 0 := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re] at im
    linarith
  have e : (z^4).re = z.re^2*z.re^2 - 6*z.re^2*z.im^2 + z.im^2*z.im^2 := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]; ring
  have t : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  have tc : √3^3 = 3*√3 := by rw [pow_succ,t]
  have root (x y : ℝ) (s : x^2=y^2) (p : 0 ≤ y) : |x|=y := by
    nlinarith [sq_abs x,abs_nonneg x]
  have g (x y : ℝ) (eq : x^2+y^2=1) :
      (x*y=0 ∨ (3*x^2-y^2)*(x^2-3*y^2)=0) →
      (|x|=0 ∧ |y|=1) ∨ (|x|=1 ∧ |y|=0) ∨
      (|x|=1/2 ∧ |y|=√3/2) ∨ (|x|=√3/2 ∧ |y|=1/2) := by
    simp only [mul_eq_zero]
    rintro ((h|h)|(h|h))
    · subst x; exact .inl ⟨abs_zero,root _ _ (by linarith) (by norm_num)⟩
    · subst y; exact .inr (.inl ⟨root _ _ (by linarith) (by norm_num),abs_zero⟩)
    · right; right; left
      exact ⟨root _ _ (by linarith) (by norm_num),root _ _ (by linarith) (by positivity)⟩
    · right; right; right
      exact ⟨root _ _ (by linarith) (by positivity),root _ _ (by linarith) (by norm_num)⟩
  rw [e,← sq_abs z.re,← sq_abs z.im]
  rcases g _ _ q (mul_eq_zero.mp f) with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    rw [x,y] <;> unfold a₁ b₁ a₃ b₃ <;>
    (try simp only [div_pow,t,tc]) <;> constructor <;> ring

theorem edge (n : ℕ) :
    a₁ - a₃*(1623/1600:ℝ)^n + (b₁-b₃)*(3/7:ℝ)^n < 0 ↔ 27 ≤ n := by
  have l : (1732/1000:ℝ) < √3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have u : √3 < (1733/1000:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h : b₁-b₃ < 0 := by unfold b₁ b₃; linarith
  have p : 0 < a₃ := by unfold a₃; linarith
  have a : (1:ℝ) ≤ 1623/1600 := by norm_num
  have cut (m : ℕ) (x y : ℕ) (hx : x ≤ m) (hy : m ≤ y)
      (hc : 0 ≤ a₁-a₃*(1623/1600:ℝ)^y+(b₁-b₃)*(3/7:ℝ)^x) :
      0 ≤ a₁-a₃*(1623/1600:ℝ)^m+(b₁-b₃)*(3/7:ℝ)^m := by
    have v := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num) hx
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a hy) p.le,
      mul_le_mul_of_nonpos_left v h.le]
  constructor
  · intro bad
    by_contra! e
    apply not_le.mpr bad
    by_cases z : n = 0
    · subst n
      unfold a₁ a₃ b₁ b₃
      norm_num
      linarith
    by_cases b : n ≤ 8
    · apply cut n 1 8 (by omega) b
      unfold a₁ a₃ b₁ b₃; linarith
    · apply cut n 8 26 (by omega) (by omega)
      unfold a₁ a₃ b₁ b₃; linarith
  · intro e
    have g : a₁ - a₃*(1623/1600:ℝ)^27 < 0 := by unfold a₁ a₃; linarith
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a e) p.le,
      mul_nonpos_of_nonpos_of_nonneg h.le (by positivity : (0:ℝ) ≤ (3/7:ℝ)^n)]

end Werner.Merge.Lending.Probe
