module

public import Solution.SpinRates

/-!
# Every response obeys the bound

The response sees both sign vectors and the entire choice of directions.
Taking a high, fixed moment absorbs even an exponential number of answers.
-/
@[expose] public noncomputable section
open Finset Matrix Filter
open scoped BigOperators Matrix
namespace Werner.Spin.Limit

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Rule (I : Type) := Directions I → Seed I → Seed I → Answer I → ℝ

structure Stochastic (p : Rule I) : Prop where
  nonneg : ∀ d g h o, 0 ≤ p d g h o
  total : ∀ d g h, ∑ o, p d g h o = 1

def gain (s : ℝ) (p : Rule I) (z : Points I) (d : Directions I) (g h : Seed I) :=
  ∑ o, p d g h o * payoff s d g h o z

private theorem gain_le (s : ℝ) {p : Rule I} (hp : Stochastic p)
    (z : Points I) (d : Directions I) (g h : Seed I) (r : ℕ) :
    gain s p z d g h ^ (2*r) ≤ ∑ o, payoff s d g h o z ^ (2*r) := by
  refine (jensen (even_two_mul r) (hp.nonneg d g h) (hp.total d g h)
    (fun o => payoff s d g h o z)).trans ?_
  refine sum_le_sum fun o ho => mul_le_of_le_one_left ((even_two_mul r).pow_nonneg _) ?_
  exact (single_le_sum (f := p d g h) (fun i _ => hp.nonneg d g h i) ho).trans_eq
    (hp.total d g h)

def overhead (n r : ℕ) : ℝ := 4 * 8^n * moment r ^ 2

theorem gain_moment (s : ℝ) {p : Rule I} (hp : Stochastic p)
    (z : Points I) (d : Directions I) (r : ℕ) :
    (𝔼 g, 𝔼 h, gain s p z d g h)^(2*r) ≤ overhead (Fintype.card I) r * bound s z d ^ r := by
  calc
    _ ≤ 𝔼 g, (𝔼 h, gain s p z d g h)^(2*r) := jensen_avg (even_two_mul r) _
    _ ≤ 𝔼 g, 𝔼 h, (gain s p z d g h)^(2*r) :=
      expect_le_expect fun _ _ => jensen_avg (even_two_mul r) _
    _ ≤ 𝔼 g, 𝔼 h, ∑ o, payoff s d g h o z ^ (2*r) :=
      expect_le_expect fun g _ => expect_le_expect fun h _ => gain_le s hp z d g h r
    _ ≤ ∑ _o : Answer I, moment r ^ 2 * bound s z d ^ r := by
      simp only [expect_sum_comm]
      exact sum_le_sum fun o _ => payoff_moment s d o z r
    _ = _ := by
      rw [sum_const,card_univ,answer_card,nsmul_eq_mul,overhead]
      push_cast
      ring

theorem gain_square (s : ℝ) {p : Rule I} (hp : Stochastic p)
    {z : Points I} (hz : ∀ i, ∑ j, z i j ^ 2 ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) {r : ℕ} (hr : r ≠ 0)
    (hc : overhead (Fintype.card I) r ≤ (b^r)^Fintype.card I) :
    (𝔼 d, 𝔼 g, 𝔼 h, gain s p z d g h)^2 ≤
      (b * (2 * (1+3*s^2/5)))^Fintype.card I := by
  have e (d : Directions I) :
      (𝔼 g, 𝔼 h, gain s p z d g h)^2 ≤ b^Fintype.card I * bound s z d := by
    have hn := bound_nonneg s z d
    apply le_of_pow_le_pow_left₀ hr (mul_nonneg (pow_nonneg hb _) hn)
    rw [← pow_mul,mul_pow,pow_right_comm b]
    exact (gain_moment s hp z d r).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hn _))
  refine (jensen_avg even_two _).trans ((expect_le_expect (fun d _ => e d)).trans ?_)
  rw [← mul_expect,mul_pow]
  exact mul_le_mul_of_nonneg_left (bound_avg s hz) (pow_nonneg hb _)

/-- Any exponential slack in the squared rate suffices. -/
theorem absorb {b : ℝ} (hb : 1 < b) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, overhead n r ≤ (b^r)^n := by
  obtain ⟨r,h⟩ := pow_unbounded_of_one_lt (8:ℝ) hb
  have e : 1 < b^r / 8 := by rw [one_lt_div (by norm_num : (0:ℝ) < 8)]; exact h
  refine ⟨r,by rintro rfl; norm_num at h,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt e).eventually
    (eventually_ge_atTop (4 * moment r ^ 2))] with n hn
  change 4 * moment r ^ 2 ≤ (b^r / 8)^n at hn
  rw [div_pow,le_div_iff₀ (by positivity)] at hn
  rw [overhead,mul_right_comm]
  exact hn

theorem beat {t b : ℝ} (hb : 0 < b) (h : 2*b < 1+15*t^2) :
    ∀ᶠ n : ℕ in atTop,
      (b * (2 * (1+3*(5*t)^2/5)))^n < ((1+3*(5*t)*t)^n / 2)^2 := by
  let v := 1+15*t^2
  have hv : 0 < v := by unfold v; positivity
  have e : 1 < v / (2*b) := (one_lt_div (by positivity)).mpr h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt e).eventually
    (eventually_gt_atTop (4:ℝ))] with n hn
  change 4 < (v / (2*b))^n at hn
  rw [div_pow,lt_div_iff₀ (by positivity)] at hn
  rw [show 1+3*(5*t)^2/5 = v by unfold v; ring,show 1+3*(5*t)*t = v by unfold v; ring,
    show b * (2 * v) = (2*b)*v by ring,mul_pow]
  nlinarith only [mul_lt_mul_of_pos_right hn (pow_pos hv n)]

end Werner.Spin.Limit
