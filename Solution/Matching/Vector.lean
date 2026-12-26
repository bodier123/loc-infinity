module

public import Solution.Matching.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Vector bound for an arbitrary response to both sign vectors

Use the same moment estimate as for the one-sided sign experiment,
now testing against an arbitrary real vector of word coefficients.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix

namespace Werner.Spin.Detector
open Limit
open Werner.Matching (Prob)

abbrev Choice (I : Type) := Seed I → Seed I → Answer I → ℝ

variable {I : Type} [Fintype I] [DecidableEq I]

def raw (d : Directions I) (p : Choice I) (x : Word I) :=
  𝔼 g, 𝔼 h, ∑ o, p g h o * test d g h o x

def against (d : Directions I) (w : Word I → ℝ) (g h : Seed I) (o : Answer I) :=
  probe g h (mask o.2.1) o.2.2 (pencil d o.1 w)

theorem against_raw (d : Directions I) (p : Choice I) (w : Word I → ℝ) :
    (𝔼 g, 𝔼 h, ∑ o, p g h o * against d w g h o) = ∑ x, raw d p x * w x := by
  simp only [raw,against,pencil,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,
    sum_comm (s:=(univ : Finset (Answer I))) (t:=(univ : Finset (Word I))),
    expect_sum_comm univ (univ : Finset (Word I)),expect_mul,Finset.sum_mul,test]
  exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem raw_moment (d : Directions I) {p : Choice I} (hp : ∀ g h, Prob (p g h))
    (w : Word I → ℝ) (r : ℕ) :
    (∑ x, raw d p x * w x)^(2*r) ≤
      overhead (Fintype.card I) r * (2^Fintype.card I * ∑ x, w x^2)^r := by
  let f (g h : Seed I) := ∑ o, p g h o * against d w g h o
  have le (g h) : f g h ^ (2*r) ≤ ∑ o, against d w g h o ^ (2*r) := by
    refine (jensen (even_two_mul r) (hp g h).1 (hp g h).2 (against d w g h)).trans ?_
    refine sum_le_sum fun o ho => mul_le_of_le_one_left ((even_two_mul r).pow_nonneg _) ?_
    exact (single_le_sum (f:=p g h) (fun i _ => (hp g h).1 i) ho).trans_eq (hp g h).2
  rw [← against_raw]
  calc
    _ ≤ 𝔼 g, (𝔼 h, f g h)^(2*r) := jensen_avg (even_two_mul r) _
    _ ≤ 𝔼 g, 𝔼 h, f g h^(2*r) := expect_le_expect fun _ _ => jensen_avg (even_two_mul r) _
    _ ≤ 𝔼 g, 𝔼 h, ∑ o, against d w g h o^(2*r) :=
      expect_le_expect fun g _ => expect_le_expect fun h _ => le g h
    _ ≤ ∑ _o : Answer I, moment r^2 * (2^Fintype.card I * ∑ x, w x^2)^r := by
      simp only [expect_sum_comm]
      refine sum_le_sum fun o _ => ?_
      exact (probe_moment _ _ (pencil_adj d o.1 w) r).trans_eq (by rw [pencil_sq])
    _ = _ := by
      rw [sum_const,card_univ,answer_card,nsmul_eq_mul,overhead]
      push_cast
      ring

theorem raw_size (d : Directions I) {p : Choice I} (hp : ∀ g h, Prob (p g h))
    {b : ℝ} (hb : 0 ≤ b) {r : ℕ} (hr : r ≠ 0)
    (hc : overhead (Fintype.card I) r ≤ (b^r)^Fintype.card I) :
    (∑ x, raw d p x ^ 2) ≤ (2*b)^Fintype.card I := by
  let z := ∑ x, raw d p x ^ 2
  have hn : 0 ≤ z := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with e|e
  · change z ≤ _
    rw [← e]; positivity
  apply le_of_mul_le_mul_left _ e
  have h := raw_moment d hp (raw d p) r
  simp only [← sq] at h
  rw [show z = ∑ x, raw d p x ^ 2 from rfl,← sq]
  apply le_of_pow_le_pow_left₀ hr (by positivity)
  rw [← pow_mul]
  exact h.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by
    rw [pow_right_comm b]; simp only [mul_pow]; ring))

theorem doubled_size (d : Directions I) {p : Choice I} (hp : ∀ g h, Prob (p g h))
    {b : ℝ} (hb : 0 ≤ b) {r : ℕ} (hr : r ≠ 0)
    (hc : overhead (Fintype.card I) r ≤ (b^r)^Fintype.card I) :
    (∑ x, (𝔼 g, 𝔼 h, ∑ o, p g h o * (2 * test d g h o x)) ^ 2) ≤
      4*(2*b)^Fintype.card I := by
  simp only [mul_left_comm (p _ _ _) 2,← Finset.mul_sum,← mul_expect,mul_pow _ _ 2,
    show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (raw_size d hp hb hr hc) (by norm_num)

end Werner.Spin.Detector
