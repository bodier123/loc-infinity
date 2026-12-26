module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Solution.Repetition.Rectangle
public import Solution.Matching.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Elementary exponential bounds for finite alphabets
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators
namespace Werner.Repetition

variable {D U V : Type} [Fintype D] [Fintype U] [Fintype V]

theorem small_exp (h : D → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ s q : ℝ, 0 < s ∧ 0 < q ∧ q < 1 ∧
      ∀ z, Real.exp (s * h z) ≤ q + s * (h z + d) := by
  let e := min (d/2) (1/2)
  let b := 1 + ∑ z, |h z|
  have he : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1/2 := min_le_right _ _
  have he2 : 2*e ≤ d := by linarith [show e ≤ d/2 from min_le_left _ _]
  have hb : 1 ≤ b := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hb' : 0 < b := by linarith
  let s := e / b^2
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s*b^2 = e := div_mul_cancel₀ e (by positivity)
  have hs2 : s ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hb) hs.le]
  refine ⟨s,1-s*e,hs,by nlinarith,by nlinarith,fun z => ?_⟩
  have hz : |h z| ≤ b :=
    (single_le_sum (s:=univ) (f:=fun z => |h z|) (fun _ _ => abs_nonneg _) (mem_univ z)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hx : |s * h z| ≤ 1 := by
    rw [abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left hz hs.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (show b ≤ b^2 by nlinarith) hs.le]
  have hy : (s * h z)^2 ≤ s*e := by
    rw [mul_pow,← hs1,← mul_assoc,← pow_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hw := (le_abs_self _).trans ((Real.abs_exp_sub_one_sub_id_le hx).trans hy)
  nlinarith [mul_le_mul_of_nonneg_left he2 hs.le]

theorem root_constant {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^m = q := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨q^((m:ℝ)⁻¹), Real.rpow_pos_of_pos hq _, Real.rpow_lt_one hq.le hq1 (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast hq.le, inv_mul_cancel₀ h.ne', Real.rpow_one]

/-- If the empirical mean on a set is high, its cardinality is exponentially small.
The score used in each coordinate may differ. -/
theorem rare [Nonempty U] [Nonempty V] {N : ℕ}
    (r : Finset ((Fin N → U) × (Fin N → V))) (hr : r.Nonempty)
    (h : Fin N → U → V → ℝ)
    {s q : ℝ} (hs : 0 < s)
    (hm : ∀ j, (𝔼 x, 𝔼 y, Real.exp (s * h j x y)) ≤ q)
    (he : 0 ≤ 𝔼 w ∈ r, ∑ j, h j (w.1 j) (w.2 j)) :
    (r.card:ℝ) ≤ (Fintype.card ((Fin N → U) × (Fin N → V)):ℝ) * q^N := by
  let g (w : (Fin N → U) × (Fin N → V)) := Real.exp (s * ∑ j, h j (w.1 j) (w.2 j))
  have hl : 1 ≤ 𝔼 w ∈ r, g w := by
    have l := expect_le_expect (s:=r)
      fun w _ => Real.add_one_le_exp (s * ∑ j, h j (w.1 j) (w.2 j))
    rw [expect_add_distrib,expect_const hr,← mul_expect] at l
    exact (le_add_of_nonneg_left (mul_nonneg hs.le he)).trans l
  have hp (w : (Fin N → U) × (Fin N → V)) :
      g w = ∏ j, Real.exp (s * h j (w.1 j) (w.2 j)) := by
    unfold g
    rw [← Real.exp_sum,← mul_sum]
  have hu : (𝔼 w, g w) ≤ q^N := by
    rw [Matching.avg_pair]
    simp only [hp]
    have h1 (x : Fin N → U) :
        (𝔼 y : Fin N → V, ∏ j, Real.exp (s * h j (x j) (y j))) =
          ∏ j, 𝔼 y, Real.exp (s * h j (x j) y) :=
      Matching.avg_prod (fun j y => Real.exp (s * h j (x j) y))
    simp only [h1]
    rw [Matching.avg_prod (fun j x => 𝔼 y, Real.exp (s * h j x y))]
    refine (prod_le_prod (fun i _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => hm i)).trans_eq ?_
    simp
  calc
    (r.card : ℝ) ≤ r.card * (𝔼 w ∈ r, g w) := le_mul_of_one_le_right (by positivity) hl
    _ ≤ ((univ : Finset ((Fin N → U) × (Fin N → V))).card:ℝ) * (𝔼 w, g w) := by
      rw [card_mul_expect,card_mul_expect]
      exact sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    _ ≤ _ := by rw [card_univ]; exact mul_le_mul_of_nonneg_left hu (by positivity)

end Werner.Repetition
