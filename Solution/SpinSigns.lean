module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite moment bounds

Independent signs on a finite set give the Hilbert–Schmidt norm in
second moment. The even moment loss is uniform in the dimension.
-/
@[expose] public noncomputable section

open Finset
open scoped BigOperators
namespace Werner.Spin.Limit

variable {H K : Type} [Fintype H] [Fintype K]

theorem jensen {m : ℕ} (hm : Even m) {p : H → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) (f : H → ℝ) :
    (∑ x, p x * f x)^m ≤ ∑ x, p x * (f x)^m := by
  simpa only [smul_eq_mul] using (hm.convexOn_pow (𝕜 := ℝ)).map_sum_le
    (p := f) (fun i _ => hp i) ht (fun _ _ => Set.mem_univ _)

theorem jensen_avg [Nonempty H] {m : ℕ} (hm : Even m) (f : H → ℝ) :
    (𝔼 x, f x)^m ≤ 𝔼 x, (f x)^m := by
  have e : ∑ _x : H, (1:ℝ) / Fintype.card H = 1 := by
    have hc : (Fintype.card H : ℝ) ≠ 0 := by positivity
    simp [hc]
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv,one_mul,← Finset.sum_mul,
    mul_comm (Fintype.card H : ℝ)⁻¹] using jensen hm (fun _ => by positivity) e f

private theorem difference_bound (x y : ℝ) (m : ℕ) :
    |x^(m+1)-y^(m+1)| ≤ (m+1:ℝ) * |x-y| * max |x| |y| ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u := max |x| |y|
    have hx : |x| ≤ u := le_max_left _ _
    have hy : |y| ≤ u := le_max_right _ _
    have hu : 0 ≤ u := (abs_nonneg _).trans hx
    rw [pow_succ x (m+1),pow_succ y (m+1)]
    refine (abs_sub_le _ (y^(m+1)*x) _).trans ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_pow]
    refine (add_le_add (mul_le_mul ih hx (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _))).trans_eq ?_
    dsimp [u]
    push_cast
    ring

def eps (v : Bool) : ℝ := if v then -1 else 1

@[simp] theorem eps_sq (v : Bool) : eps v ^ 2 = 1 := by cases v <;> simp [eps]
@[simp] theorem eps_abs (v : Bool) : |eps v| = 1 := by cases v <;> simp [eps]
@[simp] theorem eps_not (v : Bool) : eps (!v) = -eps v := by cases v <;> simp [eps]

abbrev Signs (H : Type) := H → Bool

variable [DecidableEq H]

def flip (i : H) (g : Signs H) (j : H) := if j = i then !(g j) else g j

omit [Fintype H] in
@[simp] theorem flip_same (g : Signs H) (i : H) : flip i g i = !(g i) := by simp [flip]

theorem avg_flip (i : H) (F : Signs H → ℝ) :
    𝔼 g, F (flip i g) = 𝔼 g, F g := by
  have h : Function.Involutive (flip i) := by
    intro x
    funext j
    by_cases e : j = i <;> simp [flip,e]
  exact Fintype.expect_equiv h.toPerm _ _ fun _ => rfl

theorem eps_pair (i j : H) :
    𝔼 g : Signs H, eps (g i) * eps (g j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · simp [h,← sq]
  · rw [if_neg h]
    have e := avg_flip i (fun g => eps (g i) * eps (g j))
    simp [flip,Ne.symm h,expect_neg_distrib] at e
    linarith

def series (a : H → ℝ) (g : Signs H) := ∑ i, a i * eps (g i)

theorem flip_series (i : H) (a : H → ℝ) (g : Signs H) :
    series a g - series a (flip i g) = 2 * a i * eps (g i) := by
  rw [series,series,← sum_sub_distrib,sum_eq_single i]
  · simp only [flip_same,eps_not]
    ring
  · intro j _ h
    simp [flip,h]
  · simp

theorem series_sq (a : H → ℝ) :
    𝔼 g, (series a g)^2 = ∑ i, (a i)^2 := by
  simp only [series,sq,Finset.sum_mul,expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum,expect_sum_comm]
  have e (j : H) : (𝔼 g : Signs H, a i * eps (g i) * (a j * eps (g j))) =
      a i * a j * (if i = j then 1 else 0) := by
    rw [← eps_pair,mul_expect]
    exact expect_congr rfl fun g _ => by ring
  simp [e]

def moment : ℕ → ℝ
  | 0 => 1
  | r+1 => 2 * (2*(r:ℝ)+1) * moment r

theorem moment_pos (r : ℕ) : 0 < moment r := by
  induction r with
  | zero => simp [moment]
  | succ r ih => rw [moment]; positivity

private theorem step_aux {m : ℕ} (hm : Even m) (a : H → ℝ) (i : H) (g : Signs H) :
    a i * eps (g i) * ((series a g)^(m+1) - (series a (flip i g))^(m+1)) ≤
      2 * (m+1:ℝ) * a i ^ 2 * ((series a g)^m + (series a (flip i g))^m) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (difference_bound _ _ m) (abs_nonneg _)).trans ?_
  rw [flip_series,abs_mul,abs_mul,abs_mul,eps_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi (x y : ℝ) : max |x| |y| ^ m ≤ x^m + y^m := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h,hm.pow_abs]
      exact le_add_of_nonneg_left (hm.pow_nonneg _)
    · rw [max_eq_left h,hm.pow_abs]
      exact le_add_of_nonneg_right (hm.pow_nonneg _)
  rw [show (a i)^2 = |a i|^2 from (sq_abs _).symm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi _ _) (by positivity :
    0 ≤ 2 * (m+1:ℝ) * |a i| ^ 2))
  ring_nf
  exact le_rfl


private theorem step {m : ℕ} (hm : Even m) (a : H → ℝ) (i : H) :
    (𝔼 g : Signs H, a i * eps (g i) * (series a g)^(m+1)) ≤
      2 * (m+1:ℝ) * a i ^ 2 * (𝔼 g, (series a g)^m) := by
  have e := avg_flip i (fun g => a i * eps (g i) * (series a g)^(m+1))
  simp only [flip_same,eps_not,mul_neg,neg_mul,expect_neg_distrib] at e
  have h := expect_le_expect (s := univ) fun g _ => step_aux hm a i g
  simp only [mul_sub,expect_sub_distrib,← mul_expect univ _
    (2 * (m+1:ℝ) * a i ^ 2),expect_add_distrib] at h
  rw [avg_flip i (fun g => (series a g)^m)] at h
  linarith only [e,h]

theorem series_moment (r : ℕ) (a : H → ℝ) :
    (𝔼 g, (series a g)^(2*r)) ≤ moment r * (∑ i, (a i)^2)^r := by
  induction r with
  | zero => simp [moment]
  | succ r ih =>
    calc
      _ = ∑ i, 𝔼 g : Signs H, a i * eps (g i) * (series a g)^(2*r+1) := by
        rw [← expect_sum_comm]
        refine expect_congr rfl fun g _ => ?_
        rw [← Finset.sum_mul,← series,show 2*(r+1)=2*r+1+1 by omega,pow_succ]
        exact mul_comm _ _
      _ ≤ ∑ i, 2 * (↑(2*r:ℕ)+1:ℝ) * a i ^ 2 * (𝔼 g, (series a g)^(2*r)) :=
        sum_le_sum fun i _ => step (even_two_mul r) a i
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
        rw [moment,pow_succ]
        push_cast
        ring


variable [DecidableEq K]

def pair (A : H → K → ℝ) (g : Signs H) (h : Signs K) :=
  series (fun i => series (A i) h) g

theorem pair_sq (A : H → K → ℝ) :
    𝔼 g, 𝔼 h, pair A g h ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [expect_comm]
  simp only [pair,series_sq,expect_sum_comm]

omit [DecidableEq H] in
private theorem row_bound (r : ℕ) (A : H → K → ℝ) :
    (𝔼 h, (∑ i, series (A i) h ^ 2)^r) ≤ moment r * (∑ i, ∑ j, A i j ^ 2)^r := by
  let d (i : H) := ∑ j, A i j ^ 2
  let D := ∑ i, d i
  have hd (i : H) : 0 ≤ d i := sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := sum_nonneg fun i _ => hd i
  have zero_row (i : H) (he : d i = 0) (h : Signs K) : series (A i) h = 0 := by
    have z : ∀ j, A i j = 0 := fun j => sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).mp he j (mem_univ j))
    simp [series,z]
  change _ ≤ moment r * D^r
  rcases hD.eq_or_lt with e | hD
  · have z (i : H) : d i = 0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => hd i)).mp e.symm i (mem_univ _)
    simp only [fun i => zero_row i (z i),zero_pow (by decide : 2 ≠ 0),sum_const_zero,
      Fintype.expect_const,← e]
    cases r <;> simp [moment]
  let p (i : H) := d i / D
  have hp (i : H) : 0 ≤ p i := div_nonneg (hd i) hD.le
  have hp1 : ∑ i, p i = 1 := by
    simp only [p,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hD.ne'
  let v (i : H) (h : Signs K) := series (A i) h ^ 2 / d i
  have bound (h : Signs K) :
      (∑ i, series (A i) h ^ 2)^r ≤ D^r * ∑ i, p i * (v i h)^r := by
    have hsum : (∑ i, series (A i) h ^ 2) = D * ∑ i, p i * v i h := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp [p,v]
      rcases (hd i).eq_or_lt with e | e
      · rw [zero_row i e.symm,← e]
        simp
      · field_simp
    rw [hsum,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) r).map_sum_le
      (p := fun i => v i h) (fun i _ => hp i) hp1
      (fun i _ => show 0 ≤ v i h from div_nonneg (sq_nonneg _) (hd i))
  have hm : 0 < moment r := moment_pos r
  refine (expect_le_expect fun h _ => bound h).trans ?_
  rw [← mul_expect,expect_sum_comm,mul_comm (moment r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (show (∑ i, p i * moment r) = moment r by rw [← sum_mul,hp1,one_mul]).le
  refine sum_le_sum fun i _ => ?_
  rw [← mul_expect]
  rcases (hd i).eq_or_lt with e | e
  · simp [p,← e]
  · apply mul_le_mul_of_nonneg_left _ (hp i)
    simp only [v,div_pow,← pow_mul,← expect_div]
    exact (div_le_iff₀ (pow_pos e r)).mpr (series_moment r (A i))

theorem pair_moment (r : ℕ) (A : H → K → ℝ) :
    (𝔼 g, 𝔼 h, pair A g h ^ (2*r)) ≤ moment r ^ 2 * (∑ i, ∑ j, A i j ^ 2)^r := by
  rw [expect_comm]
  refine (expect_le_expect fun h _ => series_moment r (fun i => series (A i) h)).trans ?_
  rw [← mul_expect,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (row_bound r A) (moment_pos r).le

end Werner.Spin.Limit
