module

public import Solution.SpinMeasure

/-!
# The two exponential rates

The quantum value comes from the second moment of the sign vectors.
The bound on the other side uses an average over cyclic triples at
each site, for an arbitrary fixed tuple of points in the unit ball.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix
namespace Werner.Spin.Limit

abbrev Point := Axis → ℝ
abbrev Points (I : Type) := I → Point

def scalar (t : ℝ) : Letter → ℝ
  | none => 1
  | some _ => t

def coord (z : Point) (d : Axis) : Letter → ℝ
  | none => 1
  | some i => z (axis d i)

variable {I : Type} [Fintype I] [DecidableEq I]

def level (t : ℝ) (x : Word I) : ℝ := ∏ i, scalar t (x i)
def monomial (z : Points I) (d : Directions I) (x : Word I) : ℝ :=
  ∏ i, coord (z i) (d i) (x i)

theorem level_sum (s t : ℝ) :
    (∑ x : Word I, level s x * level t x) = (1+3*s*t)^Fintype.card I := by
  simp only [level,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : I => fun j : Letter => scalar s j * scalar t j)]
  have e : (∑ j : Letter, scalar s j * scalar t j) = 1+3*s*t := by
    rw [Fintype.sum_option]
    simp [scalar,Triple]
    ring
  simp [e]

def cost (s : ℝ) (z : Point) (d : Axis) : ℝ :=
  ∑ x : Letter, (scalar s x * coord z d x) ^ 2

theorem cost_nonneg (s : ℝ) (z : Point) (d : Axis) : 0 ≤ cost s z d :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cost_avg (s : ℝ) {z : Point} (hz : ∑ j, z j ^ 2 ≤ 1) :
    (𝔼 d, cost s z d) ≤ 1+3*s^2/5 := by
  have e (i : Triple) : (𝔼 d, (s * z (axis d i)) ^ 2) ≤ s^2/5 := by
    have k : (𝔼 d, (s * z (axis d i)) ^ 2) = (𝔼 j, (s * z j) ^ 2) :=
      Fintype.expect_equiv (Equiv.addRight (i.castLE (by decide : 3 ≤ 5))) _ _ (fun _ => rfl)
    rw [k,Fintype.expect_eq_sum_div_card]
    simp only [Axis,Fintype.card_fin,Nat.cast_ofNat,mul_pow,← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hz) (by norm_num)
  simp only [cost,Fintype.sum_option,scalar,coord,mul_one,one_pow,
    expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  refine add_le_add le_rfl ((sum_le_sum (fun i _ => e i)).trans_eq ?_)
  simp [Triple]
  ring

def bound (s : ℝ) (z : Points I) (d : Directions I) :=
  2^Fintype.card I * ∑ x, (level s x * monomial z d x)^2

theorem bound_nonneg (s : ℝ) (z : Points I) (d : Directions I) : 0 ≤ bound s z d := by
  unfold bound
  positivity

theorem bound_eq (s : ℝ) (z : Points I) (d : Directions I) :
    bound s z d = 2^Fintype.card I * ∏ i, cost s (z i) (d i) := by
  simp only [bound,level,monomial,cost,Fintype.prod_sum,← prod_mul_distrib,prod_pow]

theorem bound_avg (s : ℝ) {z : Points I} (hz : ∀ i, ∑ j, z i j ^ 2 ≤ 1) :
    (𝔼 d, bound s z d) ≤ (2 * (1+3*s^2/5))^Fintype.card I := by
  have e : (𝔼 d : Directions I, ∏ i, cost s (z i) (d i)) = ∏ i, 𝔼 v, cost s (z i) v := by
    simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum]
    simp [Directions]
  simp only [bound_eq,← mul_expect,e,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ _i : I, (1+3*s^2/5) := by
      apply prod_le_prod
      · intro i _
        exact expect_nonneg fun v _ => cost_nonneg s (z i) v
      · intro i _
        exact cost_avg s (hz i)
    _ = _ := by simp

def payoff (s : ℝ) (d : Directions I) (g h : Seed I) (o : Answer I) (z : Points I) :=
  ∑ x, level s x * test d g h o x * monomial z d x

theorem payoff_moment (s : ℝ) (d : Directions I) (o : Answer I) (z : Points I) (r : ℕ) :
    (𝔼 g, 𝔼 h, payoff s d g h o z ^ (2*r)) ≤ moment r ^ 2 * bound s z d ^ r := by
  let w (x : Word I) := level s x * monomial z d x
  have e (g h : Seed I) : payoff s d g h o z =
      probe g h (mask o.2.1) o.2.2 (pencil d o.1 w) := by
    simp only [payoff,test,pencil,map_sum,map_smul,smul_eq_mul,w]
    exact sum_congr rfl fun _ _ => by ring
  simp only [e]
  exact (probe_moment _ _ (pencil_adj d o.1 w) r).trans_eq (by rw [pencil_sq]; rfl)

def quantum (s t : ℝ) (d : Directions I) (g h : Seed I) :=
  ∑ o, ∑ x, level s x * test d g h o x *
    (level t x / 4^Fintype.card I * (effect d g h o * word d x).trace.re)

theorem quantum_avg (s t : ℝ) (d : Directions I) :
    (𝔼 g, 𝔼 h, quantum s t d g h) = (1+3*s*t)^Fintype.card I / 2 := by
  have e (g h : Seed I) : quantum s t d g h =
      ∑ x, (level s x * level t x / 4^Fintype.card I) *
        (∑ o, test d g h o x * (effect d g h o * word d x).trace.re) := by
    rw [quantum,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [e,expect_sum_comm univ (univ : Finset (Word I)),← mul_expect,test_trace]
  rw [← level_sum (I := I),Finset.sum_div]
  exact sum_congr rfl fun _ _ => by field_simp

end Werner.Spin.Limit
