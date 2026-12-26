module

public import Solution.Repetition.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The joint law of one experiment and its independent repetitions
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators
namespace Werner.Repetition

variable {X Y A B : Type} {N : ℕ}

abbrev ArrayLaw (X Y A B : Type) := A × B × X × Y → ℝ

def iid (p : ArrayLaw X Y A B) (N : ℕ) :
    ArrayLaw (Word N X) (Word N Y) (Word N A) (Word N B) :=
  fun (a,b,x,y) => ∏ j, p (a j,b j,x j,y j)

def gate (f : ArrayLaw X Y A B) (t : ℝ) (N : ℕ) :
    ArrayLaw (Word N X) (Word N Y) (Word N A) (Word N B) :=
  fun (a,b,x,y) => hit f t a b x y

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def payoff (p f : ArrayLaw X Y A B) : ℝ :=
  𝔼 x, 𝔼 y, ∑ a, ∑ b, p (a,b,x,y) * f (a,b,x,y)

omit [Fintype X] [Fintype Y] in
theorem product_mass (p : ArrayLaw X Y A B) (x : Word N X) (y : Word N Y) :
    ∑ a : Word N A, ∑ b : Word N B, iid p N (a,b,x,y) =
      ∏ j, ∑ a, ∑ b, p (a,b,x j,y j) := by
  classical
  simp only [iid,Fintype.prod_sum]

theorem product_payoff (p f : ArrayLaw X Y A B) (N : ℕ) :
    payoff (iid p N) (iid f N) = payoff p f ^ N := by
  let g := fun z => p z * f z
  have eq (x : Word N X) (y : Word N Y) :
      (∑ a : Word N A, ∑ b : Word N B, iid p N (a,b,x,y) * iid f N (a,b,x,y)) =
      ∏ j, ∑ a, ∑ b, g (a,b,x j,y j) := by
    rw [← product_mass g]
    simp only [iid,g,prod_mul_distrib]
  have e (x : Word N X) :
      (𝔼 y : Word N Y, ∏ j, ∑ a, ∑ b, g (a,b,x j,y j)) =
         ∏ j, 𝔼 y, ∑ a, ∑ b, g (a,b,x j,y) :=
    Matching.avg_prod (fun j y => ∑ a, ∑ b, g (a,b,x j,y))
  unfold payoff
  simp only [eq,e]
  rw [Matching.avg_prod (fun (_ : Fin N) x => 𝔼 y, ∑ a, ∑ b, g (a,b,x,y))]
  simp only [prod_const,card_univ,Fintype.card_fin,g]

theorem payoff_mono {p f g : ArrayLaw X Y A B} (hp : ∀ z, 0 ≤ p z) (h : ∀ z, f z ≤ g z) :
    payoff p f ≤ payoff p g :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (hp _)

theorem payoff_add (p f g : ArrayLaw X Y A B) :
    payoff p (fun z => f z + g z) = payoff p f + payoff p g := by
  simp only [payoff,mul_add,sum_add_distrib,expect_add_distrib]

theorem payoff_smul (p f : ArrayLaw X Y A B) (q : ℝ) :
    payoff p (fun z => q * f z) = q * payoff p f := by
  unfold payoff
  simp only [mul_expect,mul_sum]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Nonempty X] [Nonempty Y]

theorem payoff_const {p : ArrayLaw X Y A B} (hn : ∀ x y, ∑ a, ∑ b, p (a,b,x,y) = 1)
    (c : ℝ) : payoff p (fun _ => c) = c := by
  simp only [payoff,← sum_mul,hn,one_mul,expect_const univ_nonempty]

theorem low_tail {p : ArrayLaw X Y A B} (hp : ∀ z, 0 ≤ p z)
    (hn : ∀ x y, ∑ a, ∑ b, p (a,b,x,y) = 1)
    (f : ArrayLaw X Y A B) {t : ℝ} (ht : t < payoff p f) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ N : ℕ,
      payoff (iid p N) (fun z => 1 - gate f t N z) ≤ q^N := by
  obtain ⟨s,q,hs,hq,hq1,he⟩ := small_exp (fun z => t - f z) (sub_pos.mpr ht)
  let g (z) := Real.exp (s * (t - f z))
  have hg : payoff p g ≤ q := by
    refine (payoff_mono hp he).trans ?_
    rw [payoff_add,payoff_smul,payoff_add,payoff_const hn,payoff_const hn]
    simp only [sub_eq_add_neg,← neg_one_mul (f _)]
    rw [payoff_add,payoff_const hn,payoff_smul]
    linarith
  have h0 : 0 ≤ payoff p g :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (hp _) (Real.exp_pos _).le
  refine ⟨q,hq,hq1,fun N => ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ h0 hg N)
  rw [← product_payoff]
  apply payoff_mono
  · rintro ⟨a,b,x,y⟩
    exact prod_nonneg fun _ _ => hp _
  rintro ⟨a,b,x,y⟩
  simp only [iid,g,gate,hit,← Real.exp_sum,← mul_sum,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split
  · rw [sub_self]
    exact (Real.exp_pos _).le
  · rename_i h
    rw [sub_zero,Real.one_le_exp_iff]
    exact mul_nonneg hs.le (sub_nonneg.mpr (not_le.mp h).le)

end Werner.Repetition
