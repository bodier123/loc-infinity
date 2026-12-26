module

public import Solution.Repetition.Payoff
public import Werner.Bell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Nonnegative tests for finite behaviors
-/

@[expose] public noncomputable section
open Finset
open scoped BigOperators
namespace Werner.Repetition

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem nonneg (P : QIT.Bell.Behavior X Y A B) : ∀ z, 0 ≤ P.realTable z := by
  rintro ⟨a,b,x,y⟩
  exact (P.prob a b x y).property

theorem norm (P : QIT.Bell.Behavior X Y A B) :
    ∀ x y, ∑ a, ∑ b, P.realTable (a,b,x,y) = 1 := by
  intro x y
  simp only [QIT.Bell.Behavior.realTable,← NNReal.coe_sum,P.sum_prob,NNReal.coe_one]

theorem weighted_score (p f : Behavior X Y A B) :
    (Fintype.card X : ℝ) * Fintype.card Y * payoff p f = score p f := by
  rw [payoff,mul_assoc,mul_expect,← card_univ,← card_univ,card_mul_expect]
  unfold score rowScore
  apply sum_congr rfl
  intro x _
  rw [card_mul_expect,sum_comm]

variable [DecidableEq A] [DecidableEq B]

theorem payoff_det (d : Table X Y A B) (f : Behavior X Y A B) :
    payoff (QIT.Bell.deterministicBehavior d).realTable f =
    𝔼 x, 𝔼 y, f (d.1 x,d.2 y,x,y) := by
  have h : (QIT.Bell.deterministicBehavior d).realTable = deterministic d := by
    unfold deterministic
    congr 2 <;> exact Subsingleton.elim _ _
  rw [h]
  simp [payoff,deterministic_apply,ite_mul]

theorem payoff_local {P : QIT.Bell.Behavior X Y A B} (h : QIT.Bell.IsLocal P)
    {f : Behavior X Y A B} {u : ℝ}
    (hv : ∀ d : Table X Y A B, (𝔼 x, 𝔼 y, f (d.1 x,d.2 y,x,y)) ≤ u) :
    payoff P.realTable f ≤ u := by
  obtain ⟨I,hI,w,d,hw,hn,hp⟩ := h
  have e : payoff P.realTable f =
      ∑ i, w i * payoff (QIT.Bell.deterministicBehavior (d i)).realTable f := by
    rw [hp]
    unfold payoff
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
    simp only [mul_expect,mul_sum]
    rw [← expect_sum_comm]
    apply expect_congr rfl
    intro x _
    rw [← expect_sum_comm]
    apply expect_congr rfl
    intro y _
    rw [sum_comm (s:= (univ : Finset I))]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s:= (univ : Finset I))]
  rw [e]
  calc
    _ ≤ ∑ i, w i * u := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((payoff_det _ _).le.trans (hv _)) (hw i)
    _ = u := by rw [← sum_mul,hn,one_mul]

variable [Nonempty X] [Nonempty Y]

theorem separating {P : QIT.Bell.Behavior X Y A B} (h : ¬ QIT.Bell.IsLocal P) :
    ∃ (f : Behavior X Y A B) (v : ℝ), (∀ z, 0 ≤ f z) ∧ v < payoff P.realTable f ∧
      ∀ (F : X → A) (G : Y → B), (𝔼 x, 𝔼 y, f (F x,G y,x,y)) ≤ v := by
  classical
  have he : ∃ (g : Behavior X Y A B) (u : ℝ),
      (∀ d : Table X Y A B, score (deterministic d) g ≤ u) ∧ u < score P.realTable g := by
    by_contra! no
    exact h ((local_iff P).mp (local_of_tests _ no))
  obtain ⟨g,u,hd,hg⟩ := he
  let c := (Fintype.card X : ℝ) * Fintype.card Y
  let b := ∑ z, |g z|
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun z => g z + b,u / c + b,fun z => ?_,?_,fun F G => ?_⟩
  · have hb : |g z| ≤ b := single_le_sum (f:=fun z => |g z|) (fun _ _ => abs_nonneg _) (mem_univ z)
    linarith [neg_le_abs (g z)]
  · rw [payoff_add,payoff_const (norm P),add_lt_add_iff_right,div_lt_iff₀ hc,mul_comm]
    exact hg.trans_eq (weighted_score _ _).symm
  · simp only [expect_add_distrib,expect_const univ_nonempty,add_le_add_iff_right]
    rw [le_div_iff₀ hc,mul_comm]
    have hi := hd (F,G)
    rw [score_det] at hi
    unfold c
    rw [mul_assoc,mul_expect,← card_univ,← card_univ,card_mul_expect]
    simp only [card_mul_expect]
    exact hi

end Werner.Repetition
