module

public import Solution.Matching.Game
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local changes of score coordinates

Each leg has a fresh random choice of coordinates. A whole-setting
response may use them all. The bound involves the mean length after
pulling a single test vector back through the change of coordinates.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix

namespace Werner.Matching.Game

variable {k : ℕ} {C L Z X Y : Type} [Fintype C] [Fintype L] [Fintype Z]
    [Fintype X] [Fintype Y]

abbrev Change (Z C L : Type) := Z → C → L → ℝ

def transfer (D : Change Z C L) (z : Z) (h : C → ℂ) (j : L) :=
  ∑ c, (D z c j:ℂ) * h c

def LengthBound (D : Change Z C L) (B : ℝ) :=
  ∀ h, (𝔼 z, Real.sqrt (sizeSq (transfer D z h))) ≤ B * Real.sqrt (sizeSq h)

def combine (D : Change Z C L) (z : Fin k → Z) (R : (Fin k → L) → ℝ) (c : Fin k → C) :=
  ∑ a, R a * ∏ i, D (z i) (c i) (a i)

def change (D : Change Z C L) (F : Score k X Y L) :
    Score k ((Fin k → Z) × X) Y C := fun ⟨z,x⟩ y => combine D z (F x y)

omit [Fintype Z] in
theorem combine_eval (D : Change Z C L) (z : Fin k → Z) (R : (Fin k → L) → ℝ)
    (h : Fin k → C → ℂ) :
    ev (liftReal (combine D z R)) h = ev (liftReal R) (fun i => transfer D (z i) (h i)) := by
  simp only [ev,dotProduct,pureTest,liftReal,combine,transfer,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_prod,Finset.sum_mul,Fintype.prod_sum,
    Finset.mul_sum,prod_mul_distrib,mul_assoc]
  rw [sum_comm]

omit [Fintype C] [Fintype Z] in
theorem combine_mean (D : Change Z C L) (z : Fin k → Z) (F : Score k X Y L)
    (p : X → Y → ℝ) (c : Fin k → C) :
    (𝔼 x, ∑ y, p x y * combine D z (F x y) c) = combine D z (decode F p) c := by
  simp only [combine,decode,Finset.mul_sum,sum_comm (s:=(univ : Finset Y))
    (t:=(univ : Finset (Fin k → L))),expect_sum_comm univ (univ : Finset (Fin k → L)),
    expect_mul,Finset.sum_mul,mul_assoc]

theorem change_eval (D : Change Z C L) (F : Score k X Y L)
    (p : (Fin k → Z) × X → Y → ℝ) (h : Fin k → C → ℂ) :
    ev (liftReal (decode (change D F) p)) h =
      𝔼 z : Fin k → Z, ev (liftReal (decode F (fun x => p (z,x))))
        (fun i => transfer D (z i) (h i)) := by
  have e (c) : decode (change D F) p c =
      𝔼 z : Fin k → Z, combine D z (decode F (fun x => p (z,x))) c := by
    rw [decode,avg_pair]
    exact expect_congr rfl fun z _ => combine_mean D z F (fun x => p (z,x)) c
  simp only [← combine_eval]
  simp only [ev,dotProduct,liftReal,e,Complex.ofReal_expect,expect_mul,
    expect_sum_comm]

theorem norm_mean_le (f : X → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  simp only [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private theorem norm_ev {R : (Fin k → L) → ℝ} {V : ℝ}
    (hR : (∑ i, R i ^ 2) ≤ V) (h : Fin k → L → ℂ) :
    ‖ev (liftReal R) h‖ ≤ Real.sqrt V * ∏ i, Real.sqrt (sizeSq (h i)) := by
  have e := trivial_bound (liftReal R) h
  rw [lift_size,Complex.normSq_eq_norm_sq] at e
  refine (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans e)).mpr e |>.trans ?_
  rw [Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sqrt_prod _ (fun i _ => sizeSq_nonneg (h i))]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR) (prod_nonneg fun _ _ => by positivity)

theorem LengthBound.expand {D : Change Z C L} {B V : ℝ} (hD : LengthBound D B)
    (hv : 0 ≤ V) {F : Score k X Y L}
    (hF : ∀ p : X → Y → ℝ, (∀ x, Prob (p x)) → (∑ a, decode F p a ^ 2) ≤ V) :
    ProductBound (change D F) (V * (B^2)^k) := by
  intro p hp h
  rw [change_eval,Complex.normSq_eq_norm_sq]
  have bound : (𝔼 z : Fin k → Z, ‖ev (liftReal (decode F (fun x => p (z,x))))
      (fun i => transfer D (z i) (h i))‖) ≤
      Real.sqrt V * ∏ i, (B * Real.sqrt (sizeSq (h i))) := by
    refine (expect_le_expect fun z _ => norm_ev (hF _ (fun x => hp (z,x))) _).trans ?_
    rw [← mul_expect,avg_prod (fun i z => Real.sqrt (sizeSq (transfer D z (h i))))]
    exact mul_le_mul_of_nonneg_left (prod_le_prod
      (fun _ _ => expect_nonneg fun _ _ => Real.sqrt_nonneg _) (fun i _ => hD (h i)))
        (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_mean_le _).trans bound) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hv,← Finset.prod_pow]
  simp only [mul_pow,Real.sq_sqrt (sizeSq_nonneg _),prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,mul_assoc]

end Werner.Matching.Game
