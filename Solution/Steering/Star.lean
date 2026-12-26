module

public import Solution.Steering.Positions
public import Solution.Matching.Clean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite star bound from two ordinary tables

The center sees the addresses of all leaves. The other table has no
factorization constraint. Only the mean payoff for injective samples
is used in the hypothesis.
-/

@[expose] public noncomputable section
open Finset Function
open scoped BigOperators
namespace Werner.Steering
open Matching

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty A] {n : ℕ}

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X] [Nonempty A] in
theorem mean_select {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] [Nonempty X]
    {s : J → I} (hs : Injective s) (f : (J → X) → ℝ) :
    (𝔼 u, f (u ∘ s)) = 𝔼 x, f x := by
  have e := plant_equiv hs (fun u (_ : J → X) => f (u ∘ s))
  simpa only [plant_at hs,expect_const univ_nonempty] using e.symm

theorem finite_star (F : (Fin n → X) → (Fin n → A) → (Y → B) → ℝ)
    (h : ∀ d, ∀ p : Fin n → X → A → ℝ, (∀ i x, Prob (p i x)) →
      0 ≤ ∑ x, ∑ a, (∏ i, p i (x i) (a i)) * F x a d)
    {U : ℝ}
    (play : ∀ (m : ℕ) [NeZero m], ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ)
      (T : Ω → (Fin m → X) → Fin m → A) (D : Ω → (Fin n → Fin m) → Y → B),
      Prob w ∧ ∀ s, Injective s →
        (𝔼 u, ∑ j, w j * F (u ∘ s) (T j u ∘ s) (D j s)) = U) :
    0 ≤ U := by
  classical
  by_contra! hu
  let ε := -U/3
  have he : 0 < ε := by unfold ε; linarith
  let C := ∑ x, ∑ a, ∑ d, |F x a d|
  have hc : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _
  have hF (x a d) : |F x a d| ≤ C :=
    (single_le_sum (f:=fun z => |F x a z|) (fun _ _ => abs_nonneg _) (mem_univ d)).trans
    ((single_le_sum (f:=fun y => ∑ z, |F x y z|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)).trans
    (single_le_sum (f:=fun u => ∑ y, ∑ z, |F u y z|)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)))
  obtain ⟨a,ha⟩ := Address.sampled X A n hc he
  obtain ⟨b,hb⟩ := Game.remove_collisions (Fin n) (abs_nonneg U) he
  let m := a+b+1
  have hm : 0 < m := Nat.succ_pos _
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨Ω,_,w,T,D,hw,good⟩ := play m
  let G (j : Ω) (s : Fin n → Fin m) (x : Fin n → X) (a : Fin n → A) :=
    if Injective s then -F x a (D j s) else 0
  have up (j : Ω) : (𝔼 u, 𝔼 s, G j s (u ∘ s) (T j u ∘ s)) ≤ ε := by
    refine ha (Fin m) (by rw [Fintype.card_fin]; unfold m; omega) (T j) (G j)
      (fun s x y => ?_) (fun s p hp => ?_)
    · by_cases hs : Injective s
      · simpa only [G,if_pos hs,abs_neg] using hF x y (D j s)
      · simpa [G,hs] using hc
    · by_cases hs : Injective s
      · simp only [G,if_pos hs,mul_neg,sum_neg_distrib,Fintype.expect_eq_sum_div_card]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h _ _ hp)) (by positivity)
      · simp [G,hs]
  let f (s : Fin n → Fin m) := 𝔼 u, ∑ j, w j * G j s (u ∘ s) (T j u ∘ s)
  have hi (s) (hs : Injective s) : f s = -U := by
    simp only [f,G,if_pos hs,mul_neg,sum_neg_distrib,expect_neg_distrib,good s hs]
  have lo (s) : -|U| ≤ f s := by
    by_cases hs : Injective s
    · rw [hi s hs]; exact neg_le_neg (le_abs_self U)
    · simp [f,G,hs]
  have upper : (𝔼 s, f s) ≤ ε := by
    unfold f
    rw [expect_comm]
    simp only [expect_sum_comm,← mul_expect]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (up i) (hw.1 i)).trans_eq ?_
    rw [← sum_mul,hw.2,one_mul]
  have lower := hb m (by unfold m; omega) hm f (-U) lo (neg_le_abs _) (fun s hs => (hi s hs).ge)
  unfold ε at *
  linarith

end Werner.Steering
