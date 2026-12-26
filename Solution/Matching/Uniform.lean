module

public import Solution.Matching.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Replacing a few inputs in a uniform list

A test of the empirical input frequencies may be chosen after seeing a few
of those inputs. Replace the exposed inputs with a second sample and use the
second moment of the empirical mean on the original, independent sample.
-/
@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Matching

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

theorem avg_pair {K : Type} [Semifield K] [CharZero K] (f : X × Y → K) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul,mul_inv_rev, mul_assoc]

theorem avg_prod [DecidableEq I] {K : Type} [Semifield K] [CharZero K] (f : I → X → K) :
    (𝔼 u : I → X, ∏ i, f i (u i)) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,
    prod_const,card_univ,Fintype.prod_sum]

theorem flat_sum (f : X → ℝ) : ∑ x, flat X x * f x = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv,mul_comm]
  simp only [flat,← mul_sum]

variable [DecidableEq I]

omit [Fintype I] [Fintype X] in
def switch (s : Finset I) (u v : I → X) (i : I) := if i ∈ s then v i else u i

omit [Fintype I] [Fintype X] in
private theorem switch_twice (s : Finset I) (u v : I → X) :
    switch s (switch s u v) (switch s v u) = u := by
  funext i
  by_cases h : i ∈ s <;> simp [switch,h]

theorem avg_switch [Nonempty X] (s : Finset I) (f : (I → X) → ℝ) :
    (𝔼 u, f u) = 𝔼 u, 𝔼 v, f (switch s u v) := by
  let e (t : (I → X) × (I → X)) := (switch s t.1 t.2,switch s t.2 t.1)
  have h : Function.Involutive e := fun t =>
    Prod.ext (switch_twice s t.1 t.2) (switch_twice s t.2 t.1)
  have he := Fintype.expect_equiv h.toPerm (fun t => f (e t).1) (fun t => f t.1) (fun _ => rfl)
  simpa only [avg_pair,e,expect_const univ_nonempty] using he.symm

theorem avg_eval [Nonempty X] (f : X → ℝ) (i : I) :
    (𝔼 u : I → X, f (u i)) = 𝔼 x, f x := by
  let h (j : I) (x : X) := if i = j then f x else 1
  have e (j) : (𝔼 x, h j x) = if i = j then (𝔼 x, f x) else 1 := by
    by_cases a : i = j <;> simp [h,a]
  have b (u : I → X) : (∏ j, h j (u j)) = f (u i) :=
    Fintype.prod_ite_eq i (fun j => f (u j))
  simpa only [b,e,Fintype.prod_ite_eq] using avg_prod h

theorem avg_two [Nonempty X] (f g : X → ℝ) {i j : I} (h : i ≠ j) :
    (𝔼 u : I → X, f (u i) * g (u j)) = (𝔼 x, f x) * (𝔼 x, g x) := by
  rw [avg_switch {j} (fun u => f (u i) * g (u j))]
  simp only [switch,mem_singleton,h,if_false,if_true,← mul_expect,avg_eval,← expect_mul]

theorem avg_variance [Nonempty X] [Nonempty I] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (𝔼 u : I → X, ((𝔼 i, f (u i)) - 𝔼 x, f x)^2) ≤ 1 / Fintype.card I := by
  let g (x : X) := f x - 𝔼 y, f y
  have hg : (𝔼 x, g x) = 0 := by simp [g,expect_sub_distrib]
  have hg2 : (𝔼 x, g x ^ 2) ≤ 1 := by
    have h : (𝔼 x, f x ^ 2) ≤ 1 :=
      expect_le univ_nonempty fun x _ => by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    simp only [g,sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      expect_const univ_nonempty]
    nlinarith
  have hentry (i j : I) :
      (𝔼 u : I → X, g (u i) * g (u j)) ≤ if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      simp only [← sq]
      exact (avg_eval (fun x => g x^2) i).le.trans hg2
    · rw [if_neg h,avg_two g g h,hg,mul_zero]
  have e (u : I → X) : (𝔼 i, f (u i)) - 𝔼 x, f x = 𝔼 i, g (u i) := by
    simp [g,expect_sub_distrib]
  simp only [e,sq,expect_mul_expect]
  rw [expect_comm]
  calc
    _ ≤ 𝔼 i : I, 𝔼 j : I, if i = j then (1:ℝ) else 0 := by
      refine expect_le_expect fun i _ => ?_
      rw [expect_comm]
      exact expect_le_expect fun j _ => hentry i j
    _ = _ := by
      apply Eq.trans _ (expect_const (s:=(univ : Finset I)) univ_nonempty _)
      refine expect_congr rfl fun i _ => ?_
      rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq]

private theorem avg_dev [Nonempty X] [Nonempty I] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hm : 1 / Fintype.card I ≤ δ^2) :
    (𝔼 u : I → X, |(𝔼 i, f (u i)) - 𝔼 x, f x|) ≤ δ := by
  let g (u : I → X) := |(𝔼 i, f (u i)) - 𝔼 x, f x|
  have h : 0 ≤ 𝔼 u, (g u - δ)^2 := expect_nonneg fun _ _ => sq_nonneg _
  have h2 : (𝔼 u, g u ^ 2) ≤ δ^2 := by
    simp only [g,sq_abs]
    exact (avg_variance hf).trans hm
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    expect_const univ_nonempty] at h
  change (𝔼 u, g u) ≤ δ
  apply le_of_mul_le_mul_right _ hδ
  linarith


omit [DecidableEq I] in
private theorem avg_edit (f g : I → ℝ) (s : Finset I)
    (hfg : ∀ i, i ∉ s → f i = g i) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(𝔼 i, f i) - 𝔼 i, g i| ≤ s.card * 2 / (Fintype.card I : ℝ) := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : (∑ i ∈ s, |f i - g i|) = ∑ i, |f i - g i| :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [hfg i hi,sub_self,abs_zero])
  rw [← h,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ =>
    (abs_sub _ _).trans ((add_le_add (hf i) (hg i)).trans_eq (by norm_num))

/-- Even after a test sees the designated input letters, its empirical
average is close to the uniform average, independently of the alphabet. -/
theorem exposed [Nonempty X] [Nonempty I] (s : J → I) {F : (J → X) → X → ℝ}
    (hf : ∀ v x, |F v x| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hm : 1 / Fintype.card I ≤ δ^2) :
    (𝔼 u : I → X, |(𝔼 i, F (u ∘ s) (u i)) - 𝔼 x, F (u ∘ s) x|) ≤
      Fintype.card J * 2 / (Fintype.card I : ℝ) + δ := by
  let S := univ.image s
  have count : S.card ≤ Fintype.card J := card_image_le.trans_eq card_univ
  have seen (u v : I → X) : switch S u v ∘ s = v ∘ s := by
    funext i
    exact if_pos (mem_image_of_mem _ (mem_univ i))
  rw [avg_switch S,expect_comm]
  refine expect_le univ_nonempty fun v _ => ?_
  simp only [seen]
  have h (u : I → X) :
      |(𝔼 i, F (v ∘ s) (switch S u v i)) - 𝔼 x, F (v ∘ s) x| ≤
        Fintype.card J * 2 / (Fintype.card I : ℝ) +
        |(𝔼 i, F (v ∘ s) (u i)) - 𝔼 x, F (v ∘ s) x| := by
    refine (abs_sub_le _ _ _).trans (add_le_add_left ?_ _)
    refine (avg_edit _ _ S (fun i hi => by rw [switch,if_neg hi])
      (fun _ => hf _ _) (fun _ => hf _ _)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr count) (by positivity)) (by positivity)
  refine (expect_le_expect fun u _ => h u).trans ?_
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add_right (avg_dev (hf _) hδ hm) _

end Werner.Matching
