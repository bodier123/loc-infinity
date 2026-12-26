module

public import Solution.Matching.Uniform
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sampler uniform in the size of the input alphabet

A table sees its entire input vector. A small number of its records is
then sampled with replacement. Every test of those records can be bounded
by testing iid draws with a stochastic answer to each fresh input.
-/
@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Matching

variable {Ω X Y I R : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype R] {r : ℕ}

theorem Source.walk_eq (D : Source Ω X Y) (f : (Ω → ℝ) → ℝ) (w : Ω → ℝ) (r : ℕ) :
    D.walk r f w = ∑ z : Fin r → X × Y, f (fun u => w u * iid (D.law u) z) := by
  induction r generalizing w with
  | zero => simp [walk,iid]
  | succ r ih =>
    rw [Source.walk,Source.next,cons_sum]
    simp only [ih,iid_cons,Source.update,mul_assoc]

open scoped Classical in
def freq (a : I → R) (x : R) : ℝ := 𝔼 i, if a i = x then 1 else 0

theorem freq_test (a : I → R) (f : R → ℝ) :
    ∑ x, freq a x * f x = 𝔼 i, f (a i) := by
  classical
  simp only [freq,expect_mul,ite_mul,one_mul,zero_mul,← expect_sum_comm,Fintype.sum_ite_eq]

theorem freq_prob [Nonempty I] (a : I → R) : Prob (freq a) := by
  refine ⟨fun x => expect_nonneg fun _ _ => by split <;> norm_num,?_⟩
  simpa using freq_test a (fun _ => 1)

theorem iid_test (a : I → R) (f : (Fin r → R) → ℝ) :
    ∑ z, iid (freq a) z * f z = 𝔼 s : Fin r → I, f (a ∘ s) := by
  classical
  have h (z : Fin r → R) : iid (freq a) z =
      𝔼 s : Fin r → I, if a ∘ s = z then (1:ℝ) else 0 := by
    simp only [iid,freq,← avg_prod (fun i j => if a j = z i then (1:ℝ) else 0)]
    refine expect_congr rfl fun s _ => ?_
    by_cases e : a ∘ s = z
    · subst z
      simp
    · rw [if_neg e]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [h,expect_mul,ite_mul,one_mul,zero_mul,← expect_sum_comm,Fintype.sum_ite_eq]

namespace Table

variable [DecidableEq I] [Nonempty I] (T : (I → X) → I → Y)

omit [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X] [Fintype Y] in
def pair (u : I → X) (i : I) := (u i,T u i)

def source : Source (I → X) X Y where
  law u := freq (pair T u)
  prob u := freq_prob (pair T u)

theorem word_test (F : (Fin r → X × Y) → ℝ) :
    (∑ z, (source T).word 1 z * F z) =
      𝔼 u, 𝔼 s : Fin r → I, F (pair T u ∘ s) := by
  simp only [Source.word,Pi.one_apply,one_mul,expect_mul,← expect_sum_comm,source,iid_test]

private def test (w : (I → X) → ℝ) (x : X) :=
  if mass w * flat X x ≤ (source T).input w x then (1:ℝ) else -1

private theorem test_abs (w : (I → X) → ℝ) (x : X) : |test T w x| ≤ 1 := by
  unfold test
  split <;> norm_num

private theorem leak_test (w : (I → X) → ℝ) :
    (source T).leak w = 𝔼 u, w u * ((𝔼 i, test T w (u i)) - 𝔼 x, test T w x) := by
  let F := test T w
  have h (x : X) : |(source T).input w x - mass w * flat X x| =
      (source T).input w x * F x - mass w * (flat X x * F x) := by
    unfold F test
    split
    next e => rw [abs_of_nonneg (sub_nonneg.mpr e),mul_one,mul_one]
    next e => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))]; ring
  rw [Source.leak]
  simp only [h,sum_sub_distrib,← mul_sum,flat_sum,mul_sub,expect_sub_distrib,← expect_mul]
  congr 1
  simp only [Source.input,sum_mul,Source.joint,mass,Source.update,expect_mul,← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  have he := freq_test (pair T u) (fun z => F z.1)
  rw [Fintype.sum_prod_type] at he
  simp only [source, mul_assoc,← mul_sum,he]
  rfl

private def wt (z : Fin r → X × Y) (u : I → X) := iid ((source T).law u) z

private def score (z : Fin r → X × Y) := test T (wt T z)

private theorem leak_eq (r : ℕ) :
    (source T).walk r (source T).leak 1 =
      𝔼 s : Fin r → I, 𝔼 u : I → X,
       ((𝔼 i, score T (pair T u ∘ s) (u i)) - 𝔼 x, score T (pair T u ∘ s) x) := by
  rw [Source.walk_eq,expect_comm]
  simp only [Pi.one_apply,one_mul,leak_test,← expect_sum_comm]
  exact expect_congr rfl fun u _ => iid_test (pair T u) (r:=r) (fun z =>
    ((𝔼 i, score T z (u i)) - 𝔼 x, score T z x))

variable [Nonempty X]

set_option maxHeartbeats 500000 in
theorem leak_le (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (hm : 1 / Fintype.card I ≤ δ^2) :
    (source T).walk r (source T).leak 1 ≤
      (Fintype.card Y : ℝ)^r * (r * 2 / Fintype.card I + δ) := by
  rw [leak_eq]
  refine expect_le univ_nonempty fun s _ => ?_
  let G (y : Fin r → Y) (a : Fin r → X) := score T (fun i => (a i,y i))
  let cost (u : I → X) (y : Fin r → Y) :=
    |(𝔼 i, G y (u ∘ s) (u i)) - 𝔼 x, G y (u ∘ s) x|
  calc
    _ ≤ 𝔼 u, ∑ y, cost u y := by
      refine expect_le_expect fun u _ => (le_abs_self _).trans ?_
      change cost u (T u ∘ s) ≤ _
      exact single_le_sum (f:=cost u) (fun _ _ => abs_nonneg _) (mem_univ (T u ∘ s))
    _ ≤ ∑ _y : Fin r → Y, ((Fintype.card (Fin r) : ℝ) * 2 / Fintype.card I + δ) := by
      rw [expect_sum_comm]
      exact sum_le_sum fun y _ => exposed (F:=G y) s (fun _ _ => test_abs T _ _) hδ hm
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow]


private theorem large_ratio {d : ℝ} (hd : 0 < d) (z : ℝ) :
    ∃ m : ℕ, ∀ i : ℕ, m ≤ i → 0 < i → z / i ≤ d := by
  obtain ⟨m,hm⟩ := exists_nat_gt (z/d)
  refine ⟨m,fun i hi hi' => ?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hd).mp (hm.le.trans (Nat.cast_le.mpr hi))

omit [Nonempty X] [DecidableEq I] [Nonempty I] [Fintype I] [Fintype X] in
private theorem small_leak [Nonempty Y] {d : ℝ} (hd : 0 < d) (l : ℕ) :
    ∃ m : ℕ, ∀ (I X : Type) [Fintype I] [Fintype X] [DecidableEq I]
      [Nonempty I] [Nonempty X], m ≤ Fintype.card I →
      ∀ T : (I → X) → I → Y, ∀ j < l, (source T).walk j (source T).leak 1 ≤ d := by
  let c : ℝ := Fintype.card Y
  have hc : 1 ≤ c := by
    unfold c
    exact_mod_cast (show 1 ≤ Fintype.card Y from Fintype.card_pos)
  have hc' : 0 < c := by linarith
  let e := d / (2*c^l)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨a,ha⟩ := large_ratio (pow_pos he 2) 1
  obtain ⟨b,hb⟩ := large_ratio he (l*2)
  refine ⟨max a b,fun I X _ _ _ _ _ hm T j hj => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have bound := hb _ hm₂ Fintype.card_pos
  have h : j*2 / (Fintype.card I : ℝ) ≤ e :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj.le) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans bound
  refine (leak_le T j he (ha _ hm₁ Fintype.card_pos)).trans ?_
  refine (mul_le_mul (pow_le_pow_right₀ hc hj.le) (add_le_add_left h e)
    (by positivity) (by positivity)).trans_eq ?_
  unfold e
  field_simp
  norm_num

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X] in
/-- The required list length depends on the number of answers, the payoff
bound and the number sampled. Inputs may be from any finite set. -/
theorem sampled (Y : Type) [Fintype Y] [Nonempty Y] (r : ℕ) {C ε : ℝ}
    (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ m : ℕ, ∀ (I X : Type) [Fintype I] [Fintype X] [DecidableEq I]
      [Nonempty I] [Nonempty X], m ≤ Fintype.card I →
      ∀ (T : (I → X) → I → Y) (F : (Fin r → X × Y) → ℝ) (B : ℝ),
      (∀ z, |F z| ≤ C) →
      (∀ p : X → Y → ℝ, (∀ x, Prob (p x)) → ∑ z, iid (recordLaw p) z * F z ≤ B) →
      (𝔼 u, 𝔼 s : Fin r → I, F (pair T u ∘ s)) ≤ B + ε := by
  let d := ε / (1 + r * (Fintype.card Y + 2) * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / d^2)
  obtain ⟨m,hm⟩ := small_leak (Y:=Y) hd (M*r)
  refine ⟨m,fun I X _ _ _ _ _ hi T F B hF hB => ?_⟩
  rw [← word_test]
  have hw : ∀ u : I → X, 0 ≤ (1 : (I → X) → ℝ) u := fun _ => le_rfl.trans zero_le_one
  have h := (source T).cost_bound hw (by simp [mass]) hd
    ((div_lt_iff₀ (by positivity)).mp hM) (hm I X hi T) hc hF hB
  refine h.trans (add_le_add_right ?_ B)
  have e : d * (1 + r * (Fintype.card Y + 2) * C) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linarith

end Table
end Werner.Matching
