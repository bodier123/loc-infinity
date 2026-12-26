module

public import Solution.Matching.Plant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sampling a table when the other lab knows the addresses

The record includes its position. Even a payoff depending on the entire
tuple of positions can be bounded using separate response rules at the
sampled sites. The prefix length and the number of questions are fixed
before choosing the size of the list.
-/

@[expose] public noncomputable section
open Finset Function
open scoped BigOperators
namespace Werner.Steering
open Matching

variable {I X A : Type} [Fintype I] [Fintype X] [Fintype A] [DecidableEq I]
  [Nonempty I] [Nonempty X] {r : ℕ}

private theorem variation {f : I → X → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hm : 1 / Fintype.card I ≤ δ^2) :
    (𝔼 u : I → X, |(𝔼 i, f i (u i)) - 𝔼 i, 𝔼 x, f i x|) ≤ δ := by
  let g (i : I) (x : X) := f i x - 𝔼 y, f i y
  have hg (i) : (𝔼 x, g i x) = 0 := by simp [g,expect_sub_distrib]
  have hg2 (i) : (𝔼 x, g i x ^ 2) ≤ 1 := by
    have h : (𝔼 x, f i x ^ 2) ≤ 1 :=
      expect_le univ_nonempty fun x _ => by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i x) 2
    simp only [g,sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      expect_const univ_nonempty]
    nlinarith
  have hentry (i j : I) :
      (𝔼 u : I → X, g i (u i) * g j (u j)) ≤ if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      simp only [← sq]
      exact (avg_eval (fun x => g i x^2) i).le.trans (hg2 i)
    · rw [if_neg h,avg_two (g i) (g j) h,hg,zero_mul]
  let d (u : I → X) := |(𝔼 i, f i (u i)) - 𝔼 i, 𝔼 x, f i x|
  have e (u : I → X) : d u = |𝔼 i, g i (u i)| := by simp [d,g,expect_sub_distrib]
  have h2 : (𝔼 u, d u ^ 2) ≤ δ^2 := by
    simp only [e,sq_abs]
    simp only [sq,expect_mul_expect]
    rw [expect_comm]
    calc
      _ ≤ 𝔼 i : I, 𝔼 j : I, if i = j then (1:ℝ) else 0 := by
        refine expect_le_expect fun i _ => ?_
        rw [expect_comm]
        exact expect_le_expect fun j _ => hentry i j
      _ = 1 / Fintype.card I := by
        apply Eq.trans _ (expect_const (s:=(univ : Finset I)) univ_nonempty _)
        refine expect_congr rfl fun i _ => ?_
        rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq]
      _ ≤ _ := by simpa only [sq] using hm
  have h : 0 ≤ 𝔼 u, (d u - δ)^2 := expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    expect_const univ_nonempty] at h
  change (𝔼 u, d u) ≤ δ
  apply le_of_mul_le_mul_right _ hδ
  linarith

namespace Address
variable (T : (I → X) → I → A)

def record {I X A : Type} (T : (I → X) → I → A) (u : I → X) (i : I) :=
  ((i,u i),T u i)

def source : Source (I → X) (I × X) A where
  law u := freq (record T u)
  prob u := freq_prob (record T u)

private def score (w : (I → X) → ℝ) (z : I × X) :=
  if mass w * flat (I × X) z ≤ (source T).input w z then (1:ℝ) else -1

omit [Nonempty X] in
private theorem leak_eq (w : (I → X) → ℝ) :
    (source T).leak w =
    𝔼 u, w u * ((𝔼 i, score T w (i,u i)) - 𝔼 i, 𝔼 x, score T w (i,x)) := by
  let F := score T w
  have h (x : I × X) : |(source T).input w x - mass w * flat (I × X) x| =
      (source T).input w x * F x - mass w * (flat (I × X) x * F x) := by
    unfold F score
    split
    next e => rw [abs_of_nonneg (sub_nonneg.mpr e),mul_one,mul_one]
    next e => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))]; ring
  rw [Source.leak]
  simp only [h,sum_sub_distrib,← mul_sum,flat_sum,avg_pair,mul_sub,expect_sub_distrib,← expect_mul]
  congr 1
  simp only [Source.input,sum_mul,Source.joint,mass,Source.update,expect_mul,← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  have he := freq_test (record T u) (fun z => F z.1)
  rw [Fintype.sum_prod_type] at he
  simp only [source, mul_assoc,← mul_sum,he]
  rfl

omit [Nonempty X] in
private theorem entry_bound (u : I → X) (z : (I × X) × A) :
    (source T).law u z ≤ (Fintype.card I : ℝ)⁻¹ := by
  classical
  simp only [source,freq]
  calc
    _ ≤ 𝔼 i, if i = z.1.1 then (1:ℝ) else 0 := by
      refine expect_le_expect fun i _ => ?_
      split
      next h => rw [if_pos (show i = z.1.1 from congrArg (fun t : (I × X) × A => t.1.1) h)]
      next => split <;> norm_num
    _ = _ := by rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq',one_div]

theorem leak_le (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (hm : 1 / Fintype.card I ≤ δ^2) :
    (source T).walk r (source T).leak 1 ≤
      ((Fintype.card X : ℝ) * Fintype.card A)^r * δ := by
  rw [Source.walk_eq]
  calc
    _ ≤ ∑ _z : Fin r → (I × X) × A, (Fintype.card I : ℝ)⁻¹ ^ r * δ := by
      refine sum_le_sum fun z _ => ?_
      let w (u : I → X) := iid ((source T).law u) z
      have hw (u) : |w u| ≤ (Fintype.card I : ℝ)⁻¹ ^ r := by
        rw [abs_of_nonneg (((source T).prob u).iidLaw r |>.1 z)]
        simpa only [iid,prod_const,card_univ,Fintype.card_fin] using prod_le_prod
          (s:=univ) (f:=fun i => (source T).law u (z i))
          (fun _ _ => ((source T).prob u).1 _) (fun _ _ => entry_bound T u _)
      have hs (i : I) (x : X) : |score T w (i,x)| ≤ 1 := by
        unfold score
        split <;> norm_num
      simp only [Pi.one_apply,one_mul,leak_eq]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (variation hs hδ hm)
        (show 0 ≤ (Fintype.card I : ℝ)⁻¹ ^ r by positivity))
      rw [mul_expect]
      refine expect_le_expect fun u _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw u) (abs_nonneg _)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,mul_pow,inv_pow]
      have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
      field_simp


omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- At fixed addresses the comparison permits a separate kernel at
every site. The actual table sees the entire input list. -/
theorem sampled (X A : Type) [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    (r : ℕ) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ m : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    m ≤ Fintype.card I → ∀ (T : (I → X) → I → A)
      (F : (Fin r → I) → (Fin r → X) → (Fin r → A) → ℝ),
    (∀ s x a, |F s x a| ≤ C) →
    (∀ s, ∀ p : Fin r → X → A → ℝ, (∀ i x, Prob (p i x)) →
      (𝔼 x, ∑ a, (∏ i, p i (x i) (a i)) * F s x a) ≤ 0) →
    (𝔼 u, 𝔼 s, F s (u ∘ s) (T u ∘ s)) ≤ ε := by
  let d := ε / (1 + r * (Fintype.card A + 2) * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / d^2)
  let c : ℝ := (Fintype.card X : ℝ) * Fintype.card A
  have hc1 : 1 ≤ c := by
    unfold c
    exact_mod_cast (show 1 ≤ Fintype.card X * Fintype.card A from
      Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hc' : 0 < c := by linarith
  let q := d / c^(M*r)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/q^2)
  refine ⟨m,fun I _ _ _ hi T F hF hB => ?_⟩
  let G (v : Fin r → I × X) (a) := F (Prod.fst ∘ v) (Prod.snd ∘ v) a
  let R (z : Fin r → (I × X) × A) := G (Prod.fst ∘ z) (Prod.snd ∘ z)
  have hw : ∀ u : I → X, 0 ≤ (1 : (I → X) → ℝ) u := fun _ => zero_le_one
  have hs (j) (hj : j < M*r) : (source T).walk j (source T).leak 1 ≤ d := by
    have e : 1 / Fintype.card I ≤ q^2 := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp (hm.trans_le (Nat.cast_le.mpr hi)) |>.le
    refine (leak_le T j hq e).trans ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 hj.le) hq.le).trans_eq
      (mul_div_cancel₀ d (by positivity))
  have h := (source T).cost_bound hw (by simp [mass]) hd
    ((div_lt_iff₀ (by positivity)).mp hM) hs hc (F:=R) (fun _ => hF _ _ _)
    (B:=0) (fun p hp => by
      rw [joined G p]
      let e := Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => I) (fun _ => X)
      have eq := Fintype.expect_equiv e
        (fun v => ∑ a, responses p v a * G v a)
        (fun z => ∑ a, (∏ i, p (z.1 i,z.2 i) (a i)) * F z.1 z.2 a) (fun _ => rfl)
      rw [eq,avg_pair]
      exact expect_le univ_nonempty fun s _ => hB s (fun i x => p (s i,x)) (fun _ _ => hp _))
  simp only [Source.word,Pi.one_apply,one_mul,expect_mul,← expect_sum_comm,source,iid_test] at h
  have e : d * (1 + r * (Fintype.card A + 2) * C) = ε :=
    div_mul_cancel₀ _ (by positivity)
  refine h.trans ?_
  linarith

end Address
end Werner.Steering
