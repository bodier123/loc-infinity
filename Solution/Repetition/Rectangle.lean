module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rectangle estimate for conditioning on success

Maximize the size of a rectangle times its success density to a fixed
positive integer power. Even very small subrectangles cannot carry a
large excess of conditional success mass on a maximizer. No restriction
on the way success is tested is needed.
-/
@[expose] public noncomputable section
open Finset
open scoped BigOperators

namespace Werner.Repetition

variable {U V Z D : Type} {m : ℕ}

def potential (m : ℕ) (p : Z → ℝ) (r : Finset Z) : ℝ :=
  r.card * (𝔼 i ∈ r, p i)^m

private theorem weigh {b a p q : ℝ} (hm : 0 < m)
    (ha : 0 ≤ a) (hp : 0 < p) (hq : 0 ≤ q)
    (h : a * q^m ≤ b * p^m) :
    a * q ≤ p * (a + b / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : a * (q/p)^m ≤ b := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact h
  have f := one_add_mul_le_pow (show (-2:ℝ) ≤ q/p - 1 by
    linarith [div_nonneg hq hp.le]) m
  rw [add_sub_cancel] at f
  have g := (mul_le_mul_of_nonneg_left f ha).trans e
  field_simp at g ⊢
  nlinarith [mul_nonneg ha hp.le]

theorem subrectangle (hm : 0 < m) {p : Z → ℝ} (hn : ∀ i, 0 ≤ p i)
    {r s : Finset Z} (hp : 0 < 𝔼 i ∈ r, p i)
    (h : potential m p s ≤ potential m p r) :
    ∑ i ∈ s, p i ≤ (𝔼 i ∈ r, p i) * (s.card + (r.card:ℝ) / m) := by
  rw [← card_mul_expect]
  exact weigh hm (by positivity) hp (expect_nonneg fun i _ => hn i) h

variable [Fintype D]

/-- Each cell of a finite-valued record map can be tested separately.
The estimate is used when the record map splits across the two labs. -/
theorem one_record [DecidableEq D] (hm : 0 < m) {p : Z → ℝ} (hn : ∀ i, 0 ≤ p i)
    {r : Finset Z} (hp : 0 < 𝔼 i ∈ r, p i)
    (z : Z → D) (f : D → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, potential m p (r.filter fun i => z i = x) ≤ potential m p r) :
    (𝔼 i ∈ r, p i * f (z i)) ≤
      (𝔼 i ∈ r, p i) * ((𝔼 i ∈ r, f (z i)) + (∑ x, f x) / m) := by
  have hr : r.Nonempty := by
    by_contra! he
    simp [he] at hp
  have hc : 0 < (r.card : ℝ) := by exact_mod_cast card_pos.mpr hr
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [card_mul_expect,mul_left_comm, mul_add,card_mul_expect,
    ← sum_fiberwise r z (fun i => p i * f (z i)),
    ← sum_fiberwise r z (fun i => f (z i))]
  rw [div_eq_mul_inv,sum_mul,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  have a := subrectangle hm hn hp (h x)
  have l : (∑ i ∈ r with z i = x, p i * f (z i)) =
      (∑ i ∈ r with z i = x, p i) * f x := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have g : (∑ i ∈ r with z i = x, f (z i)) =
      ((r.filter fun i => z i = x).card : ℝ) * f x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [l,g]
  exact (mul_le_mul_of_nonneg_right a (hf x)).trans_eq (by ring)



/-- Conditioning on success can be replaced by restricting the two inputs
independently, losing a fixed factor in the exponent of the retained mass. -/
theorem rectangle [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {N : ℕ} (hm : 0 < m) (p : U × V → ℝ) (hn : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hp : 0 < 𝔼 i, p i) (z : Fin N → U × V → D) (f : D → ℝ) (hf : ∀ x, 0 ≤ f x)
    [DecidableEq D] (hr : ∀ (j : Fin N) (x : D) (s : Finset U) (t : Finset V),
      ∃ (s' : Finset U) (t' : Finset V),
      {i ∈ s ×ˢ t | z j i = x} = s' ×ˢ t')
    {a : ℝ} (ha : ∀ i, p i * (N*a) ≤ p i * ∑ j, f (z j i)) :
    ∃ (s : Finset U) (t : Finset V), (s ×ˢ t).Nonempty ∧
      (Fintype.card (U × V) : ℝ) * (𝔼 i, p i)^m ≤ (s ×ˢ t).card ∧
      N * (a - (∑ x, f x) / m) ≤ 𝔼 i ∈ s ×ˢ t, ∑ j, f (z j i) := by
  classical
  obtain ⟨⟨s,t⟩,_,h⟩ := exists_max_image univ
    (fun r : Finset U × Finset V => potential m p (r.1 ×ˢ r.2)) univ_nonempty
  have hmax (s' : Finset U) (t' : Finset V) :=
    show potential m p (s' ×ˢ t') ≤ potential m p (s ×ˢ t) from h (s',t') (mem_univ _)
  have h0 := hmax univ univ
  rw [univ_product_univ,potential,card_univ,potential] at h0
  have h1 : (0:ℝ) < (s ×ˢ t).card * (𝔼 i ∈ s ×ˢ t, p i)^m :=
    lt_of_lt_of_le (by positivity) h0
  have he : (s ×ˢ t).Nonempty := by
    by_contra! h'
    simp [h'] at h1
  have h2 : 0 < 𝔼 i ∈ s ×ˢ t, p i := by
    apply lt_of_le_of_ne (expect_nonneg fun i _ => hn i)
    intro hz
    rw [← hz,zero_pow hm.ne',mul_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨s,t,he,h0.trans ?_,?_⟩
  · exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ h2.le (expect_le he fun i _ => hu i))
  have hc (j : Fin N) (x : D) :
      potential m p {i ∈ s ×ˢ t | z j i = x} ≤ potential m p (s ×ˢ t) := by
    obtain ⟨s',t',heq⟩ := hr j x s t
    rw [heq]
    exact hmax s' t'
  have h3 := expect_le_expect (s := s ×ˢ t) fun i _ => ha i
  simp only [← expect_mul,Finset.mul_sum,expect_sum_comm] at h3
  have h4 := h3.trans (sum_le_sum fun j _ => one_record hm hn h2 (z j) f hf (hc j))
  rw [← Finset.mul_sum] at h4
  have h5 := (mul_le_mul_iff_right₀ h2).mp h4
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h5
  rw [expect_sum_comm,mul_sub]
  linarith

end Werner.Repetition
