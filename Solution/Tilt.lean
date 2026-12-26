module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Comparing missed projections with available choices

The cost q y may depend on the question. On Bob's side charge a
factor g for a miss or a hit. On Alice's side charge a factor h for
whether the question is in a specified set of available choices.
If a choice is unavailable or the projection misses, g times h is
at least one. Both factors can nevertheless have mean less than one
under their respective laws.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Exclusion

variable {Y : Type} [Fintype Y] [DecidableEq Y] {r : ℕ} {q : Y → ℝ}

structure Tilt (q : Y → ℝ) (r : ℕ) (θ : ℝ) where
  g : Y → Bool → ℝ
  h : Y → Bool → ℝ
  gLo : ∀ y b, 1/2 ≤ g y b
  hLo : ∀ y b, 1/2 ≤ h y b
  paired : ∀ y f m, (m = true → f = true) → 1 ≤ g y f * h y m
  misses : ∀ y, q y * g y true + (1-q y) * g y false ≤ θ
  choices : ∀ S : Finset Y, r ≤ S.card →
    (∑ y, h y (decide (y ∈ S))) ≤ Fintype.card Y * θ

private def flag (b : Bool) : ℝ := if b then 1 else 0

omit [DecidableEq Y] in
private theorem gap [Nonempty Y] (small : ∑ y, q y < r) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∑ y, q y + 3 * γ * Fintype.card Y ≤ r := by
  have hc : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  let u : ℝ := ((r:ℝ) - ∑ y, q y) / (3 * Fintype.card Y)
  have hu : 0 < u := div_pos (sub_pos.mpr small) (by positivity)
  refine ⟨min u 1,lt_min hu one_pos,min_le_right _ _,?_⟩
  have e : u * (3 * Fintype.card Y) = (r:ℝ) - ∑ y, q y :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [e,mul_le_mul_of_nonneg_right (min_le_left u (1:ℝ)) hc.le]

private theorem factor {d a b : ℝ} (hd : 0 ≤ d) (hs : d ≤ 1/8) (ha : -2 ≤ b)
    (hb : b ≤ 1) (hab : b ≤ a) :
    1 ≤ (1+d*a)*(1-d*b+8*d^2) := by
  have h1 : b^2 ≤ 4 := by nlinarith
  have h2 : 4 ≤ 8*(1+d*b) := by nlinarith
  have e := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr (h1.trans h2))
  have hh : 1 ≤ (1+d*b)*(1-d*b+8*d^2) := by nlinarith only [e]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_left hab hd]) (by nlinarith))

theorem tilt [Nonempty Y] (q0 : ∀ y, 0 ≤ q y) (q1 : ∀ y, q y ≤ 1)
    (small : ∑ y, q y < r) : ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ Nonempty (Tilt q r θ) := by
  obtain ⟨γ,hγ,hg,hgap⟩ := gap small
  let d := γ/8
  have hd : 0 < d := by unfold d; positivity
  have hs : d ≤ 1/8 := by unfold d; linarith
  let a (y : Y) (b : Bool) := flag b - q y - γ
  have bounds (y) (b) : -2 ≤ a y b ∧ a y b ≤ 1 := by
    cases b <;> norm_num [a,flag] <;> constructor <;> linarith [q0 y,q1 y]
  let g (y : Y) (b) := 1 + d * a y b
  let h (y : Y) (b) := 1 - d * a y b + 8*d^2
  refine ⟨1-d*γ,by nlinarith,by nlinarith,⟨⟨g,h,?_,?_,?_,?_,?_⟩⟩⟩
  · intro y b
    unfold g
    nlinarith [(bounds y b).1]
  · intro y b
    unfold h
    nlinarith [(bounds y b).2]
  · intro y f m hfm
    apply factor hd.le hs (bounds y m).1 (bounds y m).2
    unfold a
    gcongr
    cases m with
    | true => rw [hfm rfl]
    | false => cases f <;> norm_num [flag]
  · intro y
    exact le_of_eq (by simp [g,a,flag]; ring)
  · intro S hS
    have hm : ∑ y : Y, flag (decide (y ∈ S)) = (S.card:ℝ) := by
      simp [flag]
    have high : (r:ℝ) ≤ S.card := by exact_mod_cast hS
    have e : 8*d^2 = d*γ := by unfold d; ring
    simp only [h,e,a,sum_add_distrib,sum_sub_distrib,← mul_sum,hm,
      sum_const,card_univ,nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hgap.trans high) hd.le]

end Werner.Exclusion
