module

public import Werner.Combine
public import Merge.HaarSchedule

@[expose] public section
/-!
An example combining both schedules. The analytic hypotheses are stated
in terms of the actual signed functions. The application to physical
measurements and the disintegration of their common law are on paper.
-/
noncomputable section
open Finset
namespace Werner.Merge.Grouped
variable {Ω I : Type} [TopologicalSpace Ω] [Fintype I]

/-- Singletons and pairs, allowing an arbitrary partition on each side. -/
theorem two_site_budget (sizes : I → ℕ) (cap : ∀ i, sizes i ≤ 2)
    (fit : ∑ i, sizes i ≤ 1000000000) : ∑ i, rate (sizes i) ≤ 2/25 := by
  have a := (transfer_at (i:=1) (by decide)).2.2
  norm_num [copies] at a
  have h : (2:ℝ)*(∑ i, rate (sizes i)) ≤ (∑ i, (sizes i:ℝ))*rate 2 := by
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    exact_mod_cast rate_scaled (cap i) (by decide)
  have bound : (∑ i, (sizes i:ℝ)) ≤ 1000000000 := by exact_mod_cast fit
  linarith only [h,mul_le_mul_of_nonneg_right bound (rate_nonneg 2),a]

theorem two_site_crossing [DecidableEq I] (μ : Mean Ω) (sizes : I → ℕ) (f : I → C(Ω,ℝ))
    (w : C(Ω,ℝ)) (hw : ∀ z, 0 ≤ w z)
    (cap : ∀ i, sizes i ≤ 2) (fit : ∑ i, sizes i ≤ 1000000000)
    (cert : ∀ i, SignBound μ (rate (sizes i)) (f i) (pos (rest f i)*w)) :
    SignBound μ (2/25) (∏ i, f i) w :=
  (crossing μ sizes f w hw cert).trans
    (mul_le_mul_of_nonneg_right (two_site_budget sizes cap fit)
      (μ.nonneg _ fun z => mul_nonneg (le_max_right _ _) (hw z)))

/-- Charge a block satisfying the Haar comparison alongside an independent
group of sites whose sign ratio can come from either estimate. -/
theorem with_block {n : ℕ} (hn : n ≤ 1026) (μ : Mean Ω) (Z U w : C(Ω,ℝ))
    (hw : ∀ z, 0 ≤ w z)
    (hz : (1-2*Haar.error n)*μ.E (|Z| * (pos U*w)) ≤ μ.E (Z*(pos U*w)))
    {s e : ℝ} (hs : 0 ≤ s) (he' : e < 1)
    (budget : 1643/2000 + s ≤ e/(1-e))
    (q : SignBound μ s U (pos Z*w)) :
    (1-2*e)*μ.E (|Z*U| * w) ≤ μ.E (Z*U*w) := by
  have he : Haar.error n < 45095/100000 :=
    (ErrorSchedule.mono Haar.rows hn).trans_lt Haar.schedule1026.2.2
  have hb : Haar.error n < 1 := by linarith only [he]
  have p := (opposite_iff _ _ _ hb).mp hz
  let f : Bool → C(Ω,ℝ) := fun i => if i then Z else U
  let r : Bool → ℝ := fun i => if i then Haar.error n/(1-Haar.error n) else s
  have costs (i : Bool) : 0 ≤ r i := by
    have he0 := (Haar.extended_errors hn).1
    cases i
    · exact hs
    · exact div_nonneg he0 (sub_nonneg.mpr hb.le)
  have ok (i : Bool) : SignBound μ (r i) (f i) (pos (rest f i)*w) := by
    have e (b : Bool) : rest f b = f (!b) := by
      have eq : (univ : Finset Bool).erase b = {(!b)} := by cases b <;> decide
      rw [rest,eq,prod_singleton]
    rw [e]
    cases i
    · exact q
    · exact p
  have t := crossing_rates μ r costs f w hw ok
  have le : (∑ i, r i) ≤ e/(1-e) := by
    have z : Haar.error n/(1-Haar.error n) < 1643/2000 :=
      (div_lt_iff₀ (sub_pos.mpr hb)).mpr (by linarith only [he])
    rw [Fintype.sum_bool]
    change Haar.error n/(1-Haar.error n)+s ≤ _
    linarith only [z,budget]
  apply (opposite_iff _ _ _ he').mpr
  rw [Fintype.prod_bool] at t
  exact t.trans (mul_le_mul_of_nonneg_right le
    (μ.nonneg _ fun z => mul_nonneg (le_max_right _ _) (hw z)))

/-- Z is the product of the two responses on a common block, X and Y
the two products on the remaining sites. The weights retain the positive
part of the complementary group at the outer crossing. -/
theorem mixed {n : ℕ} (hn : n ≤ 1026) (μ : Mean Ω) (Z X Y w : C(Ω,ℝ))
    (hw : ∀ z, 0 ≤ w z)
    (hz : (1-2*Haar.error n)*μ.E (|Z| * (pos (X*Y)*w)) ≤ μ.E (Z*(pos (X*Y)*w)))
    (hx : SignBound μ (2/25) X (|Y| * (pos Z*w)))
    (hy : SignBound μ (2/25) Y (|X| * (pos Z*w))) :
    (1-2*(249/499:ℝ))*μ.E (|Z*(X*Y)| * w) ≤ μ.E (Z*(X*Y)*w) := by
  have q := two_orders μ X Y (pos Z*w) (by norm_num) (by norm_num) (by norm_num)
    (fun z => mul_nonneg (le_max_right _ _) (hw z)) hx hy
  norm_num at q
  exact with_block hn μ Z (X*Y) w hw hz (s:=4/23) (by norm_num) (by norm_num) (by norm_num) q

end Werner.Merge.Grouped
