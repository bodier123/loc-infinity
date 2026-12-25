module

public import Werner.Partitions

@[expose] public section
/-!
Two forms of sign control. A one-sided estimate can have different
costs on the two factors. An opposite-sign estimate already concerns
their product. Convert both to ratios of negative and positive mass
so disjoint groups can be combined by crossing_rates.
-/
noncomputable section
open Finset
namespace Werner
variable {Ω I : Type} [TopologicalSpace Ω] [Fintype I] [DecidableEq I]

theorem split_abs (p : C(Ω,ℝ)) : |p| = pos p + neg p := by
  ext z
  change |p z| = max (p z) 0 + max (-p z) 0
  rcases le_total 0 (p z) with h|h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]

private theorem split_signed (p : C(Ω,ℝ)) : p = pos p - neg p := by
  ext z
  change p z = max (p z) 0 - max (-p z) 0
  rcases le_total 0 (p z) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem opposite_iff (μ : Mean Ω) (p w : C(Ω,ℝ)) {e : ℝ} (he : e < 1) :
    (1-2*e)*μ.E (|p| *w) ≤ μ.E (p*w) ↔ SignBound μ (e/(1-e)) p w := by
  have mass : μ.E (p*w) = μ.E (pos p*w) - μ.E (neg p*w) := by
    conv_lhs => rw [split_signed p,sub_mul,map_sub]
  rw [mass,split_abs,add_mul,map_add,SignBound,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith only [h]

/-- A sufficient estimate for an asymmetric pair of factorizations. -/
theorem two_orders (μ : Mean Ω) (p q w : C(Ω,ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b < 1) (hw : ∀ z, 0 ≤ w z)
    (hp : SignBound μ a p (|q| *w)) (hq : SignBound μ b q (|p| *w)) :
    SignBound μ ((a+b+2*a*b)/(1-a*b)) (p*q) w := by
  let P := μ.E (pos (p*q)*w)
  let N := μ.E (neg (p*q)*w)
  let A := μ.E (neg p * (|q| *w))
  let B := μ.E (neg q * (|p| *w))
  have tot (x y : C(Ω,ℝ)) : μ.E (pos (x*y)*w) + μ.E (neg (x*y)*w) =
      μ.E (pos x * (|y| *w)) + μ.E (neg x * (|y| *w)) := by
    have mul : |x*y| = |x| * |y| := by ext; simp [abs_mul]
    rw [← map_add,← add_mul,← split_abs,mul,mul_assoc,split_abs x,add_mul,map_add]
  have bound : N ≤ A+B := by
    unfold N A B
    rw [← map_add]
    apply μ.mono
    apply ContinuousMap.le_def.mpr
    intro z
    change max (-(p z*q z)) 0 * w z ≤
      max (-p z) 0 * (|q z| *w z) + max (-q z) 0 * (|p z| *w z)
    rw [← mul_assoc,← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hw z)
    rcases le_total 0 (p z) with x|x <;> rcases le_total 0 (q z) with y|y
    · simp [max_eq_right (neg_nonpos.mpr x),max_eq_right (neg_nonpos.mpr y),
        neg_nonpos.mpr (mul_nonneg x y)]
    · rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos x y)),
        max_eq_right (neg_nonpos.mpr x),max_eq_left (neg_nonneg.mpr y),abs_of_nonneg x]
      exact le_of_eq (by ring)
    · rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg x y)),
        max_eq_left (neg_nonneg.mpr x),max_eq_right (neg_nonpos.mpr y),abs_of_nonneg y]
      exact le_of_eq (by ring)
    · rw [max_eq_right (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos x y))]
      positivity
  have left : (1+a)*A ≤ a*(P+N) := by
    unfold P N A; rw [tot]; unfold SignBound at hp; linarith only [hp]
  have right : (1+b)*B ≤ b*(P+N) := by
    unfold P N B; rw [mul_comm p q,tot]; unfold SignBound at hq; linarith only [hq]
  change N ≤ _ * P
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hab])]
  linarith only [mul_le_mul_of_nonneg_left left (by positivity : 0 ≤ 1+b),
    mul_le_mul_of_nonneg_left right (by positivity : 0 ≤ 1+a),
    mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (1+a)*(1+b))]

/-- One ratio per group. No independence of the signs is required. -/
theorem grouped_nonneg (μ : Mean Ω) (p : I → C(Ω,ℝ)) (w : C(Ω,ℝ))
    (hw : ∀ z, 0 ≤ w z) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (budget : ∑ i, r i ≤ 1)
    (cert : ∀ i, SignBound μ (r i) (p i) (pos (rest p i)*w)) :
    0 ≤ μ.E ((∏ i, p i)*w) := by
  have h := crossing_rates μ r hr p w hw cert
  have nn := μ.nonneg (pos (∏ i, p i)*w) fun z => mul_nonneg (le_max_right _ _) (hw z)
  rw [split_signed (∏ i, p i),sub_mul,map_sub]
  exact sub_nonneg.mpr (h.trans (mul_le_of_le_one_left nn budget))

end Werner
