module

public import Merge.TwelvePool
public import Merge.Lending

@[expose] public section
/-! A negative term must have a mismatch between the two masks.
For each site, combine the costs of the 10 and 01 children of a 00
parent. If several sites differ, two half charges suffice. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending
variable {n : ℕ}

private theorem undo_bit (f : Mask n) (i : Fin n) (h : f i = false) :
    factor f = -161 * factor (toggle i f) := by
  have t : toggle i (toggle i f) = f := by
    funext j
    by_cases e : j=i
    · subst j; simp [at_toggle]
    · rw [away_toggle e,away_toggle e]
  have a := factor_toggle (show toggle i f i = true by simp [at_toggle,h])
  rwa [t] at a

private theorem joint_charge {C w b c d x y z : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (hc : 0 ≤ C) (bound : w*(x + y) ≤ C*z) (hb : d = -161*b) (hd : d = -161*c) :
    161 * (w*max (-(b*x)) 0 + w*max (-(c*y)) 0) ≤ C * max (d*z) 0 := by
  have e : c = b := by linarith
  subst c
  rcases le_total 0 b with h|h
  · rw [max_eq_right (neg_nonpos.mpr (mul_nonneg h px)),
      max_eq_right (neg_nonpos.mpr (mul_nonneg h py)),mul_zero,add_zero,mul_zero]
    exact mul_nonneg hc (le_max_right _ _)
  · rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h px)),
      max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h py)),hb]
    linarith only [mul_le_mul_of_nonpos_left bound h,
      mul_le_mul_of_nonneg_left (le_max_left (-161*b*z) 0) hc]

private theorem twice (i : Fin n) (f : Mask n) : toggle i (toggle i f) = f := by
  funext j
  by_cases e : j=i
  · subst j; simp [at_toggle]
  · rw [away_toggle e,away_toggle e]

theorem weighted_parity_bound {C : ℝ} (T : Mask n → Mask n → ℝ)
    (pos : ∀ f g, 0 ≤ T f g) (w : Mask n → Mask n → ℝ)
    (half : ∀ f g, 1/2 ≤ w f g) (full : ∀ f, 1 ≤ w f f)
    (joint : ∀ f g i, f i = false → g i = false →
      w f g * (T (toggle i f) g + T f (toggle i g)) ≤ C * T f g)
    (hc : 0 ≤ C) (budget : C*n ≤ 161) :
    0 ≤ ∑ f, ∑ g, factor f * factor g * T f g := by
  let V (f g : Mask n) := factor f * factor g * T f g
  let P (f g : Mask n) := max (V f g) 0
  let N (f g : Mask n) := max (-(V f g)) 0
  let U (i : Fin n) (f g : Mask n) :=
    if f i = true ∧ g i = false then w (toggle i f) g * N f g else 0
  let W (i : Fin n) (f g : Mask n) :=
    if f i = false ∧ g i = true then w f (toggle i g) * N f g else 0
  have nn (f g) : 0 ≤ P f g := le_max_right _ _
  have neg (f g) : 0 ≤ N f g := le_max_right _ _
  have cp (i f g) : 0 ≤ U i f g + W i f g := by
    have h (x y) := mul_nonneg (show 0 ≤ w x y by linarith [half x y]) (neg f g)
    dsimp [U,W]
    apply add_nonneg <;> split <;> simp [h]
  have cover (f g) : N f g ≤ ∑ i, (U i f g + W i f g) := by
    by_cases h : f = g
    · subst g
      have a : 0 ≤ V f f := mul_nonneg (mul_self_nonneg _) (pos _ _)
      rw [show N f f = 0 from max_eq_right (neg_nonpos.mpr a)]
      exact sum_nonneg (fun i _ => cp i _ _)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have one (j) (hj : f j ≠ g j) : 1/2*N f g ≤ U j f g + W j f g := by
      have e (x y) := mul_le_mul_of_nonneg_right (half x y) (neg f g)
      simp only [one_div] at e
      cases hf : f j <;> cases hg : g j <;> simp [U,W,hf,hg,e] at hj ⊢
    by_cases d : ∃ j, j ≠ i ∧ f j ≠ g j
    · obtain ⟨j,ne,hj⟩ := d
      have e : (∑ l ∈ ({j,i}:Finset (Fin n)), (U l f g + W l f g)) ≤
          ∑ l, (U l f g + W l f g) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => cp l f g)
      rw [sum_pair ne] at e
      linarith only [e,one i hi,one j hj]
    push Not at d
    have fg : toggle i f = g := by
      funext j
      by_cases ne : j = i
      · subst j
        cases hf : f i <;> cases hg : g i <;> simp [hf,hg,at_toggle] at hi ⊢
      · rw [away_toggle ne,d j ne]
    have gf : toggle i g = f := by rw [← fg,twice]
    apply le_trans _ (single_le_sum (fun j _ => cp j f g) (mem_univ i))
    have e (x) : N f g ≤ w x x * N f g := le_mul_of_one_le_left (neg f g) (full x)
    cases hf : f i <;> cases hg : g i <;> simp [U,W,hf,hg,fg,gf,e] at hi ⊢
  have charge (i f g) :
      161 * (U i (toggle i f) g + W i f (toggle i g)) ≤ C * P f g := by
    have t : 0 ≤ C * P f g := mul_nonneg hc (nn _ _)
    cases hf : f i <;> cases hg : g i <;> simp [U,W,at_toggle,hf,hg,t,twice]
    exact joint_charge (pos _ _) (pos _ _) hc (joint f g i hf hg)
      (by rw [undo_bit f i hf,mul_assoc]) (by rw [undo_bit g i hg]; ring)
  have cost (i : Fin n) :
      161 * (∑ f, ∑ g, (U i f g + W i f g)) ≤ C * (∑ f, ∑ g, P f g) := by
    have e := sum_le_sum (s:=univ) (fun f _ =>
      sum_le_sum (s:=univ) (fun g _ => charge i f g))
    simp only [sum_add_distrib,← mul_sum] at e ⊢
    rw [Equiv.sum_comp (toggle i) (fun f => ∑ g, U i f g)] at e
    simp_rw [Equiv.sum_comp (toggle i) (W i _)] at e
    exact e
  have total := sum_le_sum (s:=univ) (fun f _ => sum_le_sum (s:=univ) (fun g _ => cover f g))
  conv_rhs at total =>
    arg 2
    ext f
    rw [sum_comm]
  rw [sum_comm (f:=fun f i => ∑ g, (U i f g + W i f g))] at total
  have bound := sum_le_sum (s:=univ) (fun i _ => cost i)
  simp only [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have sp : 0 ≤ ∑ f, ∑ g, P f g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _
  have eq (f g) : factor f * factor g * T f g = P f g - N f g := by
    change V f g = max (V f g) 0 - max (-(V f g)) 0
    rcases le_total (V f g) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l)]; ring
    · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_zero]
  simp only [eq,sum_sub_distrib]
  linarith only [total,bound,mul_le_mul_of_nonneg_right budget sp]

theorem joint_parity_bound {C : ℕ} (T : Mask n → Mask n → ℝ) (pos : ∀ f g, 0 ≤ T f g)
    (joint : ∀ f g i, f i = false → g i = false →
      T (toggle i f) g + T f (toggle i g) ≤ (C:ℝ)/2 * T f g)
    (budget : C*n ≤ 322) :
    0 ≤ ∑ f, ∑ g, factor f * factor g * T f g := by
  apply weighted_parity_bound (C:=(C:ℝ)/2) T pos (fun _ _ => 1) (by norm_num)
    (by simp) (by simpa using joint) (by positivity)
  have h : (C:ℝ) * n ≤ 322 := by exact_mod_cast budget
  linarith

theorem safe_eleven (hn : n ≤ 11) : PairSafe n := by
  intro M N D hm hn'
  apply joint_parity_bound (C:=29) _ (table_nn M N D hm hn')
  · norm_num
    exact table_joint M N D hm hn'
  · omega

theorem through_eleven (hn : n ≤ 11) : AllMeasurementsLocal n :=
  of_safe (safe_eleven hn)

theorem safe_fourteen (hn : n ≤ 14) : PairSafe n := by
  intro M N D hm hn'
  apply joint_parity_bound (C:=23) _ (table_nn M N D hm hn')
  · norm_num
    exact Twelve.table_twelve M N D hm hn'
  · omega

theorem through_fourteen (hn : n ≤ 14) : AllMeasurementsLocal n :=
  of_safe (safe_fourteen hn)

end Werner.Merge.Lending
