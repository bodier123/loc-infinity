import Merge.Charges

/-! Charge both single flips at a site to the same pair of masks with that
site clear. This uses a joint estimate, without assuming two independent
bounds or changing the signed coefficients. -/

noncomputable section
open Finset
namespace Werner.Merge.Lending.JointFlip

variable {n : ℕ}

private theorem twice (i : Fin n) (f : Mask n) : toggle i (toggle i f) = f := by
  funext j
  by_cases h : j = i
  · subst j; rw [at_toggle, at_toggle, Bool.not_not]
  · rw [away_toggle h, away_toggle h]

private theorem clear {i : Fin n} {f : Mask n} (h : f i = false) :
    factor f = -161 * factor (toggle i f) := by
  have t := factor_toggle (f := toggle i f) (i := i) (by rw [at_toggle,h]; rfl)
  rwa [twice] at t

private theorem charge {a b c s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (cost : 2*(s+t) ≤ 23*u) (l : c = -161*a) (r : c = -161*b) :
    322 * (max (-(a*s)) 0 + max (-(b*t)) 0) ≤ 23 * max (c*u) 0 := by
  rcases le_total c 0 with h|h
  · have p := mul_nonneg (show 0 ≤ a by linarith) hs
    have q := mul_nonneg (show 0 ≤ b by linarith) ht
    rw [max_eq_right (neg_nonpos.mpr p), max_eq_right (neg_nonpos.mpr q)]
    linarith only [le_max_right (c*u) 0]
  · have p := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by linarith) hs
    have q := mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by linarith) ht
    rw [max_eq_left (neg_nonneg.mpr p), max_eq_left (neg_nonneg.mpr q)]
    linarith only [mul_le_mul_of_nonneg_left cost h, congrArg (· * s) l,
      congrArg (· * t) r, le_max_left (c*u) 0]

theorem parity (T : Mask n → Mask n → ℝ) (pos : ∀ f g, 0 ≤ T f g)
    (both : ∀ f g i, f i = false → g i = false →
      2 * (T (toggle i f) g + T f (toggle i g)) ≤ 23 * T f g)
    (budget : n ≤ 14) :
    0 ≤ ∑ f, ∑ g, factor f * factor g * T f g := by
  let V (f g : Mask n) := factor f * factor g * T f g
  let P (f g : Mask n) := max (V f g) 0
  let N (f g : Mask n) := max (-(V f g)) 0
  let L (i : Fin n) (f g : Mask n) := if f i = true ∧ g i = false then N f g else 0
  let R (i : Fin n) (f g : Mask n) := if f i = false ∧ g i = true then N f g else 0
  have nn (i f g) : 0 ≤ L i f g + R i f g := by
    have h : 0 ≤ N f g := le_max_right _ _
    unfold L R
    split_ifs <;> linarith
  have cover (f g) : 322 * N f g ≤ ∑ i, 322 * (L i f g + R i f g) := by
    have u (i) (_ : i ∈ univ) : 0 ≤ 322 * (L i f g + R i f g) :=
      mul_nonneg (by norm_num) (nn i f g)
    by_cases h : f = g
    · subst g
      have a : 0 ≤ V f f := mul_nonneg (mul_self_nonneg _) (pos _ _)
      rw [show N f f = 0 from max_eq_right (neg_nonpos.mpr a),mul_zero]
      exact sum_nonneg u
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply le_trans _ (single_le_sum u (mem_univ i))
      cases a : f i <;> cases b : g i <;> simp [L,R,a,b] at hi ⊢
  have each (i f g) :
      322 * (L i (toggle i f) g + R i f (toggle i g)) ≤ 23 * P f g := by
    have p : 0 ≤ P f g := le_max_right _ _
    by_cases h : f i = false ∧ g i = false
    · simp only [L, R, at_toggle, h.1, h.2, Bool.not_false, and_self, if_true]
      exact charge (pos _ _) (pos _ _) (both f g i h.1 h.2)
        (by rw [clear h.1, mul_assoc]) (by rw [clear h.2]; ring)
    · simp [L, R, at_toggle, h]
      linarith
  have cost (i : Fin n) :
      (∑ f, ∑ g, 322 * (L i f g + R i f g)) ≤ 23 * (∑ f, ∑ g, P f g) := by
    have s := sum_le_sum (s := univ) fun f _ =>
      sum_le_sum (s := univ) fun g _ => each i f g
    simp only [sum_add_distrib, ← mul_sum] at s ⊢
    rw [Equiv.sum_comp (toggle i) (fun f => ∑ g, L i f g)] at s
    simp_rw [Equiv.sum_comp (toggle i) (R i _)] at s
    exact s
  have total := sum_le_sum (s := univ) fun f _ =>
    sum_le_sum (s := univ) fun g _ => cover f g
  conv_rhs at total =>
    arg 2
    ext f
    rw [sum_comm]
  rw [sum_comm (f := fun f i => ∑ g, 322 * (L i f g + R i f g))] at total
  have u := total.trans (sum_le_sum (s := univ) fun i _ => cost i)
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at u
  have e (f g) : factor f * factor g * T f g = P f g - N f g := by
    change V f g = max (V f g) 0 - max (-(V f g)) 0
    rcases le_total (V f g) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have p : 0 ≤ ∑ f, ∑ g, P f g :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _
  have c : (n:ℝ) ≤ 14 := by exact_mod_cast budget
  simp only [e, sum_sub_distrib]
  linarith only [u, p, mul_le_mul_of_nonneg_right c p]

end Werner.Merge.Lending.JointFlip
