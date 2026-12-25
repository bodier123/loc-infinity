module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Parity accounting. Each negatively signed term is covered by at least
one single-bit deletion. A positive term can be used at most 2n times. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending

abbrev Mask (n : ℕ) := Fin n → Bool
variable {n : ℕ}
def coef (b : Bool) : ℝ := if b then -1/160 else 161/160
def factor (f : Mask n) := ∏ i, coef (f i)

def bneg : Equiv.Perm Bool := ⟨(!·),(!·),by intro b; cases b <;> rfl,by intro b; cases b <;> rfl⟩

def toggle (i : Fin n) : Equiv.Perm (Mask n) :=
  Equiv.piCongrRight (β₁:=fun _ : Fin n => Bool) (β₂:=fun _ : Fin n => Bool)
    (fun j => if j=i then bneg else Equiv.refl _)

theorem at_toggle (i : Fin n) (f : Mask n) : toggle i f i = !f i := by
  change (if i=i then bneg else Equiv.refl _) (f i) = _
  simp [bneg]

theorem away_toggle {j i : Fin n} (ne : j ≠ i) (f : Mask n) : toggle i f j = f j := by
  change (if j=i then bneg else Equiv.refl _) (f j) = _
  simp [ne]

theorem factor_toggle {f : Mask n} {i : Fin n} (e : f i = true) :
    factor (toggle i f) = -161 * factor f := by
  unfold factor
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => coef (f j)) (mem_univ i),
    at_toggle,e,← mul_assoc]
  congr 1
  · norm_num [coef]
  · exact prod_congr rfl fun j hj => by rw [away_toggle (mem_erase.mp hj).1]

theorem one_charge {b c u v : ℝ} (pu : 0 ≤ u) (_pv : 0 ≤ v) (uv : u ≤ 15*v)
    (bc : c = -161*b) :
    161 * max (-(b*u)) 0 ≤ 15 * max (c*v) 0 := by
  by_cases e : 0 ≤ b
  · rw [max_eq_right (by simpa using mul_nonneg e pu : -(b*u) ≤ 0),mul_zero]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  · have t : b ≤ 0 := le_of_not_ge e
    rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg t pu))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left (c*v) 0) (by norm_num : (0:ℝ) ≤ 15))
    rw [bc]
    linarith [mul_le_mul_of_nonpos_left uv t]

/-- The input is a nonnegative table of two masks, with a single-bit
estimate in both variables. No independence assumption on the table. -/
theorem parity_bound (T : Mask n → Mask n → ℝ) (pos : ∀ f g, 0 ≤ T f g)
    (left : ∀ f g i, f i = true → T f g ≤ 15 * T (toggle i f) g)
    (right : ∀ f g i, g i = true → T f g ≤ 15 * T f (toggle i g))
    (budget : 30*n ≤ 161) :
    0 ≤ ∑ f, ∑ g, factor f * factor g * T f g := by
  let V (f g : Mask n) := factor f * factor g * T f g
  let P (f g : Mask n) := max (V f g) 0
  let N (f g : Mask n) := max (-(V f g)) 0
  have nn (f g) : 0 ≤ P f g := le_max_right _ _
  have cover (f g : Mask n) :
      161 * N f g ≤ ∑ i, (15 * P (toggle i f) g + 15 * P f (toggle i g)) := by
    have cp (i : Fin n) (_ : i ∈ univ) :
        0 ≤ 15 * P (toggle i f) g + 15 * P f (toggle i g) :=
      add_nonneg (mul_nonneg (by norm_num) (nn _ _)) (mul_nonneg (by norm_num) (nn _ _))
    by_cases h : ∃ i, f i = true
    · obtain ⟨i,hi⟩ := h
      apply le_trans _ (single_le_sum cp (mem_univ i))
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (nn _ _))
      exact one_charge (pos f g) (pos _ _) (left f g i hi) (by rw [factor_toggle hi,mul_assoc])
    by_cases k : ∃ i, g i = true
    · obtain ⟨i,hi⟩ := k
      apply le_trans _ (single_le_sum cp (mem_univ i))
      apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (nn _ _))
      exact one_charge (pos f g) (pos _ _) (right f g i hi) (by rw [factor_toggle hi]; ring)
    push Not at h k
    have v : 0 ≤ V f g := by
      apply mul_nonneg _ (pos _ _)
      apply mul_nonneg <;> apply prod_nonneg
      · intro i _; simp [coef,h i]; norm_num
      · intro i _; simp [coef,k i]; norm_num
    rw [show N f g = 0 from max_eq_right (neg_nonpos.mpr v),mul_zero]
    exact sum_nonneg cp
  have cost (i : Fin n) :
      (∑ f, ∑ g, (15 * P (toggle i f) g + 15 * P f (toggle i g))) =
        30 * (∑ f, ∑ g, P f g) := by
    simp only [sum_add_distrib,← mul_sum]
    rw [Equiv.sum_comp (toggle i) (fun f => ∑ g, P f g)]
    simp_rw [Equiv.sum_comp (toggle i) (P _)]
    ring
  have total := sum_le_sum (s:=univ) (fun f _ => sum_le_sum (s:=univ) (fun g _ => cover f g))
  simp only [← mul_sum] at total
  conv_rhs at total =>
    arg 2
    ext f
    rw [sum_comm]
  rw [sum_comm (f:=fun f i => ∑ g, (15 * P (toggle i f) g + 15 * P f (toggle i g)))] at total
  simp only [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have b : 30 * (n:ℝ) ≤ 161 := by exact_mod_cast budget
  have sp : 0 ≤ ∑ f, ∑ g, P f g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _
  have eq (f g) : factor f * factor g * T f g = P f g - N f g := by
    change V f g = max (V f g) 0 - max (-(V f g)) 0
    rcases le_total (V f g) 0 with l|l
    · rw [max_eq_right l,max_eq_left (neg_nonneg.mpr l)]; ring
    · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_zero]
  simp only [eq,sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_right b sp]

end Werner.Merge.Lending
