module

public import Merge.CutSum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-! Signed rows may be mixed as long as each one has total mass one.
The ordered pooling sum is concave in these rows. The proof uses the
same finite cut inequality as the normalized fifteen-copy estimate. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending
variable {A D : Type} [Fintype A] [Fintype D]

theorem negative_type (w r : A → ℝ) (hw : ∑ a, w a = 0) :
    0 ≤ ∑ i, ∑ j, (-(w i * w j)) * |r i - r j| := by
  classical
  apply cut_sum
  intro S
  have h : ∑ i ∈ Sᶜ, w i = -∑ i ∈ S, w i :=
    eq_neg_of_add_eq_zero_right ((sum_add_sum_compl S w).trans hw)
  simp only [sum_neg_distrib, ← mul_sum, ← sum_mul,h,mul_neg,neg_neg]
  exact mul_self_nonneg _

/-- Clearing the uniform denominator avoids any nonempty assumption on D. -/
theorem concave_total (q : D → A → ℝ) (p r : A → ℝ)
    (hq : ∀ d, ∑ i, q d i = 1) (hp : ∑ i, p i = 1)
    (hm : ∀ i, ∑ d, q d i = Fintype.card D * p i) :
    (∑ d, ∑ i, ∑ j, q d i * q d j * |r i - r j|) ≤
      Fintype.card D * ∑ i, ∑ j, p i * p j * |r i - r j| := by
  have step (d : D) :
      (∑ i, ∑ j, q d i * q d j * |r i - r j|) ≤
        ∑ i, ∑ j, (q d i*p j + p i*q d j - p i*p j) * |r i - r j| := by
    apply sub_nonneg.mp
    rw [← sum_sub_distrib]
    refine le_trans (negative_type (fun i => q d i - p i) r
      (by rw [sum_sub_distrib,hq,hp,sub_self])) ?_
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  refine (sum_le_sum (s:=univ) fun d _ => step d).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,hm,hm,sum_const,
    card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)


variable {W : Type} [Fintype W] [DecidableEq D]

/-- Let each word x label the same experiments using its own permutation
of a common dial. Recording the dial in the answer gives an upper bound
on the average of the individual tests, even with signed rows. -/
theorem recorded_average (perm : W → Equiv.Perm D) (p r : W × D → ℝ)
    (q : D → W → ℝ)
    (hq : ∀ d, ∑ x, q d x = 1) (hp : ∑ a, p a = 1)
    (hm : ∀ x d, q d x = Fintype.card D * p (x,perm x d)) :
    (∑ d, ∑ x, ∑ y, q d x * q d y * |r (x,perm x d) - r (y,perm y d)|) ≤
      Fintype.card D * ∑ i, ∑ j, p i * p j * |r i - r j| := by
  let f (d : D) (a : W × D) := if perm a.1 d = a.2 then q d a.1 else 0
  have total (d) : ∑ a, f d a = 1 := by
    simp [Fintype.sum_prod_type,f,hq]
  have avg (a : W × D) : ∑ d, f d a = Fintype.card D * p a := by
    obtain ⟨x,u⟩ := a
    simp [f,Equiv.apply_eq_iff_eq_symm_apply,hm]
  refine le_trans (le_of_eq ?_) (concave_total f p r total hp avg)
  apply sum_congr rfl
  intro d _
  simp only [Fintype.sum_prod_type,f,ite_mul,zero_mul,mul_ite,mul_zero,
    ← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]

end Werner.Merge.Lending
