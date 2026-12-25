module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite threshold argument for an array whose sum across
every cut is nonnegative. Individual entries may be negative. -/
@[expose] public noncomputable section
open Finset
namespace Werner.Merge.Lending
variable {A : Type} [Fintype A] [DecidableEq A]

private theorem oriented (b : A → A → ℝ)
    (cross : ∀ S : Finset A, 0 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, b i j)
    (S : Finset A) (d : A → ℝ) (hd : ∀ i, 0 ≤ d i)
    (supp : ∀ i ∉ S, d i = 0) :
    0 ≤ ∑ i, ∑ j, b i j * max (d i - d j) 0 := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · have zero (i) : d i = 0 := supp i (by simp [e])
      simp [zero]
    obtain ⟨k,hk,hm⟩ := exists_min_image S d e
    let r (i) := max (d i-d k) 0
    have prev := ih (S.erase k) (erase_ssubset hk) r (fun _ => le_max_right _ _)
      (by
        intro i h
        by_cases eq : i = k
        · subst i; simp [r]
        · have z := supp i (fun hi => h (mem_erase.mpr ⟨eq,hi⟩))
          simp only [r,z,zero_sub,max_eq_right (neg_nonpos.mpr (hd k))])
    have inside (i) (hi : i ∈ S) : r i = d i - d k :=
      max_eq_left (sub_nonneg.mpr (hm i hi))
    have outside (i) (hi : i ∉ S) : r i = 0 := by
      simp only [r,supp i hi,zero_sub,max_eq_right (neg_nonpos.mpr (hd k))]
    have eq (i j) :
        b i j * max (d i-d j) 0 = b i j * max (r i-r j) 0 +
          (if i ∈ S then if j ∈ Sᶜ then b i j * d k else 0 else 0) := by
      by_cases f : i ∈ S <;> by_cases g : j ∈ S
      · simp only [inside i f,inside j g,sub_sub_sub_cancel_right,mem_compl,g,f]
        simp
      · rw [inside i f,outside j g,supp j g,sub_zero,sub_zero,
          max_eq_left (hd i),max_eq_left (sub_nonneg.mpr (hm _ f)),ite_eq_left f,
          ite_eq_left (mem_compl.mpr g)]
        ring
      · rw [outside i f,supp i f,ite_eq_right f,zero_sub,zero_sub,max_eq_right
            (neg_nonpos.mpr (hd j)),max_eq_right (neg_nonpos.mpr (le_max_right _ _))]
        ring
      · rw [outside i f,outside j g,supp i f,supp j g,ite_eq_right f,add_zero]
    simp only [eq,sum_add_distrib,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,
      univ_inter,← sum_mul]
    exact add_nonneg prev (mul_nonneg (cross S) (hd k))

theorem cut_sum (b : A → A → ℝ)
    (cross : ∀ S : Finset A, 0 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, b i j) (h : A → ℝ) :
    0 ≤ ∑ i, ∑ j, b i j * |h i - h j| := by
  cases isEmpty_or_nonempty A with
  | inl e => simp
  | inr e =>
    obtain ⟨k,_,m⟩ := exists_min_image univ h univ_nonempty
    obtain ⟨l,_,M⟩ := exists_max_image univ h univ_nonempty
    have pos := oriented b cross univ (fun i => h i - h k)
      (fun i => sub_nonneg.mpr (m i (mem_univ _))) (by simp)
    have neg := oriented b cross univ (fun i => h l - h i)
      (fun i => sub_nonneg.mpr (M i (mem_univ _))) (by simp)
    have eq (i j) : b i j * |h i-h j| =
        b i j * max (h i-h k-(h j-h k)) 0 + b i j * max (h l-h i-(h l-h j)) 0 := by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left]
      rcases le_total (h i) (h j) with f|f
      · rw [abs_of_nonpos (sub_nonpos.mpr f),max_eq_right (sub_nonpos.mpr f),
          max_eq_left (sub_nonneg.mpr f)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr f),max_eq_left (sub_nonneg.mpr f),
          max_eq_right (sub_nonpos.mpr f)]; ring
    simp only [eq,sum_add_distrib]
    exact add_nonneg pos neg

end Werner.Merge.Lending
