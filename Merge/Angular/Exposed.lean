module

public import Merge.Angular.Variation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
/-! A qualitative form of the finite product obstruction. A single
negative level of the score is enough if it is exposed by x = 0 and
every other level has a positive weight. The tilt is constructed here. -/

noncomputable section
open Finset
namespace Werner.Merge.Lending.Angular
variable {S : Type} [Fintype S]

theorem exposed (w x : S → ℝ) (hn : ∀ s, 0 ≤ x s)
    (good : ∀ s, 0 < x s → 0 < w s)
    (bad : ∀ s, x s = 0 → w s < 0)
    (hz : ∃ s, x s = 0) (hp : ∃ s, 0 < x s) :
    ∃ (a b : ℝ) (N : ℕ), ∀ n ≥ N,
      (∑ z : Fin n → S, (∏ i, w (z i)) *
         |variation x (fun s => a - b*x s) z|) < 0 := by
  let A := ∑ s, w s * x s
  let B := ∑ s, if x s = 0 then 0 else w s
  let D := -(∑ s, if x s = 0 then w s else 0)
  have k (s) : 0 ≤ w s * x s := by
    rcases (hn s).eq_or_lt with u|u
    · rw [← u,mul_zero]
    · exact (mul_pos (good s u) u).le
  have pa : 0 < A := by
    obtain ⟨s,hs⟩ := hp
    exact sum_pos' (fun s _ => k s) ⟨s,mem_univ _,mul_pos (good s hs) hs⟩
  have pd : 0 < D := by
    obtain ⟨s,hs⟩ := hz
    apply neg_pos.mpr
    apply sum_neg'
    · intro i _
      split
      next e => exact (bad i e).le
      · exact le_rfl
    · exact ⟨s,mem_univ _,by rw [if_pos hs]; exact bad s hs⟩
  let v (s) := w s / A
  let y (s) := A/D - B/D*x s
  have e (s) : tilt v x s = w s*x s/A := by
    rw [tilt,abs_of_nonneg (hn s)]
    unfold v; ring
  have pv (s) : 0 ≤ tilt v x s := (e s).symm ▸ div_nonneg (k s) pa.le
  have one : ∑ s, tilt v x s = 1 := by
    simp only [e,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pa.ne'
  have drop (s) : atom v x y s = (if x s = 0 then w s else 0) / D := by
    unfold atom
    split
    next h =>
      rw [show y s = A/D by simp [y,h],abs_of_pos (div_pos pa pd)]
      unfold v
      field_simp
    · rw [zero_div]
  have loss : ∑ s, atom v x y s = -1 := by
    simp only [drop,div_eq_mul_inv,← sum_mul]
    rw [show (∑ s, if x s = 0 then w s else 0) = -D by simp [D]]
    rw [neg_mul]
    exact congrArg Neg.neg (mul_inv_cancel₀ pd.ne')
  have part (s) : tilt v x s * (y s / x s) =
      (if x s = 0 then 0 else w s) / D - B/D * tilt v x s := by
    rw [e]
    unfold y
    split
    next h => simp [h]
    next h => field_simp
  have center : ∑ s, tilt v x s * (y s / x s) = 0 := by
    simp only [part,sum_sub_distrib,← mul_sum,one,mul_one]
    simp only [div_eq_mul_inv,← sum_mul]
    exact sub_self (B * D⁻¹)
  let V := ∑ s, tilt v x s * (y s / x s)^2
  obtain ⟨N,hN⟩ := exists_nat_gt V
  refine ⟨A/D,B/D,N+1,fun n h => ?_⟩
  have lt : V < n := hN.trans (by exact_mod_cast (show N < n by omega))
  have g := variation_negative v x y pv one loss center (show 0 < n by omega) lt
  have t (s) : w s = A*v s := (mul_div_cancel₀ _ pa.ne').symm
  have eq (z : Fin n → S) : (∏ i, w (z i)) = A^n * ∏ i, v (z i) := by
    simp only [t,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  simp only [eq,mul_assoc,← mul_sum]
  exact mul_neg_of_pos_of_neg (pow_pos pa n) g

end Werner.Merge.Lending.Angular
