import Merge.ThirdOutcome

/-! Third scores for the fixed probe. Every constant convex combination
gives exactly the midpoint average. Pointwise the interval shrinks with n.
The two orders of quantification are kept separate. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def mixScores (_hn : 0 < n) (t : ℝ) (z : Seeds n) : Fin 3 → ℝ :=
  let a := response (bob n) (effect n 1) z
  let b := response (bob n) (effect n (-1)) z
  ![a,b,t*a+(1-t)*b]

def mix (hn : 0 < n) (t : ℝ) (z : Seeds n) : ℝ :=
  ∑ i, ∑ j, row hn z i * row hn z j * |mixScores hn t z i - mixScores hn t z j|

def meanMix (hn : 0 < n) (t : ℝ) := ∑ z, mass z * mix hn t z

private theorem scalar (p : Fin 3 → ℝ) (a b t : ℝ) :
    let r : Fin 3 → ℝ := ![a,b,t*a+(1-t)*b]
    (∑ i, ∑ j, p i*p j*|r i-r j|) =
      2*|a-b| *(p 0*p 1 + p 2*(|1-t| *p 0 + |t| *p 1)) := by
  dsimp
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    sub_self,abs_zero,mul_zero,zero_add,add_zero]
  rw [show Matrix.vecHead (Matrix.vecTail ![b,t*a+(1-t)*b]) = t*a+(1-t)*b by rfl]
  rw [abs_sub_comm b a,abs_sub_comm (t*a+(1-t)*b) a,abs_sub_comm (t*a+(1-t)*b) b,
    show a-(t*a+(1-t)*b) = (1-t)*(a-b) by ring,
    show b-(t*a+(1-t)*b) = t*(b-a) by ring,abs_mul,abs_mul,abs_sub_comm b a]
  ring

private theorem values (hn : 0 < n) (z : Seeds n) (h : ∀ i, active (z i) ≠ 0) :
    row hn z 0 = scale n * (1 + G z * (Z z).im) ∧
    row hn z 1 = scale n * (1 - G z * (Z z).im) ∧ row hn z 2 = 1 - 2*scale n := by
  have d (v : Word n) : tensor (alice n) v v z = (scale n:ℂ) := by
    rw [tensor,ContinuousMap.prod_apply]
    change (∏ i, K (z i) (v i) (v i)) = _
    simp only [diag_A _ (h _),prod_const,card_univ,Fintype.card_fin,scale]
    push_cast; rfl
  have y : tensor (alice n) (lo n) (hi n) z = conj ((scale n:ℂ)*((G z:ℂ)*Z z)) := by
    rw [← across_K,tensor,tensor,ContinuousMap.prod_apply,ContinuousMap.prod_apply,map_prod]
    exact prod_congr rfl fun i _ => (K_star _ _ _).symm
  have e := effect_eval (alice n) z _ _ (d _) (d _) (across_K z) y 1
  change row hn z 0 = scale n + 1*((scale n:ℂ)*((G z:ℂ)*Z z)).im at e
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,one_mul] at e
  have r := row_sum hn z
  rw [Fin.sum_univ_three] at r
  have a := row_active hn z h
  constructor
  · linarith
  constructor <;> linarith

def tilt (z : Seeds n) := G z * (Z z).im

theorem mix_formula (hn : 0 < n) (t : ℝ) (z : Seeds n) :
    mix hn t z = 4 * scale n ^ 2 * |(Z z).im| *
      (scale n * (1 - tilt z ^ 2) +
        (1 - 2*scale n) * (|1-t| + |t| + (|1-t|-|t|)*tilt z)) := by
  let a := response (bob n) (effect n 1) z
  let b := response (bob n) (effect n (-1)) z
  have e : mix hn t z = 2*|a-b| *(row hn z 0*row hn z 1 +
      row hn z 2*(|1-t| *row hn z 0 + |t| *row hn z 1)) := scalar (row hn z) a b t
  rw [e,show a-b = 2*scale n*(Z z).im from bdiff z]
  by_cases h : ∀ i, active (z i) ≠ 0
  · obtain ⟨p,q,r⟩ := values hn z h
    rw [p,q,r,abs_mul,abs_of_pos (show 0 < 2*scale n by unfold scale; positivity),tilt]
    ring
  · simp [(dead z h).2.2]

theorem convex_formula (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (z : Seeds n) :
    mix hn t z = 4 * scale n ^ 2 * |(Z z).im| *
      (1 - scale n - scale n * tilt z ^ 2 + (1-2*t)*(1-2*scale n)*tilt z) := by
  rw [mix_formula,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]; ring

theorem half_turn (i : Fin n) (z : Seeds n) :
    let w := rotate i (rotate i z)
    mass w = mass z ∧ tilt w = -tilt z ∧ |(Z w).im| = |(Z z).im| := by
  obtain ⟨m,g,p⟩ := rotate_formula i z
  obtain ⟨m',g',p'⟩ := rotate_formula i (rotate i z)
  dsimp
  simp only [m',m,tilt,g',g,p',p,← mul_assoc,Complex.I_mul_I,neg_one_mul,Complex.neg_im,
    mul_neg,abs_neg,and_self]

theorem scale_le (hn : 0 < n) : scale n ≤ 1/8 := by
  simpa [scale] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hn

private theorem mean_formula (hn : 0 < n) (t : ℝ) :
    meanMix hn t = ∑ z : Seeds n, mass z * (4 * scale n ^ 2 * |(Z z).im| *
      (scale n * (1 - tilt z ^ 2) + (1 - 2*scale n) * (|1-t|+|t|))) := by
  let i : Fin n := ⟨0,hn⟩
  let f (z : Seeds n) := mass z * mix hn t z
  have e : ∑ z, f (rotate i (rotate i z)) = meanMix hn t := by
    rw [Equiv.sum_comp (rotate i) (fun z => f (rotate i z)),Equiv.sum_comp (rotate i) f]; rfl
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [← e]
  rw [meanMix,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro z _
  obtain ⟨m,v,a⟩ := half_turn i z
  unfold f
  rw [mix_formula,mix_formula,m,v,a]
  ring

theorem mean_convex (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    meanMix hn t = meanMix hn (1/2) := by
  rw [mean_formula,mean_formula,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  norm_num [abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]

theorem mean_nonnegative (hn : 0 < n) (t : ℝ) : 0 ≤ meanMix hn t := by
  have base : 0 ≤ meanMix hn (1/2) := by
    apply sum_nonneg
    intro z _
    apply mul_nonneg (mass_nn _)
    have e : mixScores hn (1/2) z = scores hn z := by
      let a := response (bob n) (effect n 1) z
      let b := response (bob n) (effect n (-1)) z
      change ![a,b,1/2*a+(1-1/2)*b] = (![a,b,(a+b)/2] : Fin 3 → ℝ)
      rw [show 1/2*a+(1-1/2)*b = (a+b)/2 by ring]
    rw [mix,e]
    exact pooled hn z
  refine base.trans ?_
  rw [mean_formula,mean_formula]
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (mass_nn _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by linarith [scale_le hn])
  have e := abs_add_le (1-t) t
  rw [sub_add_cancel,abs_one] at e
  norm_num [abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]
  exact e

end Werner.Merge.Lending.Probe
