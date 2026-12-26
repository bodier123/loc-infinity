module

public import Merge.PairBarrier

@[expose] public section
/-! The two other pairs cover the failed pair for this particular
score list, pointwise and at all positive lengths. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def row (hn : 0 < n) (z : Seeds n) (i : Fin 3) :=
  response (alice n) ((measurement hn).effects i) z

def scores (hn : 0 < n) (z : Seeds n) : Fin 3 → ℝ :=
  let b := fun i => response (bob n) ((measurement hn).effects i) z
  ![b 0,b 1,(b 0+b 1)/2]

theorem row_sum (hn : 0 < n) (z : Seeds n) : ∑ i, row hn z i = 1 :=
  response_sum (alice n) (measurement hn) (fun _ _ => K_unit _) z

theorem row_active (hn : 0 < n) (z : Seeds n) (h : ∀ i, active (z i) ≠ 0) :
    row hn z 0 + row hn z 1 = 2*scale n := by
  have d (v : Word n) : tensor (alice n) v v z = (scale n:ℂ) := by
    rw [tensor,ContinuousMap.prod_apply]
    change (∏ i, K (z i) (v i) (v i)) = _
    simp only [diag_A _ (h _),prod_const,card_univ,Fintype.card_fin,scale]
    push_cast; rfl
  have y : tensor (alice n) (lo n) (hi n) z = conj ((scale n:ℂ)*((G z:ℂ)*Z z)) := by
    rw [← across_K,tensor,tensor,ContinuousMap.prod_apply,ContinuousMap.prod_apply,map_prod]
    exact prod_congr rfl fun i _ => (K_star _ _ _).symm
  have e := effect_eval (alice n) z _ _ (d _) (d _) (across_K z) y
  change response (alice n) (effect n 1) z + response (alice n) (effect n (-1)) z = _
  rw [e,e]; ring

theorem room (hn : 0 < n) (z : Seeds n) (h : ∀ i, active (z i) ≠ 0) :
    0 ≤ 1-scale n - scale n * G z^2 * |(Z z).im|^2 := by
  have g (s : SiteSeed) : gain s ^ 2 ≤ 2 := by
    rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
    · simp only [gain]; split <;> norm_num
    · norm_num [gain]
  have u : G z ^ 2 ≤ (2:ℝ)^n := by
    rw [G,← prod_pow]
    have e := prod_le_prod (s:=univ) (fun i _ => sq_nonneg (gain (z i))) (fun i _ => g (z i))
    simpa using e
  have v : |(Z z).im|^2 ≤ 1 := by
    have t := Complex.abs_im_le_norm (Z z)
    rw [(live z h).2.1] at t
    nlinarith [abs_nonneg (Z z).im]
  have w : scale n * G z^2 * |(Z z).im|^2 ≤ (1/4:ℝ)^n := by
    calc
      _ ≤ scale n * 2^n * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left u (by unfold scale; positivity)) v
        (sq_nonneg _) (by unfold scale; positivity)
      _ = _ := by rw [scale,mul_one,← mul_pow]; norm_num
  have d := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) hn
  have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hn
  unfold scale at *
  linarith

theorem three_sum (p : Fin 3 → ℝ) (a b : ℝ) :
    let r : Fin 3 → ℝ := ![a,b,(a+b)/2]
    (∑ i, ∑ j, p i*p j*|r i-r j|) =
      2*(p 0*p 1*|a-b|) + (p 0+p 1)*p 2*|a-b| := by
  dsimp
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    sub_self,abs_zero,mul_zero,zero_add,add_zero]
  rw [show Matrix.vecHead (Matrix.vecTail ![b,(a+b)/2]) = (a+b)/2 by rfl]
  rw [abs_sub_comm b a,abs_sub_comm ((a+b)/2) a,abs_sub_comm ((a+b)/2) b,
    show a-(a+b)/2 = (a-b)/2 by ring,show b-(a+b)/2 = (b-a)/2 by ring,
    abs_div,abs_div,abs_sub_comm b a,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- Only the specified three scores are covered. No quantifier over all
score lists or over all measurements is implicit. -/
theorem pooled (hn : 0 < n) (z : Seeds n) :
    0 ≤ ∑ i, ∑ j, row hn z i * row hn z j * |scores hn z i - scores hn z j| := by
  let a := response (bob n) (effect n 1) z
  let b := response (bob n) (effect n (-1)) z
  have e : (∑ i, ∑ j, row hn z i * row hn z j * |scores hn z i - scores hn z j|) =
      2*probe z + (row hn z 0 + row hn z 1)*row hn z 2*|a-b| :=
    three_sum (row hn z) a b
  have diff : a-b = 2*scale n*(Z z).im := bdiff z
  rw [e,evaluate,diff]
  by_cases h : ∀ i, active (z i) ≠ 0
  · have r := row_active hn z h
    have s := row_sum hn z
    rw [Fin.sum_univ_three] at s
    have d : 0 < scale n := by unfold scale; positivity
    rw [r,show row hn z 2 = 1-2*scale n by linarith,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<2*scale n)]
    have l := mul_nonneg (by positivity : (0:ℝ) ≤ 4*scale n^2*|(Z z).im|) (room hn z h)
    linarith only [l]
  · simp [(dead z h).2.2]

theorem this_test (hn : 0 < n) (z : Seeds n) (g : ℝ)
    (hg : ∀ i, scores hn z i ≤ g) : ∑ i, row hn z i * scores hn z i ≤ g := by
  have u := (pooled hn z).trans (Werner.threshold _ _ _ (row_sum hn z) hg)
  linarith
end Werner.Merge.Lending.Probe
