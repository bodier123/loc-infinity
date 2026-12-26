module

public import Merge.ProbeSite

@[expose] public section
/-! Evaluate the two signed responses and Bob's score difference
on the full product space. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def R (z : Seeds n) := ∏ i, active (z i)
def G (z : Seeds n) := ∏ i, gain (z i)
def Z (z : Seeds n) := ∏ i, phase (z i)
def probe (z : Seeds n) :=
    response (alice n) (effect n 1) z * response (alice n) (effect n (-1)) z *
    |response (bob n) (effect n 1) z - response (bob n) (effect n (-1)) z|

theorem across_Q (z : Seeds n) : tensor (bob n) (hi n) (lo n) z = (scale n:ℂ)*Z z := by
  rw [tensor,ContinuousMap.prod_apply]
  change (∏ i, Q (z i) 1 0) = _
  simp only [phase_Q,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Z,scale]
  push_cast; rfl

theorem across_K (z : Seeds n) :
    tensor (alice n) (hi n) (lo n) z = (scale n:ℂ)*((G z:ℂ)*Z z) := by
  rw [tensor,ContinuousMap.prod_apply]
  change (∏ i, K (z i) 1 0) = _
  simp only [phase_K,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Z,G,scale,
    Complex.ofReal_prod]
  push_cast; rfl

theorem bdiff (z : Seeds n) : response (bob n) (effect n 1) z -
    response (bob n) (effect n (-1)) z = 2*scale n*(Z z).im := by
  have y : tensor (bob n) (lo n) (hi n) z = conj ((scale n:ℂ)*Z z) := by
    rw [← across_Q]
    simp only [tensor,ContinuousMap.prod_apply,map_prod,bob,project_herm]
  have eq : effect n 1 - effect n (-1) =
      Complex.I • (dyad (hi n) (lo n) - dyad (lo n) (hi n)) := by
    ext i j
    simp only [effect,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast; ring
  have e : evalC (bob n) (effect n 1) z - evalC (bob n) (effect n (-1)) z =
      Complex.I * (evalC (bob n) (dyad (hi n) (lo n)) z - evalC (bob n) (dyad (lo n) (hi n)) z) := by
    simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      mul_sum,← sum_sub_distrib,mul_sub]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    have l := congrArg (fun m : Op n => m i j) eq
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at l
    linear_combination (tensor (bob n) j i z) * l
  rw [response,response,reC_eval,reC_eval,← Complex.sub_re,e,dyad_eval,dyad_eval,y,across_Q]
  simp only [Complex.I_mul_re,Complex.sub_im,Complex.conj_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]; ring

theorem live (z : Seeds n) (h : ∀ i, active (z i) ≠ 0) :
    R z = 1 ∧ ‖Z z‖=1 ∧ Z z ^ 12 = 1 := by
  have a (s : SiteSeed) (e : active s ≠ 0) : active s = 1 := by
    rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
    · rfl
    · exact False.elim (e rfl)
  have t : Z z ^ 12 = 1 := by
    simp only [Z,← prod_pow,phase_root _ (h _),prod_const_one]
  refine ⟨by simp [R,a _ (h _)],?_,t⟩
  have g := congrArg norm t
  rw [norm_pow,norm_one] at g
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1) (by decide : (12:ℕ) ≠ 0)).mp
    (by rw [g,one_pow])

theorem dead (z : Seeds n) (h : ¬∀ i, active (z i) ≠ 0) :
    R z = 0 ∧ G z = 0 ∧ Z z = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  have k : gain (z i) = 0 ∧ phase (z i) = 0 := by
    revert hi
    generalize z i = s
    rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
    · simp [active]
    · exact fun _ => ⟨rfl, phase_zero _ _ _⟩
  exact ⟨prod_eq_zero (mem_univ i) hi,prod_eq_zero (mem_univ i) k.1,
    prod_eq_zero (mem_univ i) k.2⟩

theorem evaluate (z : Seeds n) :
    probe z = 2*scale n^3*(|(Z z).im| - G z^2 * |(Z z).im|^3) := by
  unfold probe
  rw [bdiff]
  by_cases h : ∀ i, active (z i) ≠ 0
  · have d (v : Word n) : tensor (alice n) v v z = (scale n:ℂ) := by
      rw [tensor,ContinuousMap.prod_apply]
      change (∏ i, K (z i) (v i) (v i)) = _
      simp only [diag_A _ (h _),prod_const,card_univ,Fintype.card_fin,scale]
      push_cast; rfl
    have y : tensor (alice n) (lo n) (hi n) z = conj ((scale n:ℂ)*((G z:ℂ)*Z z)) := by
      rw [← across_K,tensor,tensor,ContinuousMap.prod_apply,ContinuousMap.prod_apply,map_prod]
      exact prod_congr rfl fun i _ => (K_star _ _ _).symm
    have e := effect_eval (alice n) z _ _ (d _) (d _) (across_K z) y
    have a : 0 < scale n := by unfold scale; positivity
    rw [e,e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*scale n),pow_succ |(Z z).im| 2,sq_abs]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · simp [(dead z h).2.2]

end Werner.Merge.Lending.Probe
