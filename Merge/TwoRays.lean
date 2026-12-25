module

public import Merge.PhaseSlice

@[expose] public section
/-! Two identities used by the phase, damped and sphere priors.
No assumption of positivity is made about the one-site Alice kernel. -/
noncomputable section
open Finset
namespace Werner.Merge
open Lending (Mask Vec pr)
variable {n : ℕ}

theorem iid_moment {S : Type} [Fintype S] (w : S → ℝ)
    (K Q : S → Letter → Letter → ℂ)
    (moment : ∀ i k j l, (∑ t, (w t:ℂ) * (K t i k * Q t j l)) = W i j k l)
    (i k j l : Word n) :
    (∑ z : Fin n → S, ((∏ s, w (z s):ℝ):ℂ) * ((∏ s, K (z s) (i s) (k s)) *
     ∏ s, Q (z s) (j s) (l s))) = Wpow i j k l := by
  simp only [Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s t => (w t:ℂ) * (K t (i s) (k s) * Q t (j s) (l s)))]
  simp only [moment,Wpow]

theorem expand_two {Ω : Type} [TopologicalSpace Ω] (L : Site Ω n)
    (M : Op n) (z : Ω) (a : Bool → ℝ) (v : Fin n → Bool → Vec)
    (split : ∀ s i j, L s i j z = ∑ b, (a b:ℂ) * pr (v s b) i j) :
    evalC L M z = ∑ f : Mask n, ((∏ s, a (f s):ℝ):ℂ) *
      (∑ i, ∑ j, M i j * ∏ s, pr (v s (f s)) (j s) (i s)) := by
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    tensor,ContinuousMap.prod_apply,mul_sum]
  rw [sum_comm (f:=fun (f : Mask n) (i : Word n) =>
    ∑ j, ((∏ s, a (f s):ℝ):ℂ) * (M i j * ∏ s, pr (v s (f s)) (j s) (i s)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f:=fun (f : Mask n) (j : Word n) =>
    ((∏ s, a (f s):ℝ):ℂ) * (M i j * ∏ s, pr (v s (f s)) (j s) (i s)))]
  apply sum_congr rfl
  intro j _
  simp_rw [split]
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [prod_mul_distrib,Complex.ofReal_prod]
  ring

/-- Triangle inequality on the same index set as the signed expansion.
The left side is useful because a strict table margin survives cancellation. -/
theorem sum_margin {Z I : Type} [Fintype Z] [Fintype I]
    (a : I → ℝ) (T : I → I → Z → ℝ) (h : ∀ i j z, 0 ≤ T i j z)
    (p : Z → ℝ) (expand : ∀ z, p z = ∑ i, ∑ j, a i*a j*T i j z)
    {c : ℝ} (hc : 0 ≤ c)
    (margin : c * (∑ i, ∑ j, |a i| *|a j| *∑ z, T i j z) ≤
      ∑ i, ∑ j, a i*a j*∑ z, T i j z) :
    c * (∑ z, |p z|) ≤ ∑ z, p z := by
  have reorder (b : I → ℝ) :
      (∑ i, ∑ j, b i*b j*∑ z, T i j z) = ∑ z, ∑ i, ∑ j, b i*b j*T i j z := by
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [reorder (fun i => |a i|),reorder a] at margin
  simp_rw [expand]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) margin
  apply sum_le_sum
  intro z _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_mul,abs_of_nonneg (h _ _ _)]

end Werner.Merge
