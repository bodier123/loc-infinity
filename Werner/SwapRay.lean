module

public import Werner.SwapUniform

@[expose] public section
/-! Linear identities in the two-ray proof. The beta integral is not
assumed implicitly: the conditional first moment (dP + I)/(d+8) is
inserted in each computation. Also includes the scalar comparison for
the absolute pair moment and the algebra behind the two martingales. -/
noncomputable section
open Finset
namespace Werner.Swap

/-- The conditional mean of K at t=1/d is the orthogonal density. -/
theorem project_K {d : ℝ} (hd : 0 < d) (I P : ℝ) :
    (1+1/d)/7*I - (1+8/d)/7*((d*P+I)/(d+8)) = (I-P)/7 := by
  field_simp; ring

/-- The inverse of the ray smoothing recovers the input projector. -/
theorem project_R {d : ℝ} (hd : 0 < d) (I P : ℝ) :
    (1+8/d)*((d*P+I)/(d+8)) - I/d = P := by
  field_simp; ring

theorem werner_moment (t I F : ℝ) :
    (1+t)/7 * (I/8) - (1+8*t)/7*((I+F)/72) =
      ((8+t)*I - (1+8*t)*F)/504 := by ring

theorem werner_at_target (I F : ℝ) :
    ((8+1/181)*I - (1+8/181)*F)/504 = (23*I-3*F)/1448 := by ring

theorem clone_eigenvalue {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (h : r ≤ d) :
    0 ≤ (1+1/d)/7 - (1+8/d)/7*((r+1)/(r+8)) := by
  rw [show (1+1/d)/7 - (1+8/d)/7*((r+1)/(r+8)) = (d-r)/(d*(r+8)) by
    field_simp; ring]
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

/-- The basic tensor argument used by the ray comparison. The sequences
are integrated absolute products after k replacements. -/
theorem telescope_moment {a : ℝ} {n : ℕ} {f : ℕ → ℝ} (ha : 0 ≤ a)
    (base : f 0 ≤ 1)
    (step : ∀ i < n, f (i+1) ≤ (1+a)*f i) :
    f n ≤ Real.exp (n*a) := by
  have aux : ∀ k ≤ n, f k ≤ (1+a)^k := by
    intro k; induction k with
    | zero => simpa using fun _ : 0 ≤ n => base
    | succ k ih =>
      intro hk
      rw [pow_succ']
      exact (step k hk).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  rw [Real.exp_nat_mul]
  exact (aux n le_rfl).trans (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact Real.add_one_le_exp _) n)

/-- Combine the signed identity and the two bounds on lost mass.
x is η_H+η_J, w=t u^7. hneg bounds the sum of the negative moments.
low is the contribution available from the independent part of the coupling. -/
theorem pair_small {lhs rhs signed x w hneg : ℝ}
    (hx : 0 ≤ x) (hw : 0 ≤ w)
    (low : 977/1000 ≤ rhs)
    (excess : signed+2*(977/1000)*x ≤ rhs)
    (upper : lhs ≤ signed+2*(117/100)*hneg)
    (tails : hneg ≤ x/5+2*(1009/1000)*w) :
    lhs ≤ (1+49/10*w)*rhs := by
  linarith only [hx,hw,upper,tails,excess,mul_le_mul_of_nonneg_left low hw]

theorem pair_large {lhs rhs signed x w hneg : ℝ}
    (hx : 0 ≤ x) (hw : 0 ≤ w) (low : 0 ≤ rhs)
    (excess : signed+2*(977/1000)*x ≤ rhs)
    (upper : lhs ≤ signed+2*(209/100)*hneg)
    (tails : hneg ≤ (252/1000)*x) :
    lhs ≤ (1+49/10*w)*rhs := by
  linarith only [hx,upper,tails,excess,mul_nonneg low hw]

/-- Once the other sites are fixed, holding the suffix U and prefix Z
fixed gives a product kernel in the still unexposed draws. This is the
finite sum identity for averaging an exit in the two independent orders.
Indices I and J are the prefix U and suffix Z respectively. -/
theorem gate_factorization {I J : Type} [Fintype I] [Fintype J]
    (p g : I → ℝ) (q f : J → ℝ) :
    (∑ i, ∑ j, p i*q j*(f j*g i)) =
      (∑ j, q j*f j) * (∑ i, p i*g i) := by
  rw [mul_comm (∑ j, _),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Adapted hybrid scores at times 0..n give exactly the terminal charge
against a normalized forward maximum. No sign condition on individual
increments is required. -/
theorem hybrid_terminal {n : ℕ} {w q h d U V : ℕ → ℝ} {L : ℝ}
    (start : total n w q ≤ U 0)
    (steps : ∀ i < n, w i*(q i-h i) = U i - U (i+1))
    (initial : V 0 = L)
    (doob : ∀ i < n, w i*d i = V (i+1) - V i)
    (finish : U n ≤ V n) :
    total n w h ≤ L + total n w d := by
  have a : total n w q - total n w h = U 0 - U n := by
    unfold total
    rw [← sum_sub_distrib]
    apply Eq.trans (b:=∑ i ∈ range n, (U i - U (i+1)))
    · apply sum_congr rfl
      intro i hi
      rw [← mul_sub,steps i (mem_range.mp hi)]
    rw [sum_sub_distrib]
    have ht := sum_range_sub U n
    rw [sum_sub_distrib] at ht
    linarith
  have b : total n w d = V n - V 0 := by
    unfold total
    rw [← sum_range_sub V n]
    apply sum_congr rfl
    intro i hi
    exact doob i (mem_range.mp hi)
  linarith only [start,a,b,initial,finish]

/-- Chernoff step under the exponential moment hypothesis. The
application uses the forward or reverse bounded-difference estimate. -/
theorem tail_of_mgf {p x T : ℝ} (h : p * Real.exp (4*x^2*T) ≤ Real.exp (2*x^2*T)) :
    p ≤ Real.exp (-(2*x^2)*T) := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (4*x^2*T))
  rw [← Real.exp_add, show -(2*x^2)*T + 4*x^2*T = 2*x^2*T by ring]
  exact h

end Werner.Swap
