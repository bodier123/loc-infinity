module

public import Werner.SwapMenu
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
/-!
A first-failure argument with a signed density. The bounds at time k are
only for its projection onto that prefix. The density itself may have huge
absolute mass. The proof does not apply a union bound to a signed measure.
-/
noncomputable section
open Finset MeasureTheory
namespace Werner.Swap

def total (n : ℕ) (w f : ℕ → ℝ) := ∑ i ∈ range n, w i * f i
def acc (f : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, f i

theorem abel {n : ℕ} {w f : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (desc : ∀ i, w (i+1) ≤ w i)
    (h : ∀ k, k ≤ n → acc f k ≤ 0) : total n w f ≤ 0 := by
  have strong : ∀ k ≤ n, total k w f ≤ w k * acc f k := by
    intro k
    induction k with
    | zero => simp [total,acc]
    | succ k ih =>
      intro hk
      have hstep : total (k+1) w f = total k w f + w k*f k := sum_range_succ _ _
      have hs : acc f (k+1) = acc f k + f k := sum_range_succ _ _
      rw [hstep]
      apply le_trans _ (mul_le_mul_of_nonpos_right (desc k) (h (k+1) hk))
      rw [hs,mul_add]
      exact add_le_add_left (ih (by omega)) _
  exact (strong n le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos (hw n) (h n le_rfl))

/-- Score bound on any path that survives both tests. q,h are the target
and the hidden scores. d is the centered, weight-normalized Doob increment. -/
theorem path_bound {n : ℕ} {w q h d : ℕ → ℝ} {u v L : ℝ}
    (hw : ∀ i, 0 ≤ w i) (desc : ∀ i, w (i+1) ≤ w i)
    (hq : ∀ k, k ≤ n → acc (fun i => q i - h i - u) k ≤ 0)
    (hd : ∀ k, k ≤ n → acc (fun i => d i - v) k ≤ 0)
    (finish : total n w h ≤ L + total n w d) :
    total n w q ≤ L + (u+v)*(∑ i ∈ range n, w i) := by
  have a := abel hw desc hq
  have b := abel hw desc hd
  simp only [total,mul_sub,sum_sub_distrib,← sum_mul] at a b
  unfold total at finish ⊢
  linarith only [a,b,finish]

variable {A Ω : Type} [Fintype A] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- A path is a whole answer string and the hidden variables. -/
structure Record (A Ω : Type) where
  h : A → Ω → ℕ → ℝ
  d : Ω → ℕ → ℝ
  density : A → Ω → ℝ

def safe (r : Record A Ω) (q : ℕ → ℝ) (u v : ℝ) (k : ℕ) (a : A) (z : Ω) : Prop :=
  ∀ j ≤ k, acc (fun i => q i-r.h a z i-u) j ≤ 0 ∧ acc (fun i => r.d z i-v) j ≤ 0

open Classical in
def active (r : Record A Ω) (q : ℕ → ℝ) (u v : ℝ) (k : ℕ) (z : Ω) :=
  ∑ a, if safe r q u v k a z then r.density a z else 0

open Classical in
def exitAt (r : Record A Ω) (q : ℕ → ℝ) (u v : ℝ)
    (k : ℕ) (a : A) (z : Ω) : ℝ :=
  if safe r q u v k a z ∧ ¬safe r q u v (k+1) a z then 1 else 0

omit [MeasurableSpace Ω] in
theorem drop_eq (r : Record A Ω) (q : ℕ → ℝ) (u v : ℝ) (k : ℕ) (z : Ω) :
    active r q u v k z - active r q u v (k+1) z =
    ∑ a, r.density a z * exitAt r q u v k a z := by
  classical
  unfold active
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hk : safe r q u v (k+1) a z
  · have hp : safe r q u v k a z := fun j hj => hk j (by omega)
    simp [hp,hk,exitAt]
  · simp [exitAt,hk]

omit [MeasurableSpace Ω] [Fintype A] in
theorem exit_cases (r : Record A Ω) (q : ℕ → ℝ) (u v : ℝ)
    (k : ℕ) (a : A) (z : Ω)
    (h : safe r q u v k a z ∧ ¬safe r q u v (k+1) a z) :
    0 < acc (fun i => q i-r.h a z i-u) (k+1) ∨
    0 < acc (fun i => r.d z i-v) (k+1) := by
  by_contra! ht
  apply h.2
  intro j hj
  rcases eq_or_lt_of_le hj with e|e
  · subst j; exact ht
  · exact h.1 j (by omega)

/-- α is an upper bound for the second-moment exponent per term.
b is the number of trusted registers. R is the number of repeated rows. -/
structure Rates (α b u v ξ : ℝ) : Prop where
  u_pos : 0 < u
  v_pos : 0 < v
  xi_pos : 0 < ξ
  b_pos : 0 < b
  score_gap : α + 2*ξ ≤ 4*b*u^2
  max_gap : α + 2*ξ ≤ 2*v^2

/-- Analytic inputs at a prefix. The tower identity is only needed for
first exits. coeff contracts the unseen suffix. gate averages the exit
and any acceptance indicator over auxiliary variables in the prefix.
For the disjoint version it is pass probability times the exit indicator.
For the overlapping version it integrates the first exit over the U draws. -/
structure Stage (μ : Measure Ω) (r : Record A Ω) (q : ℕ → ℝ) (u v : ℝ)
    (k : ℕ) (α b T : ℝ) where
  coeff : A → Ω → ℝ
  gate : A → Ω → ℝ
  S : Ω → ℝ
  bad : Ω → ℝ
  tower : (∫ z, ∑ a, r.density a z * exitAt r q u v k a z ∂μ) =
      ∫ z, ∑ a, coeff a z * gate a z ∂μ
  int_drop : Integrable (fun z => ∑ a, coeff a z * gate a z) μ
  int_moment : Integrable (fun z => S z ^ 2) μ
  int_bad : Integrable bad μ
  weight : ∀ z, ∑ a, |coeff a z| ≤ S z
  sq : (∫ z, S z ^ 2 ∂μ) ≤ Real.exp (α*T)
  gate_prob : ∀ a z, 0 ≤ gate a z ∧ gate a z ≤ 1
  gate_tail : ∀ a z, ¬0 < acc (fun i => r.d z i-v) (k+1) →
    gate a z ≤ Real.exp (-(2*b*u^2)*T)
  flag : ∀ z, 0 ≤ bad z
  mark : ∀ z, 0 < acc (fun i => r.d z i-v) (k+1) → 1 ≤ bad z
  tail : (∫ z, bad z ∂μ) ≤ Real.exp (-(2*v^2)*T)

private theorem quad (r s p t : ℝ) (hr : 0 < r)
    (hp : p^2 ≤ t) : 2*(s*p) ≤ r⁻¹*s^2 + r*t := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne',one_mul]
  nlinarith only [sq_nonneg (s-r*p),mul_le_mul_of_nonneg_left hp (sq_nonneg r)]

variable {r : Record A Ω} {q : ℕ → ℝ} {u v α b T ξ : ℝ} {k : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Stage.point (s : Stage μ r q u v k α b T) (z : Ω) (l : ℝ) (hl : 0 < l) :
    2*(∑ a, s.coeff a z * s.gate a z) ≤
      l⁻¹*(s.S z)^2 + l * (Real.exp (-(4*b*u^2)*T) + s.bad z) := by
  classical
  let B := Real.exp (-(2*b*u^2)*T)
  let p := if 0 < acc (fun i => r.d z i-v) (k+1) then (1:ℝ) else B
  have pe : B^2 = Real.exp (-(4*b*u^2)*T) := by
    rw [pow_two]; unfold B; rw [← Real.exp_add]; congr 1; ring
  have pp : 0 ≤ p := by unfold p B; split <;> positivity
  have hp : p^2 ≤ Real.exp (-(4*b*u^2)*T) + s.bad z := by
    unfold p; split
    next h => rw [one_pow]; exact (s.mark z h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    next => rw [pe]; exact le_add_of_nonneg_right (s.flag z)
  have hsum : (∑ a, s.coeff a z * s.gate a z) ≤
      s.S z * p := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (s.weight z) pp)
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    apply mul_le_mul (le_abs_self _) _ (s.gate_prob a z).1 (abs_nonneg _)
    unfold p; split
    · exact (s.gate_prob a z).2
    next hm => exact s.gate_tail a z hm
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans
    (quad l (s.S z) p _ hl hp)


theorem Stage.exit_bound (s : Stage μ r q u v k α b T)
    (rates : Rates α b u v ξ) (ht : 0 ≤ T)
    (f : Integrable (active r q u v k) μ)
    (g : Integrable (active r q u v (k+1)) μ) :
    (∫ z, active r q u v k z ∂μ) - (∫ z, active r q u v (k+1) z ∂μ)
      ≤ 2 * Real.exp (-ξ*T) := by
  let l := Real.exp ((α+ξ)*T)
  have hl : 0 < l := Real.exp_pos _
  let v₀ := Real.exp (-(4*b*u^2)*T)
  have m := (s.int_moment.const_mul l⁻¹)
  have a := integrable_const (μ:=μ) v₀
  have bt := (a.add s.int_bad).const_mul l
  have step := integral_mono (s.int_drop.const_mul (2:ℝ)) (m.add bt)
    (show _ ≤ _ from fun z => s.point z l hl)
  rw [integral_const_mul,integral_add' m bt,integral_const_mul,integral_const_mul,
      integral_add' a s.int_bad,integral_const] at step
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at step
  rw [← integral_sub f g]
  simp_rw [drop_eq]
  rw [s.tower]
  have hx := step.trans (add_le_add
    (mul_le_mul_of_nonneg_left s.sq (inv_nonneg.mpr hl.le))
    (mul_le_mul_of_nonneg_left (add_le_add_right s.tail v₀) hl.le))
  have h1 : l⁻¹*Real.exp (α*T) = Real.exp (-ξ*T) := by
    unfold l; rw [← Real.exp_neg,← Real.exp_add]; congr 1; ring
  have h2 : l*v₀ ≤ Real.exp (-ξ*T) := by
    unfold l v₀
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right rates.score_gap ht]
  have h3 : l*Real.exp (-(2*v^2)*T) ≤ Real.exp (-ξ*T) := by
    unfold l
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right rates.max_gap ht]
  linarith only [hx,h1,h2,h3,Real.exp_pos (-ξ*T)]

/-- The initial total is the physical probability of all threshold tests.
The definition does not assume any positive mass at the terminal time. -/
structure Run (μ : Measure Ω) (r : Record A Ω) (n : ℕ) (w q : ℕ → ℝ)
    (L u v α b R : ℝ) where
  initial : 1/2 ≤ ∫ z, active r q u v 0 z ∂μ
  finite : ∀ k ≤ n, Integrable (active r q u v k) μ
  stages : ∀ k < n, Stage μ r q u v k α b (((k:ℝ)+1)*R)
  final_score : ∀ a z, r.density a z ≠ 0 → total n w (r.h a z) ≤ L + total n w (r.d z)

variable {n : ℕ} {w : ℕ → ℝ} {L R : ℝ}

theorem Run.survival (run : Run μ r n w q L u v α b R)
    (rates : Rates α b u v ξ) (hr : 0 ≤ R) (big : 4*(n:ℝ) < ξ*R+1) :
    ∃ a z, safe r q u v n a z ∧ r.density a z ≠ 0 := by
  let P (i : ℕ) := ∫ z, active r q u v i z ∂μ
  have step (i : ℕ) (hi : i ∈ range n) :
      P i - P (i+1) ≤ 2 * Real.exp (-ξ*R) := by
    have hin := mem_range.mp hi
    apply ((run.stages i hin).exit_bound rates (by positivity)
      (run.finite i hin.le) (run.finite (i+1) hin)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    have h : R ≤ ((i:ℝ)+1)*R := by nlinarith [mul_nonneg (Nat.cast_nonneg i) hr]
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr rates.xi_pos.le)
  have s := sum_le_sum (s:=range n) step
  have telesc : (∑ i ∈ range n, (P i - P (i+1))) = P 0 - P n := by
    rw [sum_sub_distrib]; have tt := sum_range_sub P n; rw [sum_sub_distrib] at tt; linarith
  rw [telesc,sum_const,card_range,nsmul_eq_mul] at s
  have hsmall : n * (2*Real.exp (-ξ*R)) < 1/2 := by
    rw [neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    linarith only [big,Real.add_one_le_exp (ξ*R)]
  have h0 : 1/2 ≤ P 0 := run.initial
  have hpos : 0 < P n := by linarith only [s,hsmall,h0]
  by_contra hx
  have empty : ∀ z, active r q u v n z = 0 := by
    intro z; unfold active; apply sum_eq_zero
    intro a _
    split
    next hh => exact Classical.byContradiction (fun hne => hx ⟨a,z,hh,hne⟩)
    next => rfl
  unfold P at hpos
  simp [empty] at hpos

theorem Run.bound (run : Run μ r n w q L u v α b R)
    (rates : Rates α b u v ξ) (hr : 0 ≤ R) (big : 4*(n:ℝ) < ξ*R+1)
    (hw : ∀ i, 0 ≤ w i) (desc : ∀ i, w (i+1) ≤ w i) :
    total n w q ≤ L + (u+v)*(∑ i ∈ range n, w i) := by
  obtain ⟨a,z,h,hnz⟩ := run.survival rates hr big
  exact path_bound hw desc (fun j hj => (h j hj).1) (fun j hj => (h j hj).2)
    (run.final_score a z hnz)

/-- Abstract repetition interface. The size and spaces may depend on the
tolerance. The law μ is positive. Only the *density* is signed. -/
def Trials (w : ℕ → ℝ) (n : ℕ) (Q L u v α b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ threshold : ℝ,
    ∃ (A Ω : Type) (_ : Fintype A) (_ : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (r : Record A Ω)
      (q : ℕ → ℝ) (R : ℝ), threshold < R ∧ Q - δ ≤ total n w q ∧
        Nonempty (Run μ r n w q L u v α b R)

/-- The length of the menu and the number of answers have disappeared
from the price. All the dependence on weights is in their sum. -/
theorem price {Q : ℝ} (runs : Trials w n Q L u v α b)
    (rates : Rates α b u v ξ) (hw : ∀ i, 0 ≤ w i)
    (desc : ∀ i, w (i+1) ≤ w i) :
    Q - L ≤ (u+v)*(∑ i ∈ range n, w i) := by
  by_contra! h
  let δ := (Q-L-(u+v)*(∑ i ∈ range n, w i))/2
  have hp : 0 < δ := by unfold δ; linarith
  have hx := rates.xi_pos
  obtain ⟨A,Ω,fa,mo,μ,pr,r,g,R,hr,hg,⟨run⟩⟩ := runs δ hp (4*n/ξ)
  have hr0 : 0 ≤ R := (show (0:ℝ) ≤ 4*n/ξ by positivity).trans hr.le
  have hbig : 4*(n:ℝ) < ξ*R+1 := by linarith only [(div_lt_iff₀ hx).mp hr]
  have hd := run.bound rates hr0 hbig hw desc
  unfold δ at hg
  linarith only [h,hg,hd]

end Werner.Swap
