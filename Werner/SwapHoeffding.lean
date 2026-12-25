module

public import Werner.SwapRay

@[expose] public section
/-! A one-draw Hoeffding bound from elementary exponential inequalities.
The discrete neighboring-moment ratio avoids differentiating an integral.
Only the positive parameter direction is needed for the two prefix tests. -/
noncomputable section
open MeasureTheory Real
namespace Werner.Swap

private theorem ratio {h a b x y z : ℝ}
    (hh : 0 ≤ h) (hh' : h < 1) (ha : 0 < a) (hb : b = a * exp h)
    (hx : 0 ≤ x) (lin : z + (a*b)*x ≤ (a+b)*y) :
    z*x ≤ exp (h^2/(4*(1-h))) * y^2 := by
  subst b
  have e := exp_pos h
  have h0 : 0 ≤ exp h - 1 := by linarith [add_one_le_exp h]
  have he : exp h - 1 ≤ h*exp h := by
    have hh0 := add_one_le_exp (-h)
    rw [exp_neg] at hh0
    have he0 := mul_le_mul_of_nonneg_right hh0 e.le
    rw [inv_mul_cancel₀ e.ne'] at he0
    linarith
  have he' : exp h - 1 ≤ h/(1-h) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-h)]
    nlinarith
  have hq : (exp h - 1)^2 ≤ h^2/(4*(1-h))*(4*exp h) := by
    have hprod := mul_le_mul he he' h0 (by positivity)
    rw [pow_two]
    apply hprod.trans
    have hd : 0 < 1-h := by linarith
    exact le_of_eq (by field_simp; ring)
  have hcap := mul_le_mul_of_nonneg_right
    (add_one_le_exp (h^2/(4*(1-h)))) (show 0 ≤ 4*exp h by positivity)
  have hu : (1+exp h)^2 ≤ exp (h^2/(4*(1-h)))*(4*exp h) := by
    linarith only [hcap,hq]
  have hc : 4*(a*(a*exp h))*(z*x) ≤ ((a+a*exp h)*y)^2 := by
    nlinarith [sq_nonneg ((a+a*exp h)*y - 2*(a*(a*exp h))*x),
      mul_le_mul_of_nonneg_right lin (show 0 ≤ 4*(a*(a*exp h))*x by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(a*(a*exp h)) by positivity)
  nlinarith only [hc,mul_le_mul_of_nonneg_right hu (show 0 ≤ a^2*y^2 by positivity)]

private theorem small_step {h v : ℝ} (hlt : h < 1)
    (hv : |v| ≤ h) : exp v ≤ (1+v) + h^2/(1-h) := by
  have hv' := abs_le.mp hv
  have hv1 : 0 < 1-v := by linarith
  have hh1 : 0 < 1-h := by linarith
  have he : exp v ≤ 1/(1-v) := by
    rw [le_div_iff₀ hv1]
    have hu := add_one_le_exp (-v)
    rw [exp_neg] at hu
    apply (mul_le_mul_of_nonneg_left (show 1-v ≤ (exp v)⁻¹ by linarith) (exp_pos v).le).trans
    rw [mul_inv_cancel₀ (exp_pos v).ne']
  have hv2 : v^2/(1-v) ≤ h^2/(1-h) := by
    have hsq : v^2 ≤ h^2 := by nlinarith
    exact div_le_div₀ (sq_nonneg _) hsq hh1 (by linarith)
  have hident : 1/(1-v) = (1+v) + v^2/(1-v) := by field_simp; ring
  exact he.trans (hident.le.trans (add_le_add_right hv2 _))

private theorem iteration {M : ℕ → ℝ} {u : ℝ}
    (pos : ∀ i, 0 < M i) (base : M 0 = 1) (start : M 1 ≤ exp (4*u))
    (step : ∀ i, M (i+2) * M i ≤ exp u * (M (i+1))^2) (n : ℕ) :
    M n ≤ exp (((n:ℝ)^2+7*n)/2*u) := by
  have slope : ∀ i : ℕ, M (i+1) ≤ exp ((4+(i:ℝ))*u) * M i := by
    intro i
    induction i with
    | zero => simpa [base] using start
    | succ i hi =>
      apply le_of_mul_le_mul_right _ (pos i)
      apply (step i).trans
      have eq : exp ((4+((i+1:ℕ):ℝ))*u) = exp u * exp ((4+(i:ℝ))*u) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [eq]
      nlinarith only [mul_le_mul_of_nonneg_left hi
        (mul_pos (exp_pos u) (pos (i+1))).le]
  induction n with
  | zero => simp [base]
  | succ n ih =>
    refine (slope n).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact le_of_eq (by congr 1; push_cast; ring)

private theorem fine_mesh (s : ℝ) (hs : 0 ≤ s) {z : ℝ}
    (mesh : ∀ n : ℕ, s < (n:ℝ) →
      z ≤ exp (((n:ℝ)^2+7*n)/2*((s/n)^2/(4*(1-s/n))))) :
    z ≤ exp (s^2/8) := by
  by_contra! h
  have hz := (exp_pos _).trans h
  have hlog : s^2/8 < log z := by rwa [← exp_lt_exp, exp_log hz]
  obtain ⟨n,hn⟩ := exists_nat_gt (max s ((7*s^2 + 8*s*log z)/(8*log z-s^2)))
  obtain ⟨sn,nn⟩ := max_lt_iff.mp hn
  have hp := hs.trans_lt sn
  have hl := (div_lt_iff₀ (show 0 < 8*log z-s^2 by linarith)).mp nn
  have hu := mesh n sn
  rw [← exp_log hz,exp_le_exp] at hu
  have hident : ((n:ℝ)^2+7*n)/2*((s/n)^2/(4*(1-s/n))) =
      ((n:ℝ)+7)*s^2 / (8*((n:ℝ)-s)) := by
    have hs' := sub_pos.mpr sn
    have hn' : 0 < 1-s/n := sub_pos.mpr ((div_lt_one hp).mpr sn)
    field_simp
    ring
  rw [hident,le_div_iff₀ (by linarith : 0 < 8*((n:ℝ)-s))] at hu
  linarith only [hu,hl]

/-- Hoeffding's lemma for any centered real variable supported in a
fixed interval of length one containing zero. Integrability of the
exponentials is made explicit. Apply this law at each history. -/
theorem hoeffding_unit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ℝ) {a s : ℝ}
    (ha : -1 ≤ a) (ha' : a ≤ 0) (hs : 0 ≤ s)
    (bounds : ∀ z, a ≤ X z ∧ X z ≤ a+1)
    (ix : Integrable X μ) (center : (∫ z, X z ∂μ) = 0)
    (ie : ∀ r : ℝ, Integrable (fun z => exp (r*X z)) μ) :
    (∫ z, exp (s*X z) ∂μ) ≤ exp (s^2/8) := by
  apply fine_mesh s hs
  intro n hn
  let h := s / (n:ℝ)
  have hn' := hs.trans_lt hn
  have hh : 0 ≤ h := div_nonneg hs hn'.le
  have hh' : h < 1 := (div_lt_one hn').mpr hn
  let F (i : ℕ) (z : Ω) := exp (((i:ℝ)*h)*X z)
  let M (i : ℕ) := ∫ z, F i z ∂μ
  have iF (i : ℕ) : Integrable (F i) μ := ie _
  have pos (i : ℕ) : 0 < M i := by
    have low := integral_mono (integrable_const (μ:=μ) (exp (((i:ℝ)*h)*a))) (iF i)
      (show _ ≤ _ from fun z => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (bounds z).1 (by positivity : 0 ≤ (i:ℝ)*h)))
    simp [measureReal_def] at low
    exact (exp_pos _).trans_le low
  have base : M 0 = 1 := by simp [M,F]
  have start : M 1 ≤ exp (4*(h^2/(4*(1-h)))) := by
    have ib := (integrable_const (μ:=μ) (1:ℝ)).add (ix.const_mul h)
    have bc := integrable_const (μ:=μ) (h^2/(1-h))
    have point : ∀ z, F 1 z ≤ 1+h*X z + h^2/(1-h) := by
      intro z
      simp only [F,Nat.cast_one,one_mul]
      apply small_step hh'
      rw [abs_mul,abs_of_nonneg hh]
      have hx : |X z| ≤ 1 := abs_le.mpr ⟨ha.trans (bounds z).1,by linarith [(bounds z).2]⟩
      exact (mul_le_mul_of_nonneg_left hx hh).trans (mul_one _).le
    have hu := integral_mono (iF 1) (ib.add bc) point
    rw [integral_add' ib bc,integral_add' (integrable_const _) (ix.const_mul h),
        integral_const_mul,center] at hu
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_zero,add_zero] at hu
    apply hu.trans
    exact le_trans (by apply le_of_eq; have hd := sub_pos.mpr hh'; field_simp; ring) (add_one_le_exp (4*(h^2/(4*(1-h)))))
  have step (i : ℕ) : M (i+2) * M i ≤ exp (h^2/(4*(1-h))) * (M (i+1))^2 := by
    let A := exp (h*a)
    let B := A * exp h
    apply ratio hh hh' (exp_pos (h*a)) (show B = A * exp h from rfl) (pos i).le
    have point (z : Ω) : F (i+2) z + A*B*F i z ≤ (A+B)*F (i+1) z := by
      have lo : A ≤ exp (h*X z) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bounds z).1 hh)
      have hi : exp (h*X z) ≤ B := by
        unfold B A
        rw [← exp_add, exp_le_exp]
        nlinarith [(bounds z).2]
      have recF (j : ℕ) : F (j+1) z = exp (h*X z)*F j z := by
        unfold F; rw [← exp_add]; congr 1; push_cast; ring
      rw [recF (i+1),recF i]
      have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
        (show 0 ≤ F i z from (exp_pos _).le)
      nlinarith only [hprod]
    have hu := integral_mono ((iF (i+2)).add ((iF i).const_mul (A*B)))
      ((iF (i+1)).const_mul (A+B)) point
    rw [integral_add' (iF _) ((iF i).const_mul _), integral_const_mul,integral_const_mul] at hu
    exact hu
  have hnM : M n = ∫ z, exp (s*X z) ∂μ := by
    simp only [M,F,h,mul_div_cancel₀ s hn'.ne']
  rw [← hnM]
  exact iteration pos base start step n


/-- Iterated exponential moments imply the same tail bound for either
an indicator or an acceptance gate supported on the exceptional event.
The step assumption is the tower application of hoeffding_unit at each
history, in the chosen order of revelation. -/
theorem tail_of_steps {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (Y : ℕ → Ω → ℝ) (gate : Ω → ℝ)
    {u : ℝ} (hu : 0 ≤ u)
    (start : ∀ z, Y 0 z = 0)
    (ex : Integrable (fun z => exp (4*u*Y n z)) μ)
    (ig : Integrable gate μ)
    (step : ∀ i < n, (∫ z, exp (4*u*Y (i+1) z) ∂μ) ≤
      exp ((4*u)^2/8) * (∫ z, exp (4*u*Y i z) ∂μ))
    (bound : ∀ z, gate z ≤ 1)
    (mark : ∀ z, 0 < gate z → u*n ≤ Y n z) :
    (∫ z, gate z ∂μ) ≤ exp (-(2*u^2)*n) := by
  have h : ∀ i ≤ n, (∫ z, exp (4*u*Y i z) ∂μ) ≤ exp (2*u^2*i) := by
    intro i
    induction i with
    | zero => intro _; simp [start]
    | succ i ih =>
      intro hi
      refine (step i hi).trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans ?_)
      rw [← exp_add]
      apply le_of_eq; congr 1; push_cast; ring
  have point (z : Ω) : gate z * exp (4*u^2*n) ≤ exp (4*u*Y n z) := by
    by_cases hg : 0 < gate z
    · apply (mul_le_mul_of_nonneg_right (bound z) (exp_pos _).le).trans
      rw [one_mul,exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left (mark z hg) hu]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hg) (exp_pos _).le).trans (exp_pos _).le
  have cmp := integral_mono (ig.mul_const (exp (4*u^2*n))) ex point
  rw [integral_mul_const] at cmp
  exact tail_of_mgf (cmp.trans (h n le_rfl))

end Werner.Swap
