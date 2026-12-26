module

public import Merge.RayAverage

@[expose] public section
/-! Dual, finite-dimensional reduction of the critical comparison. The
only geometric input is contraction toward one rank-one projector under
Haar measure. It contains no questions, outcomes or measurement operators. -/
noncomputable section
open Finset QIT Filter
open scoped Topology Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Alignment

theorem shift_limit {d : ℕ} (hd : 0 < d) (C : ℝ) (g : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ g t)
    (step : ∀ t h : ℝ, 0 < h → h < 1 →
      (1-h)^(d-1) * ((1-h) * g ((t+h)/(1-h)) + h*C) ≤ g t) :
    C ≤ (d:ℝ) * g 0 := by
  let m := sInf (Set.range g)
  have lb : BddBelow (Set.range g) := ⟨0,by rintro _ ⟨t,rfl⟩; exact hn t⟩
  have hm : 0 ≤ m := le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨t,rfl⟩; exact hn t)
  have ml (t) : m ≤ g t := csInf_le lb (Set.mem_range_self t)
  have aux (h : ℝ) (hp : 0 < h) (hu : h < 1) : (1-h)^(d-1)*C ≤ (d:ℝ)*m := by
    have p : 0 < 1-h := by linarith
    have t : (1-h)^(d-1) * ((1-h)*m + h*C) ≤ m := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨x,rfl⟩
      apply le_trans _ (step x h hp hu)
      gcongr
      exact ml _
    have bern : 1-(d:ℝ)*h ≤ (1-h)^(d-1)*(1-h) := by
      rw [← pow_succ,Nat.sub_add_cancel hd]
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -h by linarith) d
    apply le_of_mul_le_mul_left _ hp
    linarith only [t,mul_le_mul_of_nonneg_right bern hm]
  have tend : Tendsto (fun h : ℝ => (1-h)^(d-1)*C) (𝓝[>] 0) (𝓝 C) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hh).pow (d-1)).mul_const C
  refine (le_of_tendsto tend ?_).trans (mul_le_mul_of_nonneg_left (ml 0) (by positivity))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hp hu
  exact aux h hp hu

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I] [Nonempty I]

def push (P : CMatrix ι) (h : ℝ) (f : C(CMatrix ι,ℝ)) : C(CMatrix ι,ℝ) :=
  ⟨fun R => f ((1-h) • R + h • P),by fun_prop⟩

/-- A one-direction inequality for positive convex integrands. The power
is the complex codimension of the direction. -/
def ShiftLaw (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 → ∀ f : C(CMatrix ι,ℝ), (∀ R, 0 ≤ f R) →
    ConvexOn ℝ Set.univ f → ∀ h : ℝ, 0 < h → h < 1 →
    (1-h)^(Fintype.card ι-1) * rayAvg ι (push (ray v) h f) ≤ rayAvg ι f

abbrev TestOp (ι : Type) := CMatrix ι →ₗ[ℝ] ℝ
variable (L : I → TestOp ι)

def envelope : C(CMatrix ι,ℝ) := univ.sup' univ_nonempty (fun i => linearFn (L i))

omit [Nonempty ι] [DecidableEq ι] in
theorem attained (T : CMatrix ι) : ∃ i, envelope L T = L i T := by
  rw [envelope,ContinuousMap.sup'_apply]
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup' (univ_nonempty (α:=I)) (fun i => linearFn (L i) T)
  exact ⟨i,e⟩

omit [Nonempty ι] [DecidableEq ι] in
theorem le_envelope (T : CMatrix ι) (j : I) : L j T ≤ envelope L T :=
  ContinuousMap.le_def.mp (Finset.le_sup' (fun i => linearFn (L i)) (mem_univ j)) T

def loss (i : I) (t : ℝ) : C(CMatrix ι,ℝ) :=
  ⟨fun R => envelope L (R + t • uniform ι) - L i (R + t • uniform ι),by
    exact ((envelope L).continuous.comp (continuous_id.add continuous_const)).sub
      ((L i).continuous_of_finiteDimensional.comp (continuous_id.add continuous_const))⟩

omit [Nonempty ι] in
theorem loss_nonneg (i : I) (t : ℝ) (R : CMatrix ι) : 0 ≤ loss L i t R :=
  sub_nonneg.mpr (le_envelope _ _ _)

omit [Nonempty ι] in
theorem loss_spec (i : I) (t : ℝ) (R : CMatrix ι) :
    loss L i t R = envelope L (R + t • uniform ι) - L i (R + t • uniform ι) := rfl

omit [Nonempty ι] in
theorem loss_convex (i : I) (t : ℝ) : ConvexOn ℝ Set.univ (loss L i t) := by
  refine ⟨convex_univ,?_⟩
  intro R _ T _ a b ha hb e
  rw [loss_spec,loss_spec,loss_spec,smul_eq_mul,smul_eq_mul]
  have eq : a • R + b • T + t • uniform ι =
      a • (R + t • uniform ι) + b • (T + t • uniform ι) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,e,one_smul]
  rw [eq]
  obtain ⟨j,hj⟩ := attained L (a • (R + t • uniform ι) + b • (T + t • uniform ι))
  rw [hj,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (le_envelope L (R+t • uniform ι) j) ha,
    mul_le_mul_of_nonneg_left (le_envelope L (T+t • uniform ι) j) hb]

variable (w : I → ℝ) (v : I → ι → ℂ)

omit [Nonempty ι] in
/-- Moving toward different projectors keeps the same maximizing question.
Their weighted displacement is zero, so its linear payoff cancels. -/
theorem pooled_loss (hw : ∀ i, 0 ≤ w i)
    (balance : ∑ i, w i • ray (v i) = ∑ i, w i • uniform ι)
    (t h : ℝ) (hu : h < 1) (R : CMatrix ι) :
    (1-h)*(∑ i, w i * loss L i ((t+h)/(1-h)) R) +
      h*(∑ i, w i * (L i (uniform ι) - L i (ray (v i)))) ≤
    ∑ i, w i * push (ray (v i)) h (loss L i t) R := by
  let s := (t+h)/(1-h)
  obtain ⟨j,hj⟩ := attained L (R + s • uniform ι)
  have cancel : ∑ i, w i * (L j (ray (v i)) - L j (uniform ι)) = 0 := by
    simpa only [mul_sub,sum_sub_distrib,sub_eq_zero,map_sum,map_smul,smul_eq_mul] using
      congrArg (L j) balance
  rw [← add_zero ((1-h)*_+_),← mul_zero h,← cancel,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change (1-h)*(w i * loss L i s R) + _ + _ ≤
    w i * loss L i t ((1-h) • R + h • ray (v i))
  rw [loss_spec,loss_spec,hj]
  have hh : (1-h)*s = t+h := mul_div_cancel₀ _ (by linarith : 1-h ≠ 0)
  have hl := mul_le_mul_of_nonneg_left
    (le_envelope L ((1-h) • R + h • ray (v i) + t • uniform ι) j) (hw i)
  simp only [map_add,map_smul,smul_eq_mul] at hl ⊢
  linear_combination hl + (w i*(L j (uniform ι)-L i (uniform ι)))*hh

/-- Only a one-direction estimate for nonnegative convex functions is used.
The choice of a maximizing response can depend on the full input. -/
theorem dual_estimate (geom : ShiftLaw ι) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (balance : ∑ i, w i • ray (v i) = ∑ i, w i • uniform ι) :
    (∑ i, w i * (L i (uniform ι) - L i (ray (v i)))) ≤
      (Fintype.card ι : ℝ) * ∑ i, w i * (rayAvg ι (envelope L) - L i (uniform ι)) := by
  let g := fun t => ∑ i, w i * rayAvg ι (loss L i t)
  have e (i) : rayAvg ι (loss L i 0) = rayAvg ι (envelope L) - L i (uniform ι) := by
    have eq : loss L i 0 = envelope L - linearFn (L i) := by
      ext R
      simp [loss_spec,linearFn]
    rw [eq,map_sub,first_moment]
  simp_rw [← e]
  apply shift_limit Fintype.card_pos _ g
  · intro t
    exact sum_nonneg fun i _ => mul_nonneg (hw i)
      (avg_lower _ 0 (fun x _ => loss_nonneg L i t (ray x)))
  intro t h hp hu
  let s := (t+h)/(1-h)
  let F := (∑ i, w i • push (ray (v i)) h (loss L i t)) -
    (1-h) • (∑ i, w i • loss L i s)
  have p := avg_lower F (h * ∑ i, w i * (L i (uniform ι) - L i (ray (v i)))) (by
    intro x _
    simp only [F,ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul]
    exact le_sub_iff_add_le'.mpr (pooled_loss L w v hw balance t h hu (ray x)))
  simp only [F,map_sub,map_sum,map_smul,smul_eq_mul] at p
  have pp : 0 ≤ (1-h)^(Fintype.card ι-1) := pow_nonneg (by linarith) _
  refine (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mp p) pp).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (geom _ (hv i) _ (loss_nonneg L i t)
    (loss_convex L i t) h hp hu) (hw i)

end Werner.Alignment
