module

public import Merge.Shift

@[expose] public section
/-! The quantum part of the block comparison. All Alice settings use
the same average, and Bob is measured on the same random ray. -/
noncomputable section
open QIT Finset
open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Alignment
open Werner.Merge
variable {ι X Y A B : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype X] [Fintype Y]

theorem bound_meas (geom : ShiftLaw ι) (M : POVM A ι) (L : A → TestOp ι)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ∑ a, (((Fintype.card ι:ℝ)+c) * (M.effects a).trace.re * L a (uniform ι) -
      c * L a (M.effects a)) ≤ (Fintype.card ι:ℝ)^2 * rayAvg ι (envelope L) := by
  let d := (Fintype.card ι:ℝ)
  have dp : 0 < d := by unfold d; positivity
  choose w v hw hv he using fun a => ray_split _ (M.pos a)
  have wt (a) : ∑ j, w a j = (M.effects a).trace.re := by
    rw [he, Matrix.trace_sum]
    simp only [Matrix.trace_smul,ray_trace (hv _ _),Complex.real_smul,mul_one,
      Complex.re_sum,Complex.ofReal_re]
  have mass : ∑ i : A × ι, w i.1 i.2 = d := by
    rw [Fintype.sum_prod_type]
    simp only [wt,← Complex.re_sum,← Matrix.trace_sum,M.sum_eq_one,Matrix.trace_one,
      Complex.natCast_re,d]
  have bal : ∑ i : A × ι, w i.1 i.2 • ray (v i.1 i.2) =
      ∑ i : A × ι, w i.1 i.2 • uniform ι := by
    rw [← Finset.sum_smul,mass,uniform,smul_smul,mul_inv_cancel₀ dp.ne',one_smul]
    rw [Fintype.sum_prod_type]
    simp only [← he,M.sum_eq_one]
  let J := fun i : A × ι => L i.1
  have env : envelope J = envelope L := by
    ext R
    apply le_antisymm
    · obtain ⟨j,hj⟩ := attained J R
      rw [hj]
      exact le_envelope L R j.1
    · obtain ⟨j,hj⟩ := attained L R
      rw [hj]
      exact le_envelope J R (j,Classical.arbitrary ι)
  let U := rayAvg ι (envelope L)
  have dual := dual_estimate J (fun i => w i.1 i.2) (fun i => v i.1 i.2)
    geom (fun _ => hw _ _) (fun _ => hv _ _) bal
  rw [env] at dual
  have hn : 0 ≤ ∑ i : A × ι, w i.1 i.2 * (U - J i (uniform ι)) := by
    refine sum_nonneg fun i _ => mul_nonneg (hw _ _) (sub_nonneg.mpr ?_)
    rw [← first_moment,← sub_nonneg,← map_sub]
    apply avg_lower
    intro x _
    exact sub_nonneg.mpr (le_envelope L _ i.1)
  have h := (mul_le_mul_of_nonneg_left dual hc).trans
    (mul_le_of_le_one_left (mul_nonneg dp.le hn) hc1)
  change c * (∑ i : A × ι, w i.1 i.2 * (J i (uniform ι) - J i (ray (v i.1 i.2)))) ≤
    d * (∑ i : A × ι, w i.1 i.2 * (U - J i (uniform ι))) at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass] at h
  have lin : ∑ i : A × ι, w i.1 i.2 * J i (ray (v i.1 i.2)) = ∑ a, L a (M.effects a) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => by rw [he a]; simp only [map_sum,map_smul,smul_eq_mul,J]
  have con : ∑ i : A × ι, w i.1 i.2 * J i (uniform ι) =
      ∑ a, (M.effects a).trace.re * L a (uniform ι) := by
    rw [Fintype.sum_prod_type]
    simp only [J,← sum_mul,wt]
  rw [lin,con] at h
  simp only [sum_sub_distrib,mul_assoc,← mul_sum]
  change (d+c)*_ - c*_ ≤ d^2 * U
  linarith only [h]

omit [Nonempty ι] in
theorem swap_pair (M D : CMatrix ι) : ((M ⊗ₖ D) * exchange ι).trace = (M*D).trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,Matrix.mul_apply,exchange,mul_ite]

theorem critical_trace (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : ℝ) :
    (critical ι c).trace.re = (Fintype.card ι:ℝ)^2 := by
  have ht : (exchange ι).trace = (Fintype.card ι:ℂ) := by
    simpa [Matrix.trace_one] using swap_pair (1 : CMatrix ι) 1
  have h : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  rw [critical,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,ht,Matrix.trace_one]
  simp [Complex.real_smul]
  field_simp
  ring

def answerOp (D : Y → POVM B ι) (f : Behavior X Y A B) (x : X) (a : A) : TestOp ι where
  toFun R := ∑ y, ∑ b, (R * (D y).effects b).trace.re * f (a,b,x,y)
  map_add' T U := by simp [add_mul,sum_add_distrib]
  map_smul' c T := by simp [Complex.real_smul,mul_assoc,mul_sum]

omit [Fintype X] [Nonempty A] [Nonempty B] in
theorem row_critical (M : X → POVM A ι) (D : Y → POVM B ι)
    (f : Behavior X Y A B) (x : X) (c : ℝ) :
    rowScore (readout M D (critical ι c)) f x =
      ∑ a, (((Fintype.card ι:ℝ)+c) * ((M x).effects a).trace.re *
        answerOp D f x a (uniform ι) - c * answerOp D f x a ((M x).effects a)) := by
  have hp : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  apply sum_congr rfl
  intro a _
  have him : ((M x).effects a).trace.im = 0 := ((M x).pos a).trace_nonneg.2.symm
  change (∑ y, ∑ b, _ * f (a,b,x,y)) =
    _ * (∑ y, ∑ b, (uniform ι * (D y).effects b).trace.re * f (a,b,x,y)) -
    c * (∑ y, ∑ b, ((M x).effects a * (D y).effects b).trace.re * f (a,b,x,y))
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  change (((M x).effects a ⊗ₖ (D y).effects b) * critical ι c).trace.re * f (a,b,x,y) = _
  rw [critical,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,swap_pair,Matrix.trace_kronecker,
    uniform,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul]
  simp [Complex.real_smul,him]
  field_simp

/-- The maximizing answer at each Alice setting faces one common Bob state. -/
theorem menu_bound (D : Y → POVM B ι) (f : Behavior X Y A B) (u : ℝ)
    (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u) :
    ∑ x, rayAvg ι (envelope (answerOp D f x)) ≤ u := by
  rw [← map_sum]
  apply avg_bound
  intro v hv
  classical
  let ρ := MState.ofMatrix (ray v) (Matrix.posSemidef_vecMulVec_self_star v) (ray_trace hv)
  let R : Bob Unit Y B :=
    { p := fun y b => ContinuousMap.const _ ((D y).measure ρ b : ℝ)
      nonneg := fun y b _ => NNReal.coe_nonneg ((D y).measure ρ b)
      norm := fun y _ => ((D y).measure ρ).normalized }
  apply le_trans _ (best_le R f u hu ())
  rw [ContinuousMap.sum_apply]
  apply sum_le_sum
  intro x _
  obtain ⟨a,ha⟩ := attained (answerOp D f x) (ray v)
  rw [ha]
  apply le_trans _ (answer_le_best R f x a ())
  simp only [answerScore,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine sum_le_sum fun y _ => sum_le_sum fun b _ => ?_
  rw [mul_comm]
  have h := congrArg Complex.re ((D y).coe_measure ρ b)
  simp only [ρ,MState.matrix_ofMatrix,Complex.ofReal_re] at h
  exact le_of_eq (congrArg (fun z : ℝ => f (a,b,x,y) * z) h.symm)

theorem critical_slack (geom : ShiftLaw ι) (M : X → POVM A ι) (D : Y → POVM B ι)
    (f : Behavior X Y A B) (u : ℝ) (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ slack M D f u (critical ι c) := by
  change 0 ≤ u * (critical ι c).trace.re - ∑ x, rowScore (readout M D (critical ι c)) f x
  rw [critical_trace,sub_nonneg,mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (menu_bound D f u hu) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [row_critical]
  exact bound_meas geom (M x) (answerOp D f x) hc hc1

/-- The simultaneous conclusion, for arbitrary joint measurements.
The remaining input only concerns Haar integration on a single sphere. -/
theorem masked_from_shift {n : ℕ} (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (geom : ∀ S : Finset (Fin n), S.Nonempty → ShiftLaw (S → Letter))
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (readout M D (patch ∅ scaledFlip (family 0)) +
      ∑ S ∈ univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) := by
  apply masked_of_slacks M D
    (fun _ _ hu => symBlock_nonneg _ (slack_ray M D hu)) _ m hm hn ξ hξ
  intro f u hu S hs h hp h1
  obtain ⟨lo,hi⟩ := bracketZC hp h1
  exact step_slack M D f u S h fun M' D' =>
    critical_slack (geom S hs) M' D' f u hu ((sub_nonneg.mpr h1.le).trans lo) hi

end Werner.Alignment
