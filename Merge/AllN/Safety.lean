module

public import Merge.AllN.Dilution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
/-! The closed set of attainable angular strengths at each length. -/
noncomputable section
open Finset Filter
namespace Werner.AllN
open Werner.Merge Werner.Alignment

def angle (t : ℝ) := Real.arctan (Real.sqrt 63 * t / (8+t))
def strength (t : ℝ) := angle t / angle (1/181)

theorem unit_pos : 0 < angle (1/181) := Real.arctan_pos.mpr (by positivity)

@[simp] theorem strength_one : strength (1/181) = 1 := div_self unit_pos.ne'
@[simp] theorem strength_zero : strength 0 = 0 := by simp [strength,angle]

theorem strength_strict : StrictMonoOn strength (Set.Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply div_lt_div_of_pos_right _ unit_pos
  apply Real.arctan_lt_arctan_iff.mpr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos (show (0:ℝ) < Real.sqrt 63 by positivity) (sub_pos.mpr h)]

theorem strength_cont : ContinuousOn strength (Set.Ici 0) := by
  apply ContinuousOn.div_const
  apply Real.continuous_arctan.comp_continuousOn
  exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
    (fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) hx))

/-- The two coordinates are uniformly comparable on physical parameters. -/
theorem angle_bounds {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t/4 ≤ angle t ∧ angle t ≤ t := by
  let x := Real.sqrt 63 * t / (8+t)
  have pos := ht.1
  have hx : 0 ≤ x := by unfold x; positivity
  have lo : t/2 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    nlinarith [ht.2, mul_le_mul_of_nonneg_right (show 7 ≤ Real.sqrt 63 by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) pos]
  have hi : x ≤ t := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show Real.sqrt 63 ≤ 8 by
      rw [Real.sqrt_le_iff]; norm_num) pos]
  have ha := Real.arctan_nonneg.mpr hx
  constructor
  · apply le_trans _ (Real.sin_le ha)
    rw [Real.sin_arctan,le_div_iff₀ (by positivity)]
    have b : Real.sqrt (1+x^2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · nlinarith [hi.trans ht.2]
    nlinarith
  · have h := Real.le_tan ha (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan] at h
    exact h.trans hi

/-- A physical parameter of exactly this strength works for every finite
menu of joint measurements at n. We take no supremum in this definition. -/
def Safe (n : ℕ) (z : ℝ) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, strength t = z ∧ LocalAt n t

variable {s : ℕ → ℝ} {n : ℕ} {z t : ℝ}

theorem safe_iff (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Safe n (strength t) ↔ LocalAt n t := by
  constructor
  · rintro ⟨r, hr, eq, loc⟩
    rwa [← strength_strict.injOn hr.1 ht.1 eq]
  · exact fun loc => ⟨t, ht, rfl, loc⟩

theorem Safe.bounds (h : Safe n z) : 0 ≤ z ∧ z ≤ strength 1 := by
  obtain ⟨r, hr, rfl, _⟩ := h
  have mono := strength_strict.monotoneOn
  exact ⟨strength_zero.symm.trans_le (mono (show (0:ℝ) ≤ 0 from le_rfl) hr.1 hr.1),mono hr.1 (show (0:ℝ) ≤ 1 by norm_num) hr.2⟩

theorem Safe.weaken {w : ℝ} (h : Safe n z) (hw : 0 ≤ w) (le : w ≤ z) : Safe n w := by
  obtain ⟨r, hr, rfl, h⟩ := h
  have cont : ContinuousOn strength (Set.Icc 0 r) := strength_cont.mono (fun _ h => h.1)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hr.1 cont
    (show w ∈ Set.Icc (strength 0) (strength r) from ⟨strength_zero.trans_le hw,le⟩)
  exact ⟨t,⟨ht.1,ht.2.trans hr.2⟩,e,h.weaken ht.1 ht.2⟩

theorem Safe.down {m : ℕ} (h : Safe n z) (le : m ≤ n) : Safe m z := by
  obtain ⟨t,ht,rfl,h⟩ := h
  exact ⟨t,ht,rfl,h.down le⟩

theorem safe_one : Safe n 1 ↔ AllMeasurementsLocal n := by
  have e : wernerState.m = family (1/181) := wernerState_matrix.trans candidate_eq
  rw [← strength_one, safe_iff (by constructor <;> norm_num), at_iff e]
  constructor
  · intro h X Y A B _ _ _ _ _ _ M D
    classical
    rw [experiment_eq,local_iff]
    exact h M D
  · intro h X Y A B _ _ _ _ _ _ _ _ M D
    rw [← local_iff,← experiment_eq]
    exact h M D

/-- Fix the menus before taking the limit. A different distribution may
witness locality for each menu. No convergence of hidden models is assumed. -/
theorem localAt_closed (n : ℕ) : IsClosed {t | LocalAt n t} := by
  classical
  apply isClosed_of_closure_subset
  intro t ht X Y A B _ _ _ _ _ _ M D
  let P (r : ℝ) := readout M D (patch univ (family r) (family 0))
  have cont : Continuous P := by
    apply (readout M D).continuous_of_finiteDimensional.comp
    refine continuous_matrix fun i j => ?_
    simp only [patch,mem_univ,if_true,family,Matrix.sub_apply,Matrix.smul_apply]
    fun_prop
  have closed : IsClosed {q : Behavior X Y A B | InLocalHull q} :=
    ((Set.finite_range (deterministic (X:=X) (Y:=Y) (A:=A) (B:=B))).isCompact_convexHull ℝ).isClosed
  exact closure_minimal (s:={r | LocalAt n r}) (t:={r | InLocalHull (P r)}) (fun _ h => h M D)
    (closed.preimage cont) ht

theorem safe_closed (n : ℕ) : IsClosed {z | Safe n z} := by
  have c : IsCompact (Set.Icc (0:ℝ) 1 ∩ {t | LocalAt n t}) :=
    isCompact_Icc.inter_right (localAt_closed n)
  have e : {z | Safe n z} = strength '' (Set.Icc (0:ℝ) 1 ∩ {t | LocalAt n t}) := by
    ext z
    simp [Safe,and_assoc,and_comm]
  rw [e]
  exact (c.image_of_continuousOn (strength_cont.mono (fun _ h => h.1.1))).isClosed

def Certified (s : ℕ → ℝ) : Prop := ∀ n, 0 < n → Safe n (s n)

theorem Certified.subseq (h : Certified s) :
    ∃ x : ℕ → ℕ, Tendsto (s ∘ x) atTop (nhds (limsup s atTop)) ∧ Tendsto x atTop atTop := by
  have lo : ∀ᶠ n in atTop, 0 ≤ s n :=
    (eventually_gt_atTop 0).mono fun n hn => (h n hn).bounds.1
  have hi : ∀ᶠ n in atTop, s n ≤ strength 1 :=
    (eventually_gt_atTop 0).mono fun n hn => (h n hn).bounds.2
  exact exists_seq_tendsto_limsup (isCoboundedUnder_le_of_eventually_le _ lo) ⟨_,hi⟩

/-- The limsup itself works at every fixed length, even if no term
of the sequence ever attains it. -/
theorem Certified.limit (h : Certified s) (n : ℕ) : Safe n (limsup s atTop) := by
  obtain ⟨x,hx,large⟩ := h.subseq
  apply (safe_closed n).mem_of_tendsto hx
  exact (large.eventually (eventually_gt_atTop n)).mono fun i hi =>
    (h _ (Nat.zero_le n |>.trans_lt hi)).down hi.le

end Werner.AllN
