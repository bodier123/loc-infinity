module

public import Merge.Binary
public import Werner.SwapBounds

@[expose] public section
/-! A weighted version of the page 22 signed-row argument. The r's can
depend on the test and need not be positive. The ambient probability
space may include auxiliary randomness. -/
noncomputable section
open Finset MeasureTheory
namespace Werner.Merge
open Binary

variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]
variable {μ : Mean Ω} {n : ℕ} {p : ℝ} {h : ListFn Ω A}

/-- A product moment dictionary. In fact only the upper function of the
selected test will be used. The z coordinates are the hidden words. -/
structure Sample (μ : Mean Ω) (n : ℕ) where
  Z : Type
  /-- Measurable sets of the sampling space. -/
  [meas : MeasurableSpace Z]
  ν : Measure Z
  /-- The joint draw has mass one. -/
  [prob : IsProbabilityMeasure ν]
  word : Z → Fin n → Ω
  integrable : ∀ f : C(Ω,ℝ), Integrable (fun z => ∏ i, f (word z i)) ν
  iid : ∀ f : C(Ω,ℝ), (∫ z, ∏ i, f (word z i) ∂ν) = (μ.E f)^n

attribute [instance] Sample.meas Sample.prob

def success (s : Sample μ n) (h : ListFn Ω A) (a b : ℝ)
    (r : (Fin n → A) → s.Z → ℝ) (z : s.Z) :=
  ∑ v, r v z * responseN h a b v (s.word z)

def peak (h : ListFn Ω A) (a b : ℝ) (z : Fin n → Ω) :=
  univ.sup' univ_nonempty (fun v => responseN h a b v z)

theorem Sample.peak_le (s : Sample μ n) (o : Odds p (ceiling μ h))
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1) (hq : ceiling μ h ∈ Set.Icc (0:ℝ) 1)
    (hi : Integrable (fun z => peak h o.a o.b (s.word z)) s.ν) :
    (∫ z, peak h o.a o.b (s.word z) ∂s.ν) ≤ affinity p (ceiling μ h) ^ n := by
  apply le_trans _ (upper_mean μ h o hq n)
  rw [← s.iid]
  apply integral_mono hi (s.integrable _)
  intro z
  exact sup'_le _ _ fun v _ => (word_bounds o h he v (s.word z)).2

/-- w is arbitrary. A hard good set divided by a mass cap is one choice.
Reciprocal absolute mass, varying with the hidden input, is another. -/
theorem weight_point (s : Sample μ n) (o : Odds p (ceiling μ h))
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (r : (Fin n → A) → s.Z → ℝ) (z : s.Z) (w : ℝ)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (cap : w * ∑ v, |r v z| ≤ 1) :
    w ≤ (1 - success s h o.a o.b r z)^2 + 2 * majorant h o.a o.b (s.word z) := by
  let m := majorant h o.a o.b (s.word z)
  have b (v : Fin n → A) := word_bounds o h he v (s.word z)
  have m0 : 0 ≤ m := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (Fin n → A))
    exact (b v).1.trans (b v).2
  have rle : success s h o.a o.b r z ≤ (∑ v, |r v z|)*m := by
    rw [sum_mul]
    exact sum_le_sum fun v _ =>
      mul_le_mul (le_abs_self _) (b v).2 (b v).1 (abs_nonneg _)
  have k : w*success s h o.a o.b r z ≤ m := by
    apply (mul_le_mul_of_nonneg_left rle hw.1).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left m0 cap
  let t := success s h o.a o.b r z
  change w ≤ (1-t)^2 + 2*m
  change w*t ≤ m at k
  linarith only [k, mul_nonneg hw.1 (sq_nonneg t),
    mul_nonneg (sub_nonneg.mpr hw.2) (sq_nonneg (1-t))]

/-- The only squared test needed here is the failure of the particular
binary verifier. Row normalization makes it the complement of success. -/
structure Survival (μ : Mean Ω) (p : ℝ) (h : ListFn Ω A)
    (a b : ℝ) (n : ℕ) (credit : ℝ) where
  s : Sample μ n
  r : (Fin n → A) → s.Z → ℝ
  w : s.Z → ℝ
  normalized : ∀ᵐ z ∂s.ν, ∑ v, r v z = 1
  range : ∀ᵐ z ∂s.ν, w z ∈ Set.Icc (0:ℝ) 1
  cap : ∀ᵐ z ∂s.ν, w z * ∑ v, |r v z| ≤ 1
  int_w : Integrable w s.ν
  int_failure : Integrable (fun z => (1 - success s h a b r z)^2) s.ν
  quadratic : (∫ z, (1 - success s h a b r z)^2 ∂s.ν) ≤ 1 - target p a b n
  lower : credit ≤ ∫ z, w z ∂s.ν

theorem Survival.bound {o : Odds p (ceiling μ h)} {credit : ℝ}
    (data : Survival μ p h o.a o.b n credit)
    (he : ∀ i z, h i z ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : ceiling μ h ∈ Set.Icc (0:ℝ) 1) :
    credit ≤ 3 * affinity p (ceiling μ h)^n := by
  have hm : Integrable (fun z => majorant h o.a o.b (data.s.word z)) data.s.ν :=
    data.s.integrable _
  have e := integral_mono_ae data.int_w (data.int_failure.add (hm.const_mul 2)) (by
    filter_upwards [data.range,data.cap] with z hw hc
    exact weight_point data.s o he data.r z _ hw hc)
  rw [integral_add' data.int_failure (hm.const_mul 2),integral_const_mul] at e
  have i : (∫ z, majorant h o.a o.b (data.s.word z) ∂data.s.ν) ≤
      affinity p (ceiling μ h) ^ n :=
    (data.s.iid _).le.trans (upper_mean μ h o hq n)
  linarith only [data.lower,e,i,data.quadratic,fail_le o hp n]

/-- A pointwise version of the cap in (26). Integrating this choice gives
mass(good)/K credit, with K=exp(t). -/
theorem hard_gate {K m : ℝ} (hk : 1 ≤ K) :
    let w := if m ≤ K then 1/K else 0
    w ∈ Set.Icc (0:ℝ) 1 ∧ w*m ≤ 1 := by
  have k : 0 < K := by linarith
  dsimp
  split
  next h =>
    refine ⟨⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk |>.trans (by norm_num)⟩,?_⟩
    rw [one_div,inv_mul_le_iff₀ k, mul_one]
    exact h
  next => exact ⟨⟨le_rfl,zero_le_one⟩, by simp⟩

end Werner.Merge
