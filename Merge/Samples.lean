module

public import Merge.Frame
public import Merge.Converse

@[expose] public section
/-! Realize product moments as probability measures. The same argument
works for every finite weighted prior, with its discrete measurable space. -/
noncomputable section
open Finset MeasureTheory
namespace Werner.Merge.Six

variable {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

def measureOf (p : Z → ℝ) : Measure Z :=
  Measure.sum fun z => ENNReal.ofReal (p z) • Measure.dirac z

theorem probability (p : Z → ℝ) (hn : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) :
    IsProbabilityMeasure (measureOf p) := by
  constructor
  simp only [measureOf,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
    Measure.dirac_apply,Set.indicator_of_mem (Set.mem_univ _),Pi.one_apply,smul_eq_mul,
    mul_one,tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun z _ => hn z),hs,
    ENNReal.ofReal_one]

theorem discrete_integral (p : Z → ℝ) (hn : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (f : Z → ℝ) :
    Integrable f (measureOf p) ∧ (∫ z, f z ∂measureOf p) = ∑ z, p z * f z := by
  letI : IsProbabilityMeasure (measureOf p) := probability p hn hs
  have hf : Integrable f (measureOf p) := integrableOn_univ.mp
    (IntegrableOn.of_finite (Set.finite_univ))
  refine ⟨hf,?_⟩
  rw [integral_fintype f hf]
  apply sum_congr rfl
  intro z _
  have e : measureOf p {z} = ENNReal.ofReal (p z) := by
    classical
    rw [measureOf,Measure.sum_apply _ (measurableSet_singleton z),tsum_fintype]
    simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,Set.mem_singleton_iff]
  rw [smul_eq_mul,measureReal_def,e,ENNReal.toReal_ofReal (hn z)]

theorem discrete_sampling [TopologicalSpace Z] (p : Z → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∑ z, p z = 1) : Sampling (discrete p hn hs) := by
  intro n
  let w := fun z : Fin n → Z => ∏ i, p (z i)
  have nw : ∀ z, 0 ≤ w z := fun _ => prod_nonneg fun _ _ => hn _
  have sw : ∑ z, w z = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (_ : Fin n) z => p z)]
    simp [hs]
  have h (f : Fin n → C(Z,ℝ)) :
      Integrable (fun z : Fin n → Z => ∏ i, f i (z i)) (measureOf w) ∧
      (∫ z : Fin n → Z, ∏ i, f i (z i) ∂measureOf w) =
        ∏ i, (discrete p hn hs).E (f i) := by
    obtain ⟨hi,he⟩ := discrete_integral w nw sw (fun z => ∏ i, f i (z i))
    refine ⟨hi,he.trans ?_⟩
    simp only [w,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i z => p z * f i z)).symm
  have iid (f : C(Z,ℝ)) : (∫ z : Fin n → Z, ∏ i, f (z i) ∂measureOf w) =
      (discrete p hn hs).E f ^ n := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using (h (fun _ => f)).2
  refine ⟨{ Z := Fin n → Z
            meas := inferInstance
            ν := measureOf w
            prob := probability w nw sw
            word := id
            integrable := fun f => (h (fun _ => f)).1
            iid := iid }, ?_⟩
  exact h

theorem frame_sampling : Sampling frame.μ :=
  discrete_sampling atom (fun z => scale_nn z.1.1) atom_sum

theorem words_sampling (n : ℕ) : Sampling (finiteFrame n).μ :=
  discrete_sampling jointWeight (fun z => prod_nonneg fun k _ => scale_nn (z k).1.1) (joint_sum n)

end Werner.Merge.Six
