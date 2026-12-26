module

public import Solution.Rays
public import Merge.Pairs.Twirl
public import Solution.Compact

/-!
# An exact finite distribution of frames

Only the fourth moments of the frame entries enter the signed matrix
identity. Extract one distribution working simultaneously for every
choice of indices from the two-copy Haar moment.
-/
@[expose] public noncomputable section
open QIT MeasureTheory Finset
open scoped Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Triad
open Werner.Merge Werner.Alignment

structure Design (J : Type) [Fintype J] where
  w : J → ℝ
  U : J → Frame
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  moment : ∑ i, w i • Pairs.integrand (U i) = Pairs.moment

theorem design : ∃ (J : Type) (_ : Fintype J), Nonempty (Design J) := by
  have hf : Continuous Pairs.integrand :=
    continuous_pi fun _ => unitaryTwirl_integrand_continuous _ _
  have hi : Integrable Pairs.integrand (unitaryHaarMeasure (a := Letter)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : Pairs.moment = ∫ U, Pairs.integrand U ∂unitaryHaarMeasure (a := Letter) := by
    funext p
    let π : Pairs.TwirlArray →L[ℝ] Pairs.Op2 := ContinuousLinearMap.proj p
    exact π.integral_comp_comm hi
  have h : Pairs.moment ∈ convexHull ℝ (Set.range Pairs.integrand) := by
    rw [e]
    exact (convex_convexHull ℝ _).integral_mem (closed_hull hf)
      (Filter.Eventually.of_forall fun U => subset_convexHull ℝ _ (Set.mem_range_self U)) hi
  obtain ⟨J,t,w,z,hw,ht,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose U hU using hz
  exact ⟨J,t,⟨⟨w,U,hw,ht,by simp_rw [hU]; exact he⟩⟩⟩

namespace Design
variable {J : Type} [Fintype J] (D : Design J)

theorem fourth (a b c d i j k l : Letter) :
    (∑ s, (D.w s : ℂ) * ((D.U s).val a i * star ((D.U s).val c k) *
      ((D.U s).val b j * star ((D.U s).val d l)))) =
      63 * family 0 (a,b) (c,d) * family 0 (i,j) (k,l) +
      81 * scaledFlip (a,b) (c,d) * scaledFlip (i,j) (k,l) := by
  rw [← Pairs.moment_entry,← D.moment]
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul, Pairs.integrand_entry]

end Design
end Werner.Triad
