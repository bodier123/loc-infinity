module

public import Merge.Critical
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
/-! Split off one complex line in Euclidean space. The product coordinates
preserve ordinary Lebesgue volume, including the dimension-one case. -/
noncomputable section
open MeasureTheory Set Metric Module
open scoped InnerProductSpace ComplexConjugate
namespace Werner.Alignment.Area
abbrev Space (ι : Type) := EuclideanSpace ℂ ι
variable {ι : Type} [Fintype ι]
abbrev Tail (x : Space ι) := (ℂ ∙ x)ᗮ

scoped instance tailReal (x : Space ι) : InnerProductSpace ℝ (Tail x) :=
  InnerProductSpace.complexToReal

theorem tail_dim {x : Space ι} (hx : ‖x‖ = 1) :
    finrank ℝ (Tail x) = 2*(Fintype.card ι - 1) := by
  have ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have h := (ℂ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton ne,finrank_euclideanSpace] at h
  rw [← finrank_mul_finrank ℝ ℂ (Tail x),Complex.finrank_real_complex]
  unfold Tail
  omega

theorem split_norm {x : Space ι} (hx : ‖x‖ = 1) (z : ℂ) (y : Tail x) :
    ‖z • x + (y : Space ι)‖^2 = ‖z‖^2 + ‖y‖^2 := by
  have ho : ⟪z • x,(y : Space ι)⟫_ℂ = 0 := by
    rw [inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,mul_zero]
  simpa [sq,norm_smul,hx] using! norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho

def join {x : Space ι} (hx : ‖x‖ = 1) : WithLp 2 (ℂ × Tail x) →ₗᵢ[ℂ] Space ι where
  toFun z := z.fst • x + (z.snd : Space ι)
  map_add' a b := by
    change (a.fst + b.fst) • x + ((a.snd : Space ι) + (b.snd : Space ι)) = _
    rw [add_smul,add_add_add_comm]
  map_smul' c a := by
    change (c * a.fst) • x + c • (a.snd : Space ι) = c • _
    rw [mul_smul,smul_add]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (split_norm hx z.fst z.snd).trans (WithLp.prod_norm_sq_eq_of_L2 z).symm

theorem join_surj {x : Space ι} (hx : ‖x‖ = 1) : Function.Surjective (join hx) := by
  intro v
  let z := ⟪x,v⟫_ℂ
  have e : v - z • x ∈ Tail x := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,hx]
    simp [z]
  refine ⟨WithLp.toLp 2 (z,⟨_,e⟩),?_⟩
  change z • x + (v - z • x) = v
  abel

def axes {x : Space ι} (hx : ‖x‖ = 1) : WithLp 2 (ℂ × Tail x) ≃ₗᵢ[ℝ] Space ι :=
  let E := LinearIsometryEquiv.ofSurjective (join hx) (join_surj hx)
  { E.toLinearEquiv.restrictScalars ℝ with norm_map' := E.norm_map }

def coords (x : Space ι) (w : ℂ × Tail x) := w.1 • x + (w.2 : Space ι)

theorem preserve {x : Space ι} (hx : ‖x‖ = 1) :
    MeasurePreserving (coords x) (volume.prod volume) volume :=
  (axes hx).measurePreserving.comp (WithLp.volume_preserving_toLp ℂ (Tail x))

theorem embed {x : Space ι} (hx : ‖x‖ = 1) : MeasurableEmbedding (coords x) :=
  (axes hx).toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ℂ × Tail x)).measurableEmbedding

def slice (g : Space ι → ℝ) {x : Space ι} (y : Tail x) (z : ℂ) :=
  g (z • x + (y : Space ι))

theorem slice_integral {x : Space ι} (hx : ‖x‖ = 1)
    {g : Space ι → ℝ} (hg : Integrable g) :
    Integrable (fun y : Tail x => ∫ z, slice g y z) ∧
    (∫ y : Tail x, ∫ z, slice g y z) = ∫ z, g z := by
  have hi := ((preserve hx).integrable_comp_emb (embed hx)).mpr hg
  exact ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans
    ((preserve hx).integral_comp (embed hx) g)⟩

end Werner.Alignment.Area
