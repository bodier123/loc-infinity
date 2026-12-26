module

public import Solution.Signed
public import Solution.Probes
import Mathlib.Tactic.Ring

/-!
# A test for membership in the span of allowed effects

To build a signed resolution, test the projection against an arbitrary
linear functional. A dyad on which it is nonzero suffices, provided
both vectors belong to the same allowed space. Polarization then gives
a positive generator on which the functional is nonzero.
-/
@[expose] public noncomputable section
open Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder Kronecker
namespace Werner.Exclusion

abbrev Vec (H : Type) := H → ℂ
variable {H K B : Type}

def dyad (u v : Vec H) : Mat H := vecMulVec u (star v)
abbrev ray (u : Vec H) := dyad u u

def rays (S : Set (Vec H)) (P : Mat H) : Prop :=
  ∃ u ∈ Submodule.span ℂ S, P = ray u

theorem ray_psd [Fintype H] (u : Vec H) : (ray u).PosSemidef :=
  posSemidef_vecMulVec_self_star _

def pair (u : Vec H) (v : Vec K) : Vec (H × K) :=
  fun p => u p.1 * v p.2

theorem pair_ray (u : Vec H) (v : Vec K) : ray (pair u v) = ray u ⊗ₖ ray v := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [ray,dyad,pair,vecMulVec_apply]
  ring

theorem span_ind {S : Set (Vec H)} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Vec H →ₗ[ℂ] V) (h : ∀ u ∈ S, f u = 0) {u} (hu : u ∈ Submodule.span ℂ S) :
    f u = 0 :=
  (show Submodule.span ℂ S ≤ LinearMap.ker f from
    Submodule.span_le.mpr (fun x hx => h x hx)) hu

def dyadL (v : Vec H) : Vec H →ₗ[ℂ] Mat H where
  toFun u := dyad u v
  map_add' _ _ := add_vecMulVec _ _ _
  map_smul' _ _ := smul_vecMulVec _ _ _

/-- Conjugate the result when varying the second vector. -/
def dyadR (L : Mat H →ₗ[ℂ] ℂ) (u : Vec H) : Vec H →ₗ[ℂ] ℂ where
  toFun v := star (L (dyad u v))
  map_add' _ _ := by rw [dyad,star_add,vecMulVec_add,map_add,star_add]; rfl
  map_smul' _ _ := by rw [dyad,star_smul,vecMulVec_smul,map_smul,star_smul,star_star]; rfl

theorem dyad_span {S : Set (Vec H)} {L : Mat H →ₗ[ℂ] ℂ}
    (h : ∀ u ∈ S, ∀ v ∈ S, L (dyad u v) = 0)
    {u v : Vec H} (hu : u ∈ Submodule.span ℂ S) (hv : v ∈ Submodule.span ℂ S) :
    L (dyad u v) = 0 := by
  apply span_ind (L.comp (dyadL v)) _ hu
  intro x hx
  have h' : dyadR L x v = 0 := span_ind (dyadR L x) (fun y hy => by
    change star (L (dyad x y)) = 0
    rw [h x hx y hy,star_zero]) hv
  exact star_eq_zero.mp h'

private theorem polar (u v : Vec H) :
    (2:ℂ) • dyad u v = ray (u+v) - ray u - ray v +
      Complex.I • (ray (u + Complex.I • v) - ray u - ray v) := by
  ext i j : 1
  simp only [ray,dyad,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Pi.star_apply,Pi.add_apply,Pi.smul_apply,Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

variable [Fintype H] [Fintype K] {Q : Mat H}

theorem ray_supported {u : Vec H} (hq : Q.IsHermitian) (hu : Q *ᵥ u = u) :
    Q * ray u * Q = ray u := by
  have h : star u ᵥ* Q = star u := by rw [← hq.eq,vecMul_conjTranspose,star_star,hu]
  rw [ray,dyad,mul_vecMulVec,hu,vecMulVec_mul,h]

theorem resolves_of_pairs {S : B → Set (Vec H)} (hq : Q.IsHermitian)
    (supp : ∀ b, ∀ u ∈ S b, Q *ᵥ u = u)
    (test : ∀ L : Mat H →ₗ[ℂ] ℂ, L Q ≠ 0 →
      ∃ b, ∃ u ∈ S b, ∃ v ∈ S b, L (dyad u v) ≠ 0) :
    Resolves Q (fun b => rays (S b)) := by
  unfold Resolves
  by_contra hn
  obtain ⟨L,hL,mapL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨b,u,hu,v,hv,h⟩ := test L hL
  let W := Submodule.span ℂ (S b)
  have van (x : Vec H) (hx : x ∈ W) : L (ray x) = 0 := by
    have e := span_ind (Q.mulVecLin - LinearMap.id) (S:=S b)
      (fun a ha => sub_eq_zero.mpr (supp b a ha)) hx
    have keep : Q *ᵥ x = x := sub_eq_zero.mp e
    apply (Submodule.mem_bot ℂ).mp
    rw [← mapL]
    exact ⟨ray x,Submodule.subset_span
      ⟨b,⟨x,hx,rfl⟩,ray_psd _,ray_supported hq keep⟩,rfl⟩
  have xu : u ∈ W := Submodule.subset_span hu
  have xv : v ∈ W := Submodule.subset_span hv
  have eq := congrArg L (polar u v)
  rw [map_smul,map_add,map_smul,map_sub,map_sub,map_sub,map_sub,
    van _ (W.add_mem xu xv),van _ xu,van _ xv,van _ (W.add_mem xu (W.smul_mem _ xv))] at eq
  exact h (by simpa using eq)

theorem value_ray (T : Mat (H × K)) (u : Vec H) (v : Vec K) :
    value T (ray u) (ray v) = star (pair u v) ⬝ᵥ T *ᵥ pair u v := by
  rw [value,← pair_ray,ray,dyad,Matrix.trace_mul_comm,mul_vecMulVec,trace_vecMulVec,
    dotProduct_comm]

theorem rays_zero {T : Mat (H × K)} (ht : T.PosSemidef) {U : Set (Vec H)} {V : Set (Vec K)}
    (hz : ∀ u ∈ U, ∀ v ∈ V, value T (ray u) (ray v) = 0)
    {A : Mat H} {B : Mat K} (ha : rays U A) (hb : rays V B) : value T A B = 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  rw [value_ray,ht.dotProduct_mulVec_zero_iff]
  let left (v : Vec K) : Vec H →ₗ[ℂ] Vec (H × K) := {
    toFun := fun u => pair u v
    map_add' := by intros; ext; simp [pair,add_mul]
    map_smul' := by intros; ext; simp [pair,mul_assoc] }
  let right (u : Vec H) : Vec K →ₗ[ℂ] Vec (H × K) := {
    toFun := fun v => pair u v
    map_add' := by intros; ext; simp [pair,mul_add]
    map_smul' := by intros; ext; simp [pair,mul_left_comm] }
  apply span_ind (T.mulVecLin.comp (left v)) _ hu
  intro x hx
  apply span_ind (T.mulVecLin.comp (right x)) _ hv
  intro y hy
  exact (ht.dotProduct_mulVec_zero_iff _).mp ((value_ray T x y).symm.trans (hz x hx y hy))

theorem projection_columns (hq : Q.IsHermitian) (sq : Q * Q = Q) :
    ∑ i, ray (Q.col i) = Q := by
  have he : ∑ i, ray (Q.col i) = Q * Qᴴ := by
    ext j k : 1
    simp [ray,dyad,Matrix.sum_apply,vecMulVec_apply,Matrix.mul_apply]
  rw [he,hq.eq,sq]

end Werner.Exclusion
