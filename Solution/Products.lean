module

public import Solution.Dyads

/-!
# Product vectors and ranges of product projections
-/
@[expose] public noncomputable section
open Finset Function Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker
namespace Werner.Exclusion
variable {H K I : Type} [Fintype I]

def tensor (u : I → Vec H) : Vec (I → H) := fun j => ∏ i, u i (j i)

theorem ray_tensor (u : I → Vec H) : ray (tensor u) = box (fun i => ray (u i)) := by
  ext j k : 1
  simp [ray,dyad,tensor,box,vecMulVec_apply,prod_mul_distrib]

theorem tensor_col (M : I → Mat H) (j : I → H) :
    (box M).col j = tensor (fun i => (M i).col (j i)) := rfl

variable [DecidableEq I]

theorem tensor_update (u : I → Vec H) (s : I) (v : Vec H) (j : I → H) :
    tensor (update u s v) j = v (j s) * ∏ i ∈ univ.erase s, u i (j i) := by
  rw [tensor,← mul_prod_erase _ _ (mem_univ s),update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

def insertVec (u : I → Vec H) (s : I) : Vec H →ₗ[ℂ] Vec (I → H) where
  toFun v := tensor (update u s v)
  map_add' v w := by
    ext j : 1
    simp only [tensor_update,Pi.add_apply,add_mul]
  map_smul' c v := by
    ext j : 1
    simp only [tensor_update,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc]

@[simp] theorem insertVec_self (u : I → Vec H) (s : I) : insertVec u s (u s) = tensor u := by
  change tensor (update u s (u s)) = _
  rw [update_eq_self]

/-- The allowed product vectors, before taking their span. -/
def words (X : I → Set (Vec H)) : Set (Vec (I → H)) :=
  {v | ∃ w, (∀ i, w i ∈ X i) ∧ v = tensor w}

theorem tensor_span (X : I → Set (Vec H)) (u : I → Vec H)
    (h : ∀ i, u i ∈ Submodule.span ℂ (X i)) :
    tensor u ∈ Submodule.span ℂ (words X) := by
  suffices ∀ S : Finset I, ∀ v : I → Vec H,
      (∀ i ∈ S, v i ∈ Submodule.span ℂ (X i)) → (∀ i ∉ S, v i ∈ X i) →
      tensor v ∈ Submodule.span ℂ (words X) from
    this univ u (fun i _ => h i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v _ hv
    exact Submodule.subset_span ⟨v,fun i => hv i (notMem_empty _),rfl⟩
  | @insert i S hi ih =>
    intro v hv hrest
    let W := Submodule.span ℂ (words X)
    have hm : Submodule.span ℂ (X i) ≤ W.comap (insertVec v i) := by
      apply Submodule.span_le.mpr
      intro a ha
      change tensor (update v i a) ∈ W
      apply ih
      · intro k hk
        rw [update_of_ne (show k ≠ i by rintro rfl; exact hi hk)]
        exact hv _ (mem_insert_of_mem hk)
      · intro k hk
        by_cases e : k = i
        · subst k; rwa [update_self]
        · rw [update_of_ne e]
          exact hrest _ (by simp [e,hk])
    have keep : insertVec v i (v i) ∈ W := hm (hv i (mem_insert_self _ _))
    rwa [insertVec_self] at keep

variable [Fintype H] [Fintype K]

theorem box_mul (M N : I → Mat H) : box M * box N = box (fun i => M i * N i) := by
  ext u v : 1
  simp only [Matrix.mul_apply,box,← prod_mul_distrib,Fintype.prod_sum]

theorem box_vec (M : I → Mat H) (u : I → Vec H) :
    box M *ᵥ tensor u = tensor (fun i => M i *ᵥ u i) := by
  ext j : 1
  simp only [mulVec,dotProduct,box,tensor,← prod_mul_distrib,Fintype.prod_sum]

omit [DecidableEq I] in
theorem copies_psd {T : Mat (H × K)} (ht : T.PosSemidef) : (copies I T).PosSemidef := by
  let f (u : (I → H) × (I → K)) (i : I) := (u.1 i,u.2 i)
  exact (box_psd (I:=I) (fun _ => ht)).submatrix f

theorem copies_trace {T : Mat (H × K)} (h1 : T.trace = 1) : (copies I T).trace = 1 := by
  classical
  have eq := box_value T (fun _ : I => (1:Mat H)) (fun _ => (1:Mat K))
  simp only [box_one,value_one _ h1,prod_const_one] at eq
  rwa [value,one_kronecker_one,Matrix.one_mul] at eq

end Werner.Exclusion
