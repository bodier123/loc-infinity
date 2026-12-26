module

public import Solution.Bob
public import Solution.Four

/-!
# Alice's resolutions

Every nonzero covector must have enough choices on one site. Applying
this to a single slot of a matrix element four times yields two product
vectors in the same allowed space, for any assignment of labels to the
questions in the small list.
-/
@[expose] public noncomputable section
open Matrix Finset Function
open scoped Matrix ComplexOrder
namespace Werner.Exclusion.Program

variable {H K I Y Z : Type} [Fintype H] [Fintype K] {T : Mat (H × K)} {r : ℕ}
  (p : Program K Y Z)

/-- The given local vector forbids every vector with Bob's indicated label. -/
def excludes (T : Mat (H × K)) (y : Y) (z : Z) (u : Vec H) :=
  ∀ v ∈ p.X y z, value T (ray u) (ray v) = 0

/-- At least r programs work for each nonzero vector. The vector certifying
exclusion can depend on the program, the label and the input vector. -/
def Hits (T : Mat (H × K)) (r : ℕ) : Prop :=
  ∀ v : Vec H, v ≠ 0 → ∃ S : Room Y r, ∀ y ∈ S.val, ∀ z : Z,
    ∃ u : Vec H, p.excludes T y z u ∧ star v ⬝ᵥ u ≠ 0

theorem functional (hit : p.Hits T r) (L : Vec H →ₗ[ℂ] ℂ) {w : Vec H} (h : L w ≠ 0) :
    ∃ S : Room Y r, ∀ y ∈ S.val, ∀ z : Z,
      ∃ u : Vec H, p.excludes T y z u ∧ L u ≠ 0 := by
  classical
  let v : Vec H := fun i => star (L (Pi.single i 1))
  have e (u : Vec H) : star v ⬝ᵥ u = L u := by
    have a : (∑ i, u i • (Pi.single i (1:ℂ) : Vec H)) = u := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← a]
    simp [v,dotProduct,map_sum,mul_comm]
  have nz : v ≠ 0 := by
    intro hv
    exact h (by rw [← e,hv,star_zero,zero_dotProduct])
  simpa only [e] using hit v nz

variable [Fintype I] [Fintype Y] [DecidableEq I] [DecidableEq Y]
  {q : Y → ℝ} {θ : ℝ} (t : Tilt q r θ)

def alice (T : Mat (H × K)) (w : I → Y) (c : Label I Z) : Set (Vec (I → H)) :=
  {v | ∃ u, v = tensor u ∧ (t.charge w c.1 < 1 →
    Twice (p.excludes T) w c.1 c.2.1 c.2.2 u)}

theorem never [DecidableEq K] (ht : T.PosSemidef) (w : I → Y) (c : Label I Z)
    (A : Mat (I → H)) (B : Mat (I → K))
    (ha : rays (p.alice t T w c) A) (hb : rays (p.bob t w c) B) :
    value (copies I T) A B = 0 := by
  refine rays_zero (copies_psd ht) ?_ ha hb
  rintro _ ⟨u,rfl,hu⟩ _ ⟨hf,v,rfl,_,hv⟩
  obtain ⟨⟨i,hi,pi⟩,⟨j,hj,pj⟩⟩ := hu hf
  rw [ray_tensor,ray_tensor,box_value]
  rcases hv with h|h
  · exact prod_eq_zero (mem_univ i) (pi _ (h _ hi))
  · exact prod_eq_zero (mem_univ j) (pj _ (h _ hj))

variable [DecidableEq H]

omit [Fintype H] [Fintype Y] [DecidableEq I] [DecidableEq Y] in
private theorem basis_tensor (j : I → H) :
    (1 : Mat (I → H)).col j = tensor (fun i => (1:Mat H).col (j i)) := by
  rw [← tensor_col,box_one]

omit [Fintype Y] [DecidableEq Y] in
private theorem start (L : Mat (I → H) →ₗ[ℂ] ℂ) (hL : L 1 ≠ 0) :
    ∃ u v : I → Vec H, L (dyad (tensor u) (tensor v)) ≠ 0 := by
  by_contra! h
  apply hL
  have e := projection_columns (Q := (1 : Mat (I → H))) isHermitian_one (one_mul _)
  rw [← e,map_sum]
  apply sum_eq_zero
  intro j _
  rw [basis_tensor]
  exact h _ _

variable [Fintype Z]

theorem alice_resolves (hit : p.Hits T r)
    {w : Fin (length I Y Z) → I → Y} (hw : t.Covers (Z:=Z) w)
    (f : Fin (length I Y Z) → Label I Z) :
    Resolves 1 (fun j => rays (p.alice t T (w j) (f j))) := by
  apply resolves_of_pairs isHermitian_one (fun _ _ _ => one_mulVec _)
  intro L hL
  let P (u v : I → Vec H) := L (dyad (tensor u) (tensor v)) ≠ 0
  have left (u v) (hu : P u v) (i : I) : ∃ S : Room Y r, ∀ y ∈ S.val, ∀ z,
      ∃ a, p.excludes T y z a ∧ P (update u i a) v := by
    let φ := L.comp ((dyadL (tensor v)).comp (insertVec u i))
    have n : φ (u i) ≠ 0 := by
      simp only [φ,LinearMap.comp_apply,insertVec_self]
      exact hu
    exact p.functional hit φ n
  have right (u v) (hu : P u v) (i : I) : ∃ S : Room Y r, ∀ y ∈ S.val, ∀ z,
      ∃ a, p.excludes T y z a ∧ P u (update v i a) := by
    let φ := (dyadR L (tensor u)).comp (insertVec v i)
    have rel (a) : φ a ≠ 0 ↔ P u (update v i a) := not_congr star_eq_zero
    have n : φ (v i) ≠ 0 := (rel _).mpr (by rw [update_eq_self]; exact hu)
    simpa only [rel] using p.functional hit φ n
  obtain ⟨j,ok⟩ := four hw (p.excludes T) P (start L hL) left right
  by_cases hf : t.charge (w j) (f j).1 < 1
  · obtain ⟨u,v,h,hu,hv⟩ := ok _ hf (f j).2.1 (f j).2.2
    exact ⟨j,_,⟨u,rfl,fun _ => hu⟩,_,⟨v,rfl,fun _ => hv⟩,h⟩
  · obtain ⟨u,v,h⟩ := start L hL
    exact ⟨j,_,⟨u,rfl,fun e => (hf e).elim⟩,_,⟨v,rfl,fun e => (hf e).elim⟩,h⟩

end Werner.Exclusion.Program
