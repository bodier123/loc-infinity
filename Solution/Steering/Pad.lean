module

public import Solution.Steering.Matrices
public import Solution.Matching.Placement

/-!
# Placing a joint test on an ordered list of positions

The two identities needed below cover a joint test paired with a product
operator, and two joint tests on the same positions in opposite labs.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Kronecker BigOperators
namespace Werner.Steering
open Exclusion (Mat copies value box box_psd box_one box_value)
open Matching (plant prod_plant prod_split plant_apply plant_outside)

variable {I J H K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq H] [DecidableEq K] [Fintype H] [Fintype K]

theorem by_boxes (A : Mat (I → H)) {P : Mat (I → H) → Prop}
    (hz : P 0) (ha : ∀ X Y, P X → P Y → P (X + Y))
    (hr : ∀ (c : ℂ) X, P X → P (c • X)) (hb : ∀ M, P (box M)) : P A := by
  have step {f : (I → H) → Mat (I → H)} (ht : ∀ i, P (f i)) (s : Finset (I → H)) :
      P (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert i s hi ih => rw [sum_insert hi]; exact ha _ _ (ht i) ih
  rw [matrix_eq_sum_single A]
  refine step (fun u => step (fun v => ?_) _) _
  have e : (Matrix.single u v (1:ℂ)) = box (fun i => Matrix.single (u i) (v i) 1) := by
    ext i j : 1
    simp [box,Matrix.single_apply,Fintype.prod_ite_zero,forall_and,funext_iff]
  simpa only [← e,Matrix.smul_single,smul_eq_mul,mul_one] using
    hr (A u v) _ (hb (fun i => Matrix.single (u i) (v i) 1))

omit [Fintype H] [DecidableEq J] in
def pad (s : J → I) : Mat (J → H) →ₗ[ℂ] Mat (I → H) where
  toFun A u v := A (u ∘ s) (v ∘ s) * ∏ i ∈ univ \ univ.image s, (1:Mat H) (u i) (v i)
  map_add' A B := by ext u v : 1; simp [add_mul]; rfl
  map_smul' r A := by ext u v : 1; simp [mul_assoc]; rfl

omit [Fintype H] [DecidableEq J] in
theorem pad_box {s : J → I} (hs : Function.Injective s) (M : J → Mat H) :
    pad s (box M) = box (plant s (fun _ => 1) M) := by
  ext i j : 1
  rw [box,prod_plant hs (fun _ => (1 : Mat H)) M (fun a A => A (i a) (j a))]
  rfl

omit [Fintype H] [DecidableEq J] in
theorem pad_one {s : J → I} (hs : Function.Injective s) :
    pad s (1 : Mat (J → H)) = 1 := by
  have e : plant s (fun _ => (1:Mat H)) (fun _ => 1) = fun _ => 1 := by
    funext i
    unfold plant
    split <;> rfl
  simpa only [e,box_one] using pad_box hs (fun _ => (1:Mat H))

omit [DecidableEq J] in
theorem pad_pos {s : J → I} (hs : Function.Injective s)
    {A : Mat (J → H)} (hA : A.PosSemidef) : (pad s A).PosSemidef := by
  let Z : Mat H := Matrix.of (fun _ _ => 1)
  have hz : Z.PosSemidef := by
    simpa [vecMulVec,Z] using posSemidef_vecMulVec_self_star (fun _ : H => (1:ℂ))
  let B := plant s (fun _ => (1:Mat H)) (fun _ => Z)
  have hb (i : I) : (B i).PosSemidef := by
    unfold B plant
    split
    · exact hz
    · exact PosSemidef.one
  have e : pad s A = A.submatrix (fun u => u ∘ s) (fun u => u ∘ s) ⊙ box B := by
    ext u v : 1
    rw [hadamard_apply,submatrix_apply,box]
    unfold B
    rw [prod_plant hs (fun _ => (1 : Mat H)) (fun _ => Z) (fun i M => M (u i) (v i))]
    simp only [Z,Matrix.of_apply,prod_const_one,one_mul]
    rfl
  rw [e]
  exact (hA.submatrix _).hadamard (box_psd hb)

omit [Fintype H] [DecidableEq J] in
theorem pad_herm (s : J → I) {A : Mat (J → H)} (hA : A.IsHermitian) :
    (pad s A).IsHermitian := by
  ext u v : 1
  change star (A (v ∘ s) (u ∘ s) * ∏ i ∈ univ \ univ.image s, (1:Mat H) (v i) (u i)) = _
  simp only [star_mul',star_prod,hA.apply,(isHermitian_one (n:=H) (α:=ℂ)).apply]
  rfl

theorem trace_pad {s : J → I} (hs : Function.Injective s)
    (A : Mat (J → H)) (R : I → Mat H) :
    (pad s A * box R).trace =
      (A * box (R ∘ s)).trace * ∏ i ∈ univ \ univ.image s, (R i).trace := by
  induction A using by_boxes with
  | hz => simp
  | ha _ _ h g => rw [map_add,Matrix.add_mul,trace_add,h,g,Matrix.add_mul,trace_add,add_mul]
  | hr c _ h => rw [map_smul,Matrix.smul_mul,trace_smul,h,Matrix.smul_mul,trace_smul,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  | hb M =>
    rw [pad_box hs,box_pair,prod_plant hs (fun _ => (1 : Mat H)) M
      (fun i U => (U * R i).trace),box_pair]
    simp only [Function.comp_apply,Matrix.one_mul]

theorem value_pad {s : J → I} (hs : Function.Injective s)
    {T : Mat (H × K)} (ht : T.trace = 1) (A : Mat (J → H)) (B : Mat (J → K)) :
    value (copies I T) (pad s A) (pad s B) = value (copies J T) A B := by
  induction A using by_boxes with
  | hz => simp [value]
  | ha X Y h g =>
    simp only [value] at *
    rw [map_add,add_kronecker,Matrix.add_mul,trace_add,h,g,add_kronecker,Matrix.add_mul,trace_add]
  | hr c _ h =>
    simp only [value] at *
    rw [map_smul,smul_kronecker,Matrix.smul_mul,trace_smul,h,smul_kronecker,Matrix.smul_mul,trace_smul]
  | hb M =>
    induction B using by_boxes with
    | hz => simp [value]
    | ha X Y h g =>
      simp only [value] at *
      rw [map_add,kronecker_add,Matrix.add_mul,trace_add,h,g,kronecker_add,Matrix.add_mul,trace_add]
    | hr c _ h =>
      simp only [value] at *
      rw [map_smul,kronecker_smul,Matrix.smul_mul,trace_smul,h,kronecker_smul,Matrix.smul_mul,trace_smul]
    | hb N =>
      rw [pad_box hs,pad_box hs,box_value,box_value,prod_split hs]
      simp only [plant_apply hs]
      refine (congrArg (_ * ·) (prod_eq_one fun i hi => ?_)).trans (mul_one _)
      have hn : ¬ ∃ j, s j = i := by
        rintro ⟨j,hj⟩
        exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨j,mem_univ _,hj⟩)
      rw [plant_outside _ _ hn,plant_outside _ _ hn]
      exact Exclusion.value_one _ ht

end Werner.Steering
