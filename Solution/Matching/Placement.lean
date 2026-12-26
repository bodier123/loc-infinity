module

public import Solution.Matching.Plant
public import Solution.Boxes

/-!
# Placing group measurements on a list of distinct copies

An entry formula multiplies the effects of the groups and the identity
on the unused sites. Positivity follows by restriction and a Hadamard
product. A collision will be handled separately.
-/
@[expose] public noncomputable section
open Finset Matrix Function
open scoped Matrix BigOperators ComplexOrder

namespace Werner.Matching
open Exclusion (Mat box box_psd box_one)

variable {I J K D H X : Type}

theorem plant_outside {s : J → I} (u : I → X) (x : J → X)
    {i : I} (hi : ¬ ∃ j, s j = i) :
    plant s u x i = u i := dif_neg hi

theorem plant_apply {s : J → I} (hs : Injective s) (u : I → X) (x : J → X) (j : J) :
    plant s u x (s j) = x j := congrFun (plant_at hs u x) j

variable [Fintype I] [Fintype J] [DecidableEq I]

theorem prod_split {s : J → I} (hs : Injective s) {M : Type} [CommMonoid M] (f : I → M) :
    (∏ a, f a) = (∏ j, f (s j)) * ∏ a ∈ univ \ univ.image s, f a := by
  rw [mul_comm,← prod_image hs.injOn,prod_sdiff (subset_univ _)]

theorem prod_plant {s : J → I} (hs : Injective s) {M : Type} [CommMonoid M]
    (u : I → X) (x : J → X) (f : I → X → M) :
    (∏ a, f a (plant s u x a)) =
      (∏ j, f (s j) (x j)) * ∏ a ∈ univ \ univ.image s, f a (u a) := by
  rw [prod_split hs]
  simp only [plant_apply hs]
  congr 1
  refine prod_congr rfl fun a ha => congrArg (f a) (plant_outside _ _ ?_)
  rintro ⟨j,h⟩
  exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨j,mem_univ _,h⟩)

theorem prod_active {s : J → I} (hs : Injective s) {M : Type} [CommMonoid M]
    (x : J → M) : (∏ a, plant s (fun _ => 1) x a) = ∏ j, x j := by
  simpa using prod_plant hs (fun _ => 1) x (fun _ v => v)

variable [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [DecidableEq H]

def groupAt (d : I × K → D) (i : D → H) (a : I) (b : K) := i (d (a,b))

def unused (d : I × K → D) (i j : D → H) :=
  ∏ c ∈ univ \ univ.image d, (1 : Mat H) (i c) (j c)

def pack (d : I × K → D) (A : I → Mat (K → H)) : Mat (D → H) :=
  fun i j => (∏ a, A a (groupAt d i a) (groupAt d j a)) * unused d i j

omit [DecidableEq I] [DecidableEq K] in
theorem pack_box {d : I × K → D} (hd : Injective d) (B : I × K → Mat H) :
    pack d (fun a => box (fun b => B (a,b))) =
      box (plant d (fun _ => 1) B) := by
  ext i j : 1
  rw [box,prod_plant hd (fun _ => (1 : Mat H)) B (fun a M => M (i a) (j a)),Fintype.prod_prod_type]
  rfl

omit [DecidableEq I] [DecidableEq K] in
theorem pack_one {d : I × K → D} (hd : Injective d) :
    pack d (fun _ => (1 : Mat (K → H))) = 1 := by
  have h : plant d (fun _ => (1:Mat H)) (fun _ => 1) = fun _ => 1 := by
    ext
    unfold plant
    split <;> rfl
  simpa only [h,box_one] using pack_box hd (fun _ => (1:Mat H))

omit [DecidableEq K] in
theorem pack_sum [Fintype X] (d : I × K → D) (A : I → X → Mat (K → H)) :
    (∑ x : I → X, pack d (fun a => A a (x a))) = pack d (fun a => ∑ y, A a y) := by
  ext i j : 1
  simp only [Matrix.sum_apply,pack,← Finset.sum_mul,Fintype.prod_sum]

omit [DecidableEq I] in
theorem pack_pos [Fintype H] {d : I × K → D} (hd : Injective d)
    {A : I → Mat (K → H)} (hA : ∀ a, (A a).PosSemidef) : (pack d A).PosSemidef := by
  let unit : Mat H := Matrix.of (fun _ _ => 1)
  have hu : unit.PosSemidef := by
    simpa [vecMulVec,unit] using posSemidef_vecMulVec_self_star (fun _ : H => (1:ℂ))
  let B := plant d (fun _ => (1:Mat H)) (fun _ => unit)
  have hb (c : D) : (B c).PosSemidef := by
    unfold B plant
    split
    · exact hu
    · exact PosSemidef.one
  have eq : pack d A = (box A).submatrix (groupAt d) (groupAt d) ⊙ box B := by
    ext i j : 1
    rw [hadamard_apply,submatrix_apply,show box B i j = unused d i j by
      unfold B
      rw [box,prod_plant hd (fun _ => (1 : Mat H)) (fun _ => unit) (fun c M => M (i c) (j c))]
      simp [unit,unused]]
    rfl
  rw [eq]
  exact ((box_psd hA).submatrix _).hadamard (box_psd hb)

end Werner.Matching
