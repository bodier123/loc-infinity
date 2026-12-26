module

public import Solution.SpinTensor

/-!
# A six-letter quadratic estimate for the spin words

The positive comparison below uses only the sign picked up by exchanging
two spin letters. Tensor products of the upper and lower comparisons
are proved directly by the Schur product theorem.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate Kronecker Matrix
namespace Werner.Spin.Energy
open Exclusion (box)

abbrev Letter := Option Axis
abbrev Letters (I : Type) := I → Letter

def factor : Letter → ℝ
  | none => 1
  | some _ => 2

def edge : Letter → Letter → ℂ
  | some i, some j => if i = j then 1 else -1
  | _, _ => 1

def ray {X : Type} (a : X → ℝ) : Mat X := fun i j => (a i:ℂ) * a j

theorem ray_pos {X : Type} [Fintype X] (a : X → ℝ) : (ray a).PosSemidef := by
  convert posSemidef_vecMulVec_self_star (fun i => (a i:ℂ)) using 1
  ext i j : 1
  simp [ray,vecMulVec_apply]

def delta (i : Axis) : Letter → ℝ
  | none => 0
  | some j => (if i = j then 1 else 0) - 1/5

def center : Mat Letter := ∑ i, ray (delta i)

theorem center_pos : center.PosSemidef :=
  posSemidef_sum univ fun i _ => ray_pos (delta i)

@[simp] theorem center_left (x : Letter) : center none x = 0 := by
  simp [center,Matrix.sum_apply,ray,delta]

@[simp] theorem center_right (x : Letter) : center x none = 0 := by
  simp [center,Matrix.sum_apply,ray,delta]

@[simp] theorem center_entry (i j : Axis) :
    center (some i) (some j) = (if i = j then 1 else 0) - 1/5 := by
  simp only [center,Matrix.sum_apply,ray,delta,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,apply_ite Complex.ofReal,Complex.ofReal_zero,
    sub_mul,mul_sub,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  simp only [eq_comm (a:=j) (b:=i)]
  ring

def U := ray factor + (10/3:ℝ) • center
def V : Mat Letter := fun i j => edge i j * U i j
def D := diagonal (fun x => (5:ℂ) * factor x)

theorem U_lower : (U - ray factor).PosSemidef := by
  rw [U,add_sub_cancel_left]
  exact center_pos.smul (by norm_num : (0:ℝ) ≤ 10/3)

theorem U_pos : U.PosSemidef := (ray_pos _).add (center_pos.smul (by norm_num : (0:ℝ) ≤ 10/3))

def s : Letter → ℝ
  | none => 2
  | some _ => -1

def h : Letter → ℝ
  | none => 0
  | some _ => 1

def j : Letter → ℝ
  | none => 3
  | some _ => 1

theorem D_sub : (D - V).PosSemidef := by
  suffices D - V = ray s + (7/3:ℝ) • ray h by
    rw [this]
    exact (ray_pos _).add ((ray_pos _).smul (by norm_num : (0:ℝ) ≤ 7/3))
  ext x y : 1
  cases x <;> cases y <;>
    simp [D,V,U,diagonal_apply,edge,ray,s,h,factor,Complex.real_smul]
  all_goals try split_ifs
  all_goals norm_num

theorem D_add : (D + V).PosSemidef := by
  suffices D + V = (2/3:ℝ) • ray j + (20:ℝ) • center by
    rw [this]
    exact ((ray_pos _).smul (by norm_num : (0:ℝ) ≤ 2/3)).add
      (center_pos.smul (by norm_num : (0:ℝ) ≤ 20))
  ext x y : 1
  cases x <;> cases y <;>
    simp [D,V,U,diagonal_apply,edge,ray,j,factor,Complex.real_smul]
  all_goals try split_ifs
  all_goals norm_num

variable {H I : Type} [Fintype H] [Fintype I]

omit [Fintype H] in
private theorem combine {A B C E : Mat H} (ab : (A+B).PosSemidef)
    (a : (A-B).PosSemidef) (ce : (C+E).PosSemidef) (c : (C-E).PosSemidef) :
    (A ⊙ C - B ⊙ E).PosSemidef := by
  have p := ((ab.hadamard c).add (a.hadamard ce)).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  convert! p using 1
  ext i k : 1
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,hadamard_apply,
    Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

def part (T : Finset I) (A : Mat H) : Mat (I → H) :=
  fun i k => ∏ t ∈ T, A (i t) (k t)

omit [Fintype H] [Fintype I] in
theorem part_empty (A : Mat H) :
    part (∅ : Finset I) A = ray (fun _ : I → H => 1) := by
  ext i k : 1
  simp [part,ray]

omit [Fintype H] [Fintype I] in
theorem part_insert [DecidableEq I] {T : Finset I} {t : I} (ht : t ∉ T) (A : Mat H) :
    part (insert t T) A =
      A.submatrix (fun i => i t) (fun i => i t) ⊙ part T A := by
  ext i k : 1
  simp [part,prod_insert ht]

theorem box_pm {A B : Mat H} (ab : (A+B).PosSemidef) (a : (A-B).PosSemidef) :
    (box (fun _ : I => A) - box (fun _ : I => B)).PosSemidef := by
  classical
  suffices ∀ T : Finset I, (part T A + part T B).PosSemidef ∧
      (part T A - part T B).PosSemidef from (this univ).2
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [part_empty,part_empty,sub_self]
    exact ⟨(ray_pos _).add (ray_pos _),.zero⟩
  | @insert t S ht ih =>
    rw [part_insert ht,part_insert ht]
    have e := ab.submatrix (fun i : I → H => i t)
    have d := a.submatrix (fun i : I → H => i t)
    rw [submatrix_add] at e
    rw [submatrix_sub] at d
    refine ⟨?_,combine e d ih.1 ih.2⟩
    have p := combine e d (E := -part S B) (by simpa [sub_eq_add_neg] using ih.2) (by simpa using ih.1)
    convert! p using 1
    ext i k : 1
    simp [sub_eq_add_neg]

def times (I : Type) [Fintype I] (A : Mat Letter) := box (fun _ : I => A)

theorem upper (I : Type) [Fintype I] :
    (times I D - times I V).PosSemidef := box_pm D_add D_sub

theorem lower (I : Type) [Fintype I] :
    (times I U - times I (ray factor)).PosSemidef :=
  box_pm (U_pos.add (ray_pos _)) U_lower

end Werner.Spin.Energy
