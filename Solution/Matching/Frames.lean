module

public import Solution.Matching.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite distribution of real three-planes in five dimensions
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace Werner.Spin.Detector
open Limit (eps eps_sq Triple Point)
open Werner.Matching (sizeSq)

def plane (i j : Axis) (r : Bool) : Point :=
  Real.sqrt (1/2) • (coord i + eps r • coord j)

def plain (π : Order) : Frame := ![coord (π 0),coord (π 1),coord (π 3)]
def slant (π : Order) (r s : Bool) : Frame :=
  ![coord (π 0),plane (π 1) (π 2) r,plane (π 3) (π 4) s]

abbrev Lottery := Fin 7 × Order × Bool × Bool
def frames (z : Lottery) : Frame :=
  if z.1 = 0 then plain z.2.1 else slant z.2.1 z.2.2.1 z.2.2.2

theorem plain_ortho (π : Order) : Ortho (plain π) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp +decide [plain,coord_dot,π.injective.eq_iff]

private theorem plane_unit {i j : Axis} (h : i ≠ j) (r : Bool) :
    plane i j r ⬝ᵥ plane i j r = 1 := by
  rw [plane,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  simp only [smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_add,smul_eq_mul,
    coord_dot,h,Ne.symm h,if_false,if_true]
  cases r <;> norm_num [eps]

theorem slant_ortho (π : Order) (r s : Bool) : Ortho (slant π r s) := by
  have h12 := plane_unit (π.injective.ne (by decide : (1:Axis) ≠ 2)) r
  have h34 := plane_unit (π.injective.ne (by decide : (3:Axis) ≠ 4)) s
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact h12
    | exact h34
    | simp +decide [slant,plane,smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_add,
        coord_dot,π.injective.eq_iff]

theorem frames_ortho (z : Lottery) : Ortho (frames z) := by
  unfold frames
  split
  · exact plain_ortho _
  · exact slant_ortho _ _ _

theorem plane_mass (v : TestVec) (i j : Axis) (r : Bool) :
    Complex.normSq (amp (plane i j r) v) =
      (Complex.normSq (v i) + Complex.normSq (v j))/2 + eps r * cross v i j := by
  rw [plane,amp_smul,amp_add_left,amp_coord,amp_smul,amp_coord,Complex.normSq_mul,
    Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  cases r <;> simp [eps,cross,Complex.normSq_apply] <;> ring

theorem plane_le (v : TestVec) (i j : Axis) (r : Bool) :
    Complex.normSq (amp (plane i j r) v) ≤ Complex.normSq (v i) + Complex.normSq (v j) := by
  have h := Complex.normSq_nonneg (amp (plane i j (!r)) v)
  rw [plane_mass] at h ⊢
  cases r <;> simp [eps] at h ⊢ <;> linarith

theorem five (v : TestVec) (π : Order) : sizeSq v =
    Complex.normSq (v (π 0)) + Complex.normSq (v (π 1)) + Complex.normSq (v (π 2)) +
    Complex.normSq (v (π 3)) + Complex.normSq (v (π 4)) := by
  rw [sizeSq,← Equiv.sum_comp π (fun i => Complex.normSq (v i)),Fin.sum_univ_five]

theorem plain_mass (v : TestVec) (π : Order) :
    projected (plain π) v = Complex.normSq (v (π 0)) + Complex.normSq (v (π 1)) +
      Complex.normSq (v (π 3)) := by
  simp [projected,Triple,Fin.sum_univ_three,plain,amp_coord]

theorem slant_mass (v : TestVec) (π : Order) (r s : Bool) :
    projected (slant π r s) v = (sizeSq v + Complex.normSq (v (π 0))) / 2 +
      eps r * cross v (π 1) (π 2) + eps s * cross v (π 3) (π 4) := by
  rw [five v π]
  simp [projected,Triple,Fin.sum_univ_three,slant,amp_coord,plane_mass]
  ring

theorem frames_le (z : Lottery) (v : TestVec) : projected (frames z) v ≤ sizeSq v := by
  rcases z with ⟨l,π,r,s⟩
  rw [five v π]
  unfold frames
  dsimp only
  split
  · rw [plain_mass]
    linarith [Complex.normSq_nonneg (v (π 2)),Complex.normSq_nonneg (v (π 4))]
  · simp [projected,Triple,Fin.sum_univ_three,slant,amp_coord]
    linarith [plane_le v (π 1) (π 2) r,plane_le v (π 3) (π 4) s]

end Werner.Spin.Detector
