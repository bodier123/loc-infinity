module

public import Solution.SpinRates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Spin rotations by reflections

Conjugation with a unit spin observable fixes the corresponding line
and reverses its orthogonal complement. Successively aligning three
lines realizes an arbitrary orthonormal triple up to signs. The scores
will use the same signs, so only the projection enters the estimates.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators

namespace Werner.Spin.Detector
open Limit (Point Triple active axis)

abbrev Frame := Triple → Point
def Ortho (p : Frame) := ∀ i j, p i ⬝ᵥ p j = if i = j then 1 else 0
def coord (i : Axis) : Point := Pi.single i 1

theorem coord_dot (i j : Axis) : coord i ⬝ᵥ coord j = if i = j then 1 else 0 := by
  simp [coord,Pi.single_apply,eq_comm]

theorem coord_obs (i : Axis) : obs (coord i) = G i := by
  simp [obs,coord,Pi.single_apply,ite_smul]

theorem obs_sub (u v : Point) : obs (u-v) = obs u - obs v := by
  simp only [obs,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem obs_smul (t : ℝ) (u : Point) : obs (t • u) = t • obs u := by
  simp only [obs,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem obs_inner (u v : Point) :
    obs u * obs v + obs v * obs u = (2*(u ⬝ᵥ v)) • (1 : Mat Lab) := by
  calc
    _ = ∑ i, v i • (obs u * G i + G i * obs u) := by
      simp only [smul_add,sum_add_distrib]
      congr 1
      · simp only [← Matrix.mul_smul,← Matrix.mul_sum]
        rfl
      · simp only [← Matrix.smul_mul,← Matrix.sum_mul]
        rfl
    _ = _ := by
      rw [dotProduct_comm,two_mul,dotProduct]
      simp only [obs_pair,smul_add,smul_smul,add_smul,sum_add_distrib,sum_smul]

theorem obs_unit {u : Point} (hu : u ⬝ᵥ u = 1) : obs u * obs u = 1 := by
  rw [obs_sq,show (∑ i, u i^2) = 1 by simpa only [sq,dotProduct] using hu,one_smul]

def mirror (u v : Point) := (2*(u ⬝ᵥ v)) • u - v

theorem mirror_obs {u : Point} (hu : u ⬝ᵥ u = 1) (v : Point) :
    obs u * obs v * (obs u)ᴴ = obs (mirror u v) := by
  rw [obs_herm,eq_sub_iff_add_eq.mpr (obs_inner u v),Matrix.sub_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_assoc,obs_unit hu,Matrix.mul_one,mirror,obs_sub,obs_smul]

theorem mirror_dot {u : Point} (hu : u ⬝ᵥ u = 1) (v w : Point) :
    mirror u v ⬝ᵥ mirror u w = v ⬝ᵥ w := by
  simp only [mirror,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hu,dotProduct_comm v u]
  ring

theorem align {v w : Point} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hne : v ≠ w) :
    ∃ u : Point, u ⬝ᵥ u = 1 ∧ mirror u v = -w ∧
      ∀ z, v ⬝ᵥ z = 0 → w ⬝ᵥ z = 0 → mirror u z = -z := by
  let q := v-w
  have hq : 0 < q ⬝ᵥ q := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (q i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hne)))
  let b := (Real.sqrt (q ⬝ᵥ q))⁻¹
  have hb : b*(b*(q ⬝ᵥ q)) = 1 := by
    rw [← mul_assoc,← sq]
    unfold b
    rw [inv_pow,Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']
  have hd : q ⬝ᵥ q = 2*(q ⬝ᵥ v) := by
    simp only [q,dotProduct_sub,sub_dotProduct,hv,hw,dotProduct_comm w v]
    ring
  refine ⟨b • q,by simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul] using hb,?_,?_⟩
  · have e : 2*(b*(q ⬝ᵥ v))*b = 1 := by rw [hd] at hb; linarith
    rw [mirror,smul_dotProduct,smul_eq_mul,smul_smul,e,one_smul]
    exact sub_right_comm v w v |>.trans (by simp)
  · intro z hz hz'
    simp only [mirror,q,smul_dotProduct,sub_dotProduct,hz,hz',sub_self,smul_zero,mul_zero,
      zero_smul,zero_sub]

theorem realize (p : Frame) (hp : Ortho p) :
    ∃ (U : Mat Lab) (q : Frame), U * Uᴴ = 1 ∧
      (∀ i, U * active 0 i * Uᴴ = obs (q i)) ∧ (∀ i, q i = p i ∨ q i = -p i) := by
  have aux (S : Finset Triple) :
      ∃ (U : Mat Lab) (q : Frame), U * Uᴴ = 1 ∧
        (∀ i, U * active 0 i * Uᴴ = obs (q i)) ∧ Ortho q ∧
        (∀ i ∈ S, q i = p i ∨ q i = -p i) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1,fun i => coord (axis 0 i),by simp,?_,?_,by simp⟩
      · simp [coord_obs,active]
      · have hi : Function.Injective (axis 0) := by unfold Function.Injective; decide +kernel
        intro i j
        simp only [coord_dot,hi.eq_iff]
    | @insert i S hi ih =>
      obtain ⟨U,q,hU,hq,orth,done⟩ := ih
      by_cases e : q i = p i
      · refine ⟨U,q,hU,hq,orth,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|h
        · exact Or.inl e
        exact done _ h
      obtain ⟨u,hu,matchi,rev⟩ := align (by simpa using orth i i) (by simpa using hp i i) e
      refine ⟨obs u * U,fun j => mirror u (q j),?_,fun j => ?_,fun j l => ?_,fun j hj => ?_⟩
      · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hU,Matrix.one_mul,
          obs_herm,obs_unit hu]
      · simp only [conjTranspose_mul,← mirror_obs hu,← hq,Matrix.mul_assoc]
      · exact (mirror_dot hu _ _).trans (orth j l)
      · rcases mem_insert.mp hj with rfl|h
        · exact Or.inr matchi
        have hij : i ≠ j := fun e => hi (e.symm ▸ h)
        have hz : p i ⬝ᵥ q j = 0 := by
          rcases done j h with ee|ee <;> simp [ee,hp i j,hij]
        dsimp only
        rw [rev _ (by rw [orth,if_neg hij]) hz]
        rcases done j h with ee|ee <;> simp [ee]
  obtain ⟨U,q,hu,hq,_,h⟩ := aux univ
  exact ⟨U,q,hu,hq,fun i => h i (mem_univ _)⟩

end Werner.Spin.Detector
