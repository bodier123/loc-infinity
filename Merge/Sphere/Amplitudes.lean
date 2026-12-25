module

public import Merge.Sphere.Compare
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
/-! A qubit with Bloch coordinates p. Each amplitude is repeated on
three basis vectors, so its squared modulus includes a factor of 1/3. -/

noncomputable section
open Real
open scoped ComplexConjugate
namespace Werner.Merge.Sphere

def north (v : V ℝ) : ℂ := ↑(√((1+v.z)/6))
def crossTerm (v : V ℝ) : ℂ := ((v.x:ℂ)+v.y*Complex.I)/6
def south (v : V ℝ) : ℂ :=
  if north v = 0 then ↑(√(1/3:ℝ)) else crossTerm v / north v

private theorem nn {v : V ℝ} (h : UnitV v) : 0 ≤ (1+v.z)/6 := by
  simp only [UnitV,V.dot] at h
  nlinarith [sq_nonneg v.x, sq_nonneg v.y]

theorem north_sq {v : V ℝ} (h : UnitV v) :
    north v * conj (north v) = (1+v.z)/6 := by
  unfold north
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (nn h)]
  push_cast; rfl

private theorem pole {v : V ℝ} (h : UnitV v) (e : north v = 0) :
    v.z = -1 ∧ v.x = 0 ∧ v.y = 0 := by
  have p := north_sq h
  rw [e,zero_mul] at p
  have z : v.z = -1 := by
    have t : (0:ℝ) = (1+v.z)/6 := by exact_mod_cast p
    linarith
  simp only [UnitV,V.dot,z] at h
  exact ⟨z,by nlinarith [sq_nonneg v.y],by nlinarith [sq_nonneg v.x]⟩

theorem mixed {v : V ℝ} (h : UnitV v) :
    south v * conj (north v) = crossTerm v := by
  unfold south
  split
  next e =>
    obtain ⟨_,p,q⟩ := pole h e
    simp [crossTerm,e,p,q]
  next e =>
    rw [show conj (north v) = north v from Complex.conj_ofReal _,div_mul_cancel₀ _ e]

theorem south_sq {v : V ℝ} (h : UnitV v) :
    south v * conj (south v) = (1-v.z)/6 := by
  by_cases e : north v = 0
  · rw [south, if_pos e, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num), (pole h e).1]
    norm_num
  apply mul_right_cancel₀ (mul_ne_zero e (show conj (north v) ≠ 0 by simpa))
  have m := congrArg (starRingEnd ℂ) (mixed h)
  simp only [map_mul,starRingEnd_self_apply] at m
  have u : crossTerm v * conj (crossTerm v) = ((1-v.z)/6)*((1+v.z)/6) := by
    simp only [UnitV,V.dot] at h
    apply Complex.ext <;> norm_num [crossTerm,map_ofNat,Complex.mul_re,Complex.mul_im] <;> linarith
  calc
    _ = (south v * conj (north v)) * (conj (south v)*north v) := by ring
    _ = _ := by rw [mixed h,m,u,north_sq h]

end Werner.Merge.Sphere
