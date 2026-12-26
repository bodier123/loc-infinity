module

public import Merge.Slices

@[expose] public section
/-! Both translated phases have the same radius. Averaging their projectors
cancels the two off-diagonal terms. -/
noncomputable section
open QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator QIT.MatrixL2
namespace Werner.Alignment.Area
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem mean_rays (z x : Space ι) (t : ℝ) (b : ℂ) :
    (1/2:ℝ) • ray (t • z + b • x).ofLp + (1/2:ℝ) • ray (t • z - b • x).ofLp =
      t^2 • ray z.ofLp + ‖b‖^2 • ray x.ofLp := by
  ext i j : 1
  simp [ray,Matrix.vecMulVec,Complex.real_smul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

def phase (t r k : ℝ) : ℂ := t * Real.sqrt r + Complex.I * k

theorem phase_norm (t r k : ℝ) (hr : 0 ≤ r) : ‖phase t r k‖^2 = t^2*r + k^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [phase,← sq,mul_pow,Real.sq_sqrt hr]

theorem phase_join {x : Space ι} (y : Tail x) (t r k : ℝ) (u : Circle) :
    (phase t r k * u) • x + ((t • y : Tail x) : Space ι) =
      t • ((Real.sqrt r * (u:ℂ)) • x + (y : Space ι)) + (Complex.I * k * u) • x := by
  change _ + t • (y : Space ι) = _
  rw [phase,add_mul,add_smul,smul_add,add_right_comm,mul_assoc, mul_smul]
  rfl

theorem phase_diff {x : Space ι} (y : Tail x) (t r k : ℝ) (u : Circle) :
    (phase t r (-k) * u) • x + ((t • y : Tail x) : Space ι) =
      t • ((Real.sqrt r * (u:ℂ)) • x + (y : Space ι)) - (Complex.I * k * u) • x := by
  rw [phase_join,Complex.ofReal_neg,mul_neg,neg_mul,neg_smul,sub_eq_add_neg]

end Werner.Alignment.Area
