module

public import Solution.SpinKernel

/-!
# Real Gram matrices in a density matrix inner product
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate Matrix
namespace Werner.Spin.Energy

variable {H X : Type} [Fintype H] [Fintype X] {R : Mat H}

def gram (R : Mat H) (M : X → Mat H) : Mat X :=
  fun i j => (R * ((M i)ᴴ * M j)).trace

theorem gram_pos [DecidableEq H] (h : R.PosSemidef) (M : X → Mat H) :
    (gram R M).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    intro i j
    simp only [gram,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      h.isHermitian.eq]
    rw [trace_mul_comm]
  intro v
  let A := ∑ i, v i • M i
  have p := (h.mul_mul_conjTranspose_same A).trace_nonneg
  rw [trace_mul_comm,← Matrix.mul_assoc,trace_mul_comm] at p
  convert! p using 1
  simp only [A,gram,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,Matrix.conjTranspose_sum,
    conjTranspose_smul,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def avg (R : Mat H) (M : X → Mat H) (i : X) : ℝ := (R * M i).trace.re

omit [Fintype X] in
theorem avg_entry {M : X → Mat H} (h : R.PosSemidef) (hm : ∀ i, (M i)ᴴ = M i) (i : X) :
    (avg R M i : ℂ) = (R * M i).trace := trace_real h.isHermitian.eq (hm i)

theorem gram_lower [DecidableEq H] {M : X → Mat H} (h : R.PosSemidef) (e : R.trace = 1)
    (hm : ∀ i, (M i)ᴴ = M i) : (gram R M - ray (avg R M)).PosSemidef := by
  have p := gram_pos h (fun i => M i - avg R M i • (1:Mat H))
  convert! p using 1
  ext i j : 1
  simp only [gram,ray,Matrix.sub_apply,conjTranspose_sub,conjTranspose_smul,hm,star_trivial,
    conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,trace_sub,trace_smul,Complex.real_smul,e,avg_entry h hm]
  ring

def symm (A : Mat X) := (1/2:ℝ) • (A + Aᵀ)

omit [Fintype X] in
theorem symm_apply (A : Mat X) (i j : X) : symm A i j = (A i j + A j i)/2 := by
  simp only [symm,Matrix.smul_apply,Complex.real_smul,Matrix.add_apply,transpose_apply,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

omit [Fintype X] in
theorem symm_pos {A : Mat X} (h : A.PosSemidef) : (symm A).PosSemidef :=
  (h.add h.transpose).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem symm_lower [DecidableEq H] {M : X → Mat H} (h : R.PosSemidef) (e : R.trace = 1)
    (hm : ∀ i, (M i)ᴴ = M i) : (symm (gram R M) - ray (avg R M)).PosSemidef := by
  convert! symm_pos (gram_lower h e hm) using 1
  ext i j : 1
  simp only [symm_apply,Matrix.sub_apply,ray]
  ring

theorem test_nonneg {M : Mat X} (hm : M.PosSemidef) (v : X → ℝ) :
    0 ≤ (∑ i, ∑ j, (v i:ℂ) * M i j * v j).re := by
  have h := (Complex.nonneg_iff.mp (hm.dotProduct_mulVec_nonneg (fun i => (v i:ℂ)))).1
  simpa only [dotProduct,mulVec,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    Finset.mul_sum,mul_assoc] using h

def test (M : Mat X) (v : X → ℝ) := (∑ i, ∑ j, (v i:ℂ) * M i j * v j).re

theorem test_mono {A B : Mat X} (p : (A-B).PosSemidef) (v : X → ℝ) :
    test B v ≤ test A v := by
  have h := test_nonneg p v
  rw [← sub_nonneg]
  simpa only [test,Matrix.sub_apply,mul_sub,sub_mul,sum_sub_distrib,Complex.sub_re] using h

theorem test_hadamard {A B C : Mat X} (p : (A-B).PosSemidef) (q : C.PosSemidef) (v : X → ℝ) :
    test (B ⊙ C) v ≤ test (A ⊙ C) v := by
  apply test_mono
  convert! p.hadamard q using 1
  ext i j : 1
  simp [sub_mul]

theorem test_square (w v : X → ℝ) :
    test (ray w ⊙ ray v) v = (∑ i, w i * v i ^ 2)^2 := by
  have e : (∑ i, ∑ j, (v i:ℂ) * (ray w ⊙ ray v) i j * v j) =
      ((∑ i, w i * v i ^ 2 : ℝ) ^ 2 : ℝ) := by
    rw [sq,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hadamard_apply,ray,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [test,e,Complex.ofReal_re]

end Werner.Spin.Energy
