module

public import Solution.Matching.SignGame
public import Solution.Matching.SpinPort
public import Solution.SpinQIT
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A finite-power Bell obstruction for the PPT spin family

The proof uses only ordinary two-party finite experiments. It rules
out every local model at all powers above the stated threshold. It
does not reach the candidate at 21/100 or decide LocEqSep.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix BigOperators Kronecker ComplexOrder

namespace Werner.Spin.Detector
open Werner.Merge (localPowersOn)

private theorem score_mean (t : ℝ) :
    (Spin.score * state t).trace = (5*t:ℝ) := by
  rw [trace_mul_comm,state,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    trace_smul,trace_add,score_trace,trace_smul,square_trace]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_one]
  ring

theorem spin_mean (t : ℝ) :
    (∑ c, Exclusion.value (state t) (observable c) (observable c)) =
      (↑(1 + 243/80*t:ℝ) : ℂ) := by
  have pair_mean :
      (∑ i, Exclusion.value (state t) (G i) (G i)) = (5*t:ℝ) := by
    rw [← score_mean]
    simp only [Spin.score,Spin.pair,Matrix.sum_mul,trace_sum,Exclusion.value]
  rw [Fintype.sum_option,observable,Exclusion.value_one _ (normalized _)]
  have e (i : Axis) : Exclusion.value (state t) (observable (some i)) (observable (some i)) =
      (↑((3*gain/5)^2:ℝ):ℂ) * Exclusion.value (state t) (G i) (G i) := by
    simp only [observable,Exclusion.value,smul_kronecker,kronecker_smul,Matrix.smul_mul,
      trace_smul,Complex.real_smul,Complex.ofReal_mul,sq,mul_assoc]
  simp only [e,← Finset.mul_sum,pair_mean]
  rw [div_pow,mul_pow,gain_sq]
  push_cast
  ring

def threshold : ℝ := 385088920 / 1162261467

/-- Every state of the spin family above the threshold violates an
ordinary Bell inequality on some finite number of copies. -/
theorem nonlocal {t : ℝ} (h : threshold < t) {ρ : MState Joint} (eq : ρ.m = state t) :
    ¬ localPowersOn ρ := by
  obtain ⟨U,D,hu,hport,hD⟩ := spin_port
  have hv := spin_mean t
  rw [← eq] at hv
  exact witness_nonlocal (by norm_num) hu hport hD hv (by unfold threshold at h; linarith)

theorem ceiling {t : ℝ} {ρ : MState Joint} (eq : ρ.m = state t)
    (loc : localPowersOn ρ) : t ≤ 385088920 / 1162261467 :=
  le_of_not_gt fun h => nonlocal h eq loc

theorem full_rank {t : ℝ} (ht : 0 ≤ t) (hu : t < 1/3) : (state t).rank = 16 := by
  have e : (1:Mat Joint) + t • Spin.score =
      (1-3*t) • (1:Mat Joint) + t • (1+1+1+Spin.score) := by
    ext i j : 1
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have h : (state t).PosDef := by
    rw [state,e]
    exact ((Matrix.PosDef.one.smul (show 0 < 1-3*t by linarith)).add_posSemidef
      (Spin.lower.smul ht)).smul (by norm_num : (0:ℝ) < 1/16)
  rw [rank_of_isUnit _ h.isUnit]
  norm_num [Joint,Lab,Bit]

def exampleState : MState Joint := MState.ofMatrix (state (83/250))
  (positive (by norm_num) (by norm_num)) (normalized _)

theorem example_matrix : exampleState.m = state (83/250) := MState.matrix_ofMatrix _ _ _

/-- A full-rank PPT example, with no unproved assumptions. -/
theorem example_ppt_nonlocal :
    exampleState.m.rank = 16 ∧ (pt exampleState.m).PosSemidef ∧
    ¬ QIT.IsSeparable.{0,0,0} exampleState ∧ ¬ localPowersOn exampleState := by
  refine ⟨?_,?_,?_,nonlocal (by norm_num [threshold]) example_matrix⟩
  · rw [example_matrix]
    exact full_rank (by norm_num) (by norm_num)
  · rw [example_matrix]
    exact ppt (by norm_num) (by norm_num)
  · rw [separable_iff_matrices,example_matrix]
    exact entangled (by norm_num)

end Werner.Spin.Detector
