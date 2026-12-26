module

public import Solution.SpinRates

/-!
# The moment experiment on the spin state

The tested coordinates are expectations of Bob's spin words with Alice's
outcome indicator. This calculation allows Alice a fully joint effect.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate BigOperators Matrix Kronecker
namespace Werner.Spin.Limit
open Exclusion (box box_mul copies)

variable {H K : Type} [Fintype K]

def pull (B : Mat K) : Mat (H × K) →ₗ[ℝ] Mat H where
  toFun T i k := ∑ j, ∑ l, B j l * T (i,l) (k,j)
  map_add' T U := by
    ext i k : 1
    simp only [Matrix.add_apply,mul_add,sum_add_distrib]
    rfl
  map_smul' c T := by
    ext i k : 1
    simp only [RingHom.id_apply,Matrix.smul_apply,Complex.real_smul,
      mul_left_comm _ (c:ℂ),← Finset.mul_sum]
    rfl

theorem pull_entry (B : Mat K) (T : Mat (H × K)) (i k : H) :
    pull B T i k = ∑ j, ∑ l, B j l * T (i,l) (k,j) := rfl

theorem pull_eval [Fintype H] (A : Mat H) (B : Mat K) (T : Mat (H × K)) :
    ((A ⊗ₖ B) * T).trace = (A * pull B T).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    pull_entry,Finset.mul_sum,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pull_tensor (B : Mat K) (A : Mat H) (D : Mat K) :
    pull B (A ⊗ₖ D) = (B*D).trace • A := by
  ext i k : 1
  simp only [pull_entry,trace,diag_apply,Matrix.mul_apply,
    kronecker_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pull_spin (d : Axis) (x : Letter) (t : ℝ) :
    pull (letter d x) (state t) = (scalar t x / 4) • letter d x := by
  have ei : (1 : Mat Joint) = (1:Mat Lab) ⊗ₖ (1:Mat Lab) := one_kronecker_one.symm
  rw [state,map_smul,map_add,map_smul,ei,pull_tensor,Matrix.mul_one,score,map_sum]
  simp only [Spin.pair,pull_tensor]
  cases x with
  | none =>
    simp only [letter,scalar,Matrix.one_mul,traceless,zero_smul,sum_const_zero,smul_zero,
      add_zero,trace_one,Lab,Bit]
    ext i j : 1
    simp [Matrix.smul_apply,Complex.real_smul]
    ring
  | some i =>
    simp only [letter,scalar,active,traceless,zero_smul,zero_add,orthogonal,ite_smul,
      sum_ite_eq,mem_univ,if_true]
    ext i j : 1
    simp [Matrix.smul_apply,Complex.real_smul]
    ring

variable {I : Type} [Fintype I] [DecidableEq I]

theorem pull_copies (B : I → Mat Lab) (T : Mat Joint) :
    pull (box B) (copies I T) = box (fun i => pull (B i) T) := by
  ext i k : 1
  simp only [pull_entry,box,copies,← prod_mul_distrib,Fintype.prod_sum]

theorem pull_word (d : Directions I) (x : Word I) (t : ℝ) :
    pull (word d x) (copies I (state t)) =
      (level t x / 4^Fintype.card I) • word d x := by
  rw [word,pull_copies]
  simp only [pull_spin]
  ext i j : 1
  simp only [box,Matrix.smul_apply,Complex.real_smul,prod_mul_distrib,← Complex.ofReal_prod,
    prod_div_distrib,level,prod_const,card_univ]

theorem spin_trace (d : Directions I) (x : Word I) (t : ℝ) (A : Mat (Reg I)) :
    ((A ⊗ₖ word d x) * copies I (state t)).trace.re =
      level t x / 4^Fintype.card I * (A * word d x).trace.re := by
  rw [pull_eval,pull_word,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem hidden_trace {Q : I → Mat Lab} (hp : ∀ i, (Q i).PosSemidef)
    (ht : ∀ i, (Q i).trace = 1) (d : Directions I) (x : Word I) :
    (box Q * word d x).trace.re = monomial (fun i => vec (Q i)) d x := by
  have e (i : I) (l : Letter) : (Q i * letter (d i) l).trace = (coord (vec (Q i)) (d i) l : ℂ) := by
    cases l with
    | none => simp [letter,coord,ht]
    | some j =>
      exact (trace_real (hp i).isHermitian.eq (herm (axis (d i) j))).symm
  rw [word,box_mul,tr_box]
  simp only [e,← Complex.ofReal_prod,Complex.ofReal_re,monomial]

end Werner.Spin.Limit
