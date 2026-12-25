module

public import Merge.Dial

@[expose] public section
/-! Pair each word with the word obtained by flipping the low bit at
every position. We keep both orders of each pair and all twelve phases.
The factor 1/24 pays for both conventions and normalizes the POVM. -/
noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending.Wheel
open Probe (dyad dyad_eval)
variable {n : ℕ}

def step (a : Letter) : Letter := if a.val%2=0 then a+1 else a-1
theorem step_step : ∀ a, step (step a) = a := by decide
theorem step_ne : ∀ a, step a ≠ a := by decide
theorem same_split : ∀ a i, (cut a (step i) = cut a i) ↔ (cut a 1 = cut a 0) := by
  decide +kernel

def other (x : Word n) : Word n := fun i => step (x i)
def flipWords (n : ℕ) : Equiv.Perm (Word n) :=
  ⟨other,other,fun _ => funext fun _ => step_step _,fun _ => funext fun _ => step_step _⟩

abbrev Label (n : ℕ) := Word n × Dial

def off (x y : Word n) (u : ℂ) : Op n := u • dyad x y
def piece (x y : Word n) (u : ℂ) : Op n := (1/24:ℝ) •
  (dyad x x + dyad y y + off x y u + off y x (conj u))

theorem positive (x y : Word n) (d : Dial) : (piece x y (tick d)).PosSemidef := by
  let v : Matrix (Word n) Unit ℂ := Matrix.of fun i _ =>
    (if i=x then 1 else 0) + (if i=y then conj (tick d) else 0)
  have e : piece x y (tick d) = (1/24:ℝ) • (v * vᴴ) := by
    unfold piece
    congr 1
    ext i j
    simp only [off,dyad,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Complex.star_def,Fintype.sum_unique,v,Matrix.of_apply,map_add,
      map_one,map_zero,starRingEnd_self_apply]
    have h := unit_tick d
    split_ifs <;> simp only [map_zero,map_one,starRingEnd_self_apply] <;>
      first | ring1 | linear_combination -h
  rw [e]
  exact Matrix.PosSemidef.smul (posSemidef_self_mul_conjTranspose _) (by norm_num)

theorem sum_piece (x y : Word n) :
    ∑ d, piece x y (tick d) = (1/2:ℝ) • (dyad x x + dyad y y) := by
  have c : Fintype.card Dial = 12 := by simp [Dial,Six.Axis]
  simp only [piece,off,← Finset.smul_sum,sum_add_distrib,← Finset.sum_smul,
    ← map_sum,zero_ticks,map_zero,zero_smul,add_zero,sum_const,card_univ,c]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply]
  simp only [Complex.real_smul,nsmul_eq_mul,smul_eq_mul]
  push_cast
  ring

theorem sum_dyad (n : ℕ) : ∑ x : Word n, dyad x x = 1 := by
  ext i j
  simp [Matrix.sum_apply,dyad,Matrix.one_apply,eq_comm]

def measure (n : ℕ) : WordPOVM n (Label n) :=
  POVM.ofMatrices (fun a => piece a.1 (other a.1) (tick a.2))
    (fun _ => positive _ _ _)
    (by
      have e : ∑ x : Word n, dyad (other x) (other x) = 1 :=
        (Equiv.sum_comp (flipWords n) (fun x => dyad x x)).trans (sum_dyad n)
      rw [Fintype.sum_prod_type]
      simp only [sum_piece,← Finset.smul_sum,sum_add_distrib,e,sum_dyad]
      rw [← two_smul ℝ (1:Op n),smul_smul]
      norm_num)

def scores (n : ℕ) : ListFn (Seeds n) (Label n) :=
  fun a => testMap n (off a.1 (other a.1) (tick a.2))

theorem allowed (n : ℕ) : scores n ∈ testSpace n (Label n) :=
  fun a _ => ⟨off a.1 (other a.1) (tick a.2),rfl⟩

theorem eval_off {Ω : Type} [TopologicalSpace Ω] (H : Site Ω n) (z : Ω)
    (x y : Word n) (u : ℂ) :
    evalC H (off x y u) z = u * tensor H y x z := by
  rw [← dyad_eval]
  simp only [evalC,off,Matrix.smul_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem score_eval (x : Word n) (d : Dial) (z : Seeds n) :
    scores n (x,d) z = (tick d * tensor (bob n) (other x) x z).re := by
  change response (bob n) (off x (other x) (tick d)) z = _
  rw [response,reC_eval,eval_off]

theorem piece_eval {Ω : Type} [TopologicalSpace Ω] (H : Site Ω n) (z : Ω)
    (x y : Word n) (u : ℂ) (r q : ℝ) (w : ℂ) (a : tensor H x x z = r)
    (b : tensor H y y z = q) (h : tensor H y x z = w) (k : tensor H x y z = conj w) :
    response H (piece x y u) z = ((r+q)/2 + (u*w).re)/12 := by
  have e : evalC H (piece x y u) z =
      ((1/24:ℝ):ℂ) * (evalC H (dyad x x) z + evalC H (dyad y y) z +
        evalC H (off x y u) z + evalC H (off y x (conj u)) z) := by
    simp only [evalC,piece,Matrix.add_apply,Matrix.smul_apply,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,Complex.real_smul,smul_eq_mul,mul_assoc,Finset.mul_sum,
      mul_add,add_mul,sum_add_distrib]
  rw [response,reC_eval,e,dyad_eval,dyad_eval,eval_off,eval_off,a,b,h,k,← map_mul]
  norm_num [Complex.mul_re]
  ring

end Werner.Merge.Lending.Wheel
