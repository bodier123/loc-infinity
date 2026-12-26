module

public import Solution.SpinProbe
public import Solution.SpinTensor

/-!
# Compressing to three spin directions

Use five cyclic choices. The two omitted directions give a commuting
spectator observable whose two eigenspaces both have dimension two.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate BigOperators Matrix
namespace Werner.Spin.Limit

abbrev Triple := Fin 3
abbrev Letter := Option Triple

def axis (d : Axis) (i : Triple) := d + i.castLE (by decide : 3 ≤ 5)

private theorem distinct : ∀ d : Axis, d + 3 ≠ d + 4 ∧
    (∀ i, axis d i ≠ d + 3 ∧ axis d i ≠ d + 4) ∧ Function.Injective (axis d) := by
  unfold Function.Injective
  decide +kernel

def spectator (d : Axis) := Complex.I • (G (d+3) * G (d+4))

theorem spectator_adj (d : Axis) : (spectator d)ᴴ = spectator d := by
  rw [spectator,conjTranspose_smul,conjTranspose_mul,herm,herm,
    anticomm (Ne.symm (distinct d).1)]
  simp

theorem spectator_sq (d : Axis) : spectator d * spectator d = 1 := by
  rw [spectator,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    Matrix.mul_assoc,← Matrix.mul_assoc (G (d+4)),anticomm (Ne.symm (distinct d).1),
    Matrix.neg_mul,Matrix.mul_assoc,invol,Matrix.mul_one,Matrix.mul_neg,invol]
  simp

theorem spectator_trace (d : Axis) : (spectator d).trace = 0 := by
  rw [spectator,trace_smul,orthogonal,if_neg (distinct d).1,smul_zero]

def active (d : Axis) (i : Triple) := G (axis d i)

theorem active_comm (d : Axis) (i : Triple) :
    active d i * spectator d = spectator d * active d i := by
  obtain ⟨h,k⟩ := (distinct d).2.1 i
  rw [spectator,active,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,anticomm h,
    Matrix.neg_mul,Matrix.mul_assoc,anticomm k,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

def signedSpectator (d : Axis) (b : Bool) := eps b • spectator d
def cut (d : Axis) (b : Bool) : Mat Lab := (1/2:ℝ) • (1 + signedSpectator d b)

theorem cut_adj (d : Axis) (b : Bool) : (cut d b)ᴴ = cut d b := by
  simp [cut,signedSpectator,spectator_adj]

theorem cut_idem (d : Axis) (b : Bool) : cut d b * cut d b = cut d b := by
  have e : signedSpectator d b * signedSpectator d b = 1 := by
    simp only [signedSpectator,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq (eps b),eps_sq,
      one_smul,spectator_sq]
  simp only [cut,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,e,
    Matrix.one_mul,Matrix.mul_one]
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem cut_trace (d : Axis) (b : Bool) : (cut d b).trace = 2 := by
  simp [cut,signedSpectator,spectator_trace,trace_one,Lab,Bit,Complex.real_smul]
  norm_num

theorem cut_sum (d : Axis) : (∑ b, cut d b) = 1 := by
  simp only [Fintype.sum_bool,cut,signedSpectator]
  ext i j : 1
  simp [Matrix.smul_apply,eps,Complex.real_smul]
  ring

theorem cut_comm (d : Axis) (b : Bool) (i : Triple) :
    active d i * cut d b = cut d b * active d i := by
  simp only [cut,signedSpectator,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,active_comm]

theorem active_anti (d : Axis) {i j : Triple} (h : i ≠ j) :
    active d i * active d j = -(active d j * active d i) :=
  anticomm ((distinct d).2.2.ne h)

private theorem vanish {z : ℂ} (h : z = -z) : z = 0 := by
  have e : 2 * z = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

theorem cut_active_trace (d : Axis) (b : Bool) (i : Triple) :
    (cut d b * active d i).trace = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  have h : (cut d b * active d i).trace = -(cut d b * active d i).trace := by
    have e : active d j * active d j = 1 := invol _
    conv =>
      lhs
      rw [← Matrix.one_mul (cut d b * active d i),← e,Matrix.mul_assoc,trace_mul_comm,
        ← Matrix.mul_assoc,cut_comm,Matrix.mul_assoc (cut d b) (active d j) (active d i),active_anti d hj,
        Matrix.mul_neg,Matrix.neg_mul,trace_neg,Matrix.mul_assoc,Matrix.mul_assoc,e,
        Matrix.mul_one]
  exact vanish h

def letter (d : Axis) : Letter → Mat Lab
  | none => 1
  | some i => active d i

theorem letter_comm (d : Axis) (b : Bool) (x : Letter) :
    letter d x * cut d b = cut d b * letter d x := by
  cases x <;> simp [letter,cut_comm]

theorem letter_sq (d : Axis) (x : Letter) : letter d x * letter d x = 1 := by
  cases x <;> simp [letter,active,invol]

theorem letter_adj (d : Axis) (x : Letter) : (letter d x)ᴴ = letter d x := by
  cases x <;> simp [letter,active,herm]


def slice (d : Axis) (b : Bool) (x : Letter) := cut d b * letter d x * cut d b

theorem slice_eq (d : Axis) (b : Bool) (x : Letter) :
    slice d b x = cut d b * letter d x := by
  rw [slice,Matrix.mul_assoc,letter_comm,← Matrix.mul_assoc,cut_idem]

theorem slice_pair (d : Axis) (b : Bool) (x y : Letter) :
    (slice d b x * slice d b y).trace = if x = y then 2 else 0 := by
  rw [slice_eq,slice_eq,← Matrix.mul_assoc]
  change (slice d b x * letter d y).trace = _
  rw [slice_eq,Matrix.mul_assoc]
  split
  next h => subst y; rw [letter_sq,Matrix.mul_one,cut_trace]
  next h =>
    cases x with
    | none =>
      cases y with
      | none => exact (h rfl).elim
      | some j => simp [letter,cut_active_trace]
    | some i =>
      cases y with
      | none => simp [letter,cut_active_trace]
      | some j =>
        apply vanish
        conv =>
          lhs
          rw [letter,letter,active_anti d (show i ≠ j from fun e => h (congrArg some e)),
            Matrix.mul_neg,trace_neg,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,cut_comm,
            Matrix.mul_assoc]
        rfl

variable {I : Type} [Fintype I] [DecidableEq I]
open Exclusion (box box_mul box_one)

abbrev Directions (I : Type) := I → Axis
abbrev Word (I : Type) := I → Letter

def sector (d : Directions I) (a : Signs I) := box (fun i => cut (d i) (a i))
def word (d : Directions I) (x : Word I) := box (fun i => letter (d i) (x i))
def block (d : Directions I) (a : Signs I) (x : Word I) :=
  sector d a * word d x * sector d a

omit [DecidableEq I] in
theorem sector_adj (d : Directions I) (a : Signs I) : (sector d a)ᴴ = sector d a :=
  adj_box _ fun _ => cut_adj _ _

theorem sector_idem (d : Directions I) (a : Signs I) : sector d a * sector d a = sector d a := by
  simp only [sector,box_mul,cut_idem]

theorem sector_total (d : Directions I) : (∑ a, sector d a) = 1 := by
  have e : (∑ a, sector d a) = box (fun i => ∑ b, cut (d i) b) := by
    ext j k : 1
    simp only [sector,box,Matrix.sum_apply,Fintype.prod_sum]
  rw [e]
  simp only [cut_sum,box_one]

omit [DecidableEq I] in
theorem word_adj (d : Directions I) (x : Word I) : (word d x)ᴴ = word d x :=
  adj_box _ fun _ => letter_adj _ _

theorem block_adj (d : Directions I) (a : Signs I) (x : Word I) :
    (block d a x)ᴴ = block d a x := by
  simp only [block,conjTranspose_mul,sector_adj,word_adj,Matrix.mul_assoc]

theorem block_pair (d : Directions I) (a : Signs I) (x y : Word I) :
    (block d a x * block d a y).trace = if x = y then 2 ^ Fintype.card I else 0 := by
  have e (w : Word I) : block d a w = box (fun i => slice (d i) (a i) (w i)) := by
    simp only [block,sector,word,box_mul,slice]
  rw [e,e,box_mul,tr_box]
  simp only [slice_pair]
  split
  next h => subst y; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)


def pencil (d : Directions I) (a : Signs I) (w : Word I → ℝ) :=
  ∑ x, w x • block d a x

theorem pencil_adj (d : Directions I) (a : Signs I) (w : Word I → ℝ) :
    (pencil d a w)ᴴ = pencil d a w := by
  simp [pencil,conjTranspose_sum,block_adj]

theorem pencil_sq (d : Directions I) (a : Signs I) (w : Word I → ℝ) :
    (pencil d a w * pencil d a w).trace.re = 2^Fintype.card I * ∑ x, w x ^ 2 := by
  simp only [pencil,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,
    trace_smul,block_pair,Complex.re_sum,Complex.real_smul]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e (k : ℕ) : ((2:ℂ)^k).re = (2:ℝ)^k := by
    simpa using Complex.ofReal_re ((2:ℝ)^k)
  simp [mul_ite,e]
  ring

end Werner.Spin.Limit
