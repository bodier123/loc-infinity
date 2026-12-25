module

public import Werner.Targets
public import Werner.Physical
public import Dichotomy.Matrix

@[expose] public section
/-! The eight-dimensional instance of the conjecture, on the actual matrix
in Werner.Quantum. Separability means convex combinations of products of
local density matrices. All tensor powers use the same word order as born. -/
noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix Kronecker
namespace Werner.Merge

abbrev Pair := Letter × Letter
abbrev State := Matrix Pair Pair ℂ
abbrev Single := Matrix Letter Letter ℂ
def paired {n : ℕ} (ρ : State) (M B : Op n) : ℝ :=
  (∑ i, ∑ k, ∑ j, ∑ l, M i k * B j l *
    ∏ s, ρ (k s,l s) (i s,j s)).re

def localPowers (ρ : State) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : X → WordPOVM n A) (D : Y → WordPOVM n B),
    InLocalHull (fun c : Cells X Y A B =>
      paired ρ ((M c.2.2.1).effects c.1) ((D c.2.2.2).effects c.2.1))

def LocEqSep8 : Prop :=
  ∀ ρ : MState Pair, localPowers ρ.m ↔ QIT.IsSeparable.{0,0,0} ρ

def flipOp : State := fun i j => if i = j.swap then 1 else 0
def family (t : ℝ) : State :=
  ((8+t)/504 : ℝ) • (1 : State) - ((1+8*t)/504 : ℝ) • flipOp
def candidate : State := fun i j => W i.1 i.2 j.1 j.2

theorem candidate_eq : candidate = family (1/181) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [candidate, W, unitEntry, family, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.one_apply, flipOp, Prod.swap_prod_mk, Prod.mk.injEq, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  split_ifs <;> first | solve | ring1 | exfalso; tauto

theorem powers_iff : localPowers candidate ↔ AllPowers := by
  constructor
  · intro h n hn X Y A B _ _ _ _ _ _ M D
    exact h n hn M D
  · intro h n hn X Y A B _ _ _ _ _ _ M D
    exact h n hn M D

theorem flip_square : flipOp * flipOp = 1 := by
  ext i j : 1
  simp [Matrix.mul_apply, flipOp, Matrix.one_apply, ite_mul,mul_ite]

theorem flip_self : flipOpᴴ = flipOp := by
  ext i j : 1
  simp [flipOp, Prod.swap_eq_iff_eq_swap, eq_comm]
  have e : j = Prod.swap i ↔ i = Prod.swap j := by
    constructor <;> intro h <;> rw [h,Prod.swap_swap]
  simp only [e]

theorem family_pos {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1) : (family t).PosSemidef := by
  have p := Matrix.PosSemidef.smul (Matrix.PosSemidef.one (n:=Pair) (R:=ℂ))
    (show 0 ≤ (7-7*t)/504 by linarith)
  have q := Matrix.PosSemidef.smul (posSemidef_conjTranspose_mul_self (1 - flipOp))
    (show 0 ≤ (1+8*t)/1008 by positivity)
  rw [conjTranspose_sub, conjTranspose_one, flip_self, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,flip_square] at q
  convert p.add q using 1
  ext i j : 1
  simp only [family,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_add,Complex.ofReal_one]
  ring

theorem flip_trace : flipOp.trace = 8 := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  simp [Letter,Matrix.diag, flipOp,
    show ∀ i j : Letter, (i = j ∧ j = i) ↔ i = j from fun _ _ => ⟨And.left,fun h => ⟨h,h.symm⟩⟩]

theorem family_trace (t : ℝ) : (family t).trace = 1 := by
  rw [family,trace_sub,trace_smul,trace_smul,flip_trace,trace_one]
  simp [Pair, Letter, Complex.real_smul]
  ring

def swapMean : State →ₗ[ℝ] ℝ where
  toFun R := (R * flipOp).trace.re
  map_add' R S := by simp [Matrix.add_mul]
  map_smul' c R := by simp [Matrix.smul_mul,Complex.real_smul]

theorem swap_family (t : ℝ) : swapMean (family t) = -t := by
  change ((family t * flipOp).trace).re = -t
  rw [family,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,flip_square,
    trace_sub,trace_smul,trace_smul,flip_trace,trace_one]
  simp [Pair, Letter, Complex.real_smul]
  ring

theorem product_swap (R S : Single) :
    swapMean (R ⊗ₖ S) = Dichotomy.Mat.pay R S := by
  change (((R ⊗ₖ S) * flipOp).trace).re = (R*S).trace.re
  simp [Matrix.trace, Fintype.sum_prod_type, Matrix.mul_apply,flipOp,
    Matrix.kronecker_apply,mul_ite]

theorem swap_nonneg {ρ : MState Pair} (hs : QIT.IsSeparable.{0,0,0} ρ) :
    0 ≤ swapMean ρ.m := by
  have c : Convex ℝ {T : State | 0 ≤ swapMean T} :=
    convex_halfSpace_ge swapMean.isLinear 0
  refine convexHull_min ?_ c ((separable_iff_matrices ρ).mp hs)
  rintro _ ⟨R,S,hR,hS,rfl⟩
  change 0 ≤ swapMean (R ⊗ₖ S)
  rw [product_swap]
  exact Dichotomy.Mat.pay_pos hR.1 hS.1

theorem entangled_family {t : ℝ} (h : 0 < t) {ρ : MState Pair}
    (he : ρ.m = family t) : ¬ QIT.IsSeparable.{0,0,0} ρ := by
  intro hs
  have m := swap_nonneg hs
  rw [he,swap_family] at m
  linarith

def wernerState : MState Pair :=
  MState.ofMatrix candidate (by rw [candidate_eq]; exact family_pos (by norm_num) (by norm_num))
    (by rw [candidate_eq]; exact family_trace _)

theorem wernerState_matrix : wernerState.m = candidate := by
  rw [wernerState,MState.matrix_ofMatrix]

theorem witness : wernerState.m = candidate ∧ swapMean candidate = -1/181 ∧
    ¬ QIT.IsSeparable.{0,0,0} wernerState :=
  ⟨wernerState_matrix, by rw [candidate_eq, swap_family]; ring,
    entangled_family (t:=1/181) (by norm_num) (wernerState_matrix.trans candidate_eq)⟩

theorem refute_of_powers (h : AllPowers) : ¬ LocEqSep8 := by
  intro eq
  apply witness.2.2
  apply (eq wernerState).mp
  rw [wernerState_matrix]
  exact powers_iff.mpr h

theorem refute_of_parameter {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (loc : localPowers (family t)) : ¬ LocEqSep8 := by
  intro eq
  let ρ := MState.ofMatrix (family t) (family_pos ht.le hu) (family_trace _)
  have hm : ρ.m = family t := MState.matrix_ofMatrix _ _ _
  apply entangled_family ht hm
  apply (eq ρ).mp
  rw [hm]
  exact loc

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {n : ℕ}

/-- Equality for every menu and every outcome, with no restriction on joint POVMs. -/
theorem paired_eq_prob (ρ : MState Pair) (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (a : A) (b : B) (x : X) (y : Y) :
    paired ρ.m ((M x).effects a) ((D y).effects b) =
      (measured (onWords ρ n) M D).realTable (a,b,x,y) := by
  rw [measured_entry]
  simp only [paired, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, onWords_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem experiment_eq (M : X → WordPOVM n A) (D : Y → WordPOVM n B) :
    experiment M D = (measured (onWords wernerState n) M D).realTable := by
  funext ⟨a,b,x,y⟩
  rw [← paired_eq_prob,wernerState_matrix]
  rfl

/-- The old entrywise all-powers target in the native state and Bell APIs. -/
theorem localPowers_iff (ρ : MState Pair) :
    localPowers ρ.m ↔
      ∀ n : ℕ, 0 < n → ∀ {X Y A B : Type} [Fintype X] [Fintype Y]
        [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
        (M : X → POVM A (Word n)) (D : Y → POVM B (Word n)),
        QIT.Bell.IsLocal (measured (onWords ρ n) M D) := by
  constructor
  · intro h n hn X Y A B _ _ _ _ _ _ _ _ M D
    rw [← local_iff]
    have H := h n hn M D
    simpa only [paired_eq_prob] using H
  · intro h n hn X Y A B _ _ _ _ _ _ M D
    classical
    have H := (local_iff _).mpr (h n hn M D)
    simpa only [paired_eq_prob] using H

end Werner.Merge
