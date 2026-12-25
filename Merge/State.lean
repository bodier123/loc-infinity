module

public import Werner.Targets
public import Dichotomy.Matrix

/-! The eight-dimensional instance of the conjecture, on the actual matrix
in Werner.Quantum. Separability means convex combinations of products of
local density matrices. All tensor powers use the same word order as born. -/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Merge

abbrev Pair := Letter × Letter
abbrev State := Matrix Pair Pair ℂ
abbrev Single := Matrix Letter Letter ℂ
def density {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) : Prop :=
  R.PosSemidef ∧ R.trace = 1

def product (R S : Single) : State :=
  fun u v => R u.1 v.1 * S u.2 v.2

def separable (ρ : State) : Prop :=
  ρ ∈ convexHull ℝ {ρ | ∃ R S, density R ∧ density S ∧ ρ = product R S}

def paired {n : ℕ} (ρ : State) (M B : Op n) : ℝ :=
  (∑ i, ∑ k, ∑ j, ∑ l, M i k * B j l *
    ∏ s, ρ (k s,l s) (i s,j s)).re

def localPowers (ρ : State) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : X → POVM n A) (D : Y → POVM n B),
    IsLocal (fun c : Cells X Y A B =>
      paired ρ ((M c.1).op c.2.1) ((D c.2.2.1).op c.2.2.2))

def LocEqSep8 : Prop := ∀ ρ : State, density ρ → (localPowers ρ ↔ separable ρ)

def flipOp : State := fun i j => if i = j.swap then 1 else 0
def family (t : ℝ) : State :=
  ((8+t)/504 : ℝ) • (1 : State) - ((1+8*t)/504 : ℝ) • flipOp
def candidate : State := fun i j => W i.1 i.2 j.1 j.2

theorem candidate_eq : candidate = family (1/181) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [candidate, W, unitEntry, family, sub_apply, smul_apply, Complex.real_smul,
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

theorem psd_scale {ι : Type} [Fintype ι] {T : Matrix ι ι ℂ} (h : T.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (r • T).PosSemidef := by
  refine ⟨?_,?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,h.1.eq]
  intro x
  rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hr, rfl⟩) (h.2 x)

theorem family_pos {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1) : (family t).PosSemidef := by
  have p := psd_scale (Matrix.PosSemidef.one (n:=Pair) (R:=ℂ))
    (show 0 ≤ (7-7*t)/504 by linarith)
  have q := psd_scale (posSemidef_conjTranspose_mul_self (1 - flipOp))
    (show 0 ≤ (1+8*t)/1008 by positivity)
  rw [conjTranspose_sub, conjTranspose_one, flip_self, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,flip_square] at q
  convert p.add q using 1
  ext i j : 1
  simp only [family,sub_apply,smul_apply,add_apply,Complex.real_smul,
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
    swapMean (product R S) = Dichotomy.Mat.pay R S := by
  change ((product R S * flipOp).trace).re = (R*S).trace.re
  simp [Matrix.trace, Fintype.sum_prod_type, Matrix.mul_apply,flipOp,
    product,mul_ite]

theorem swap_nonneg {ρ : State} (hs : separable ρ) : 0 ≤ swapMean ρ := by
  have c : Convex ℝ {T : State | 0 ≤ swapMean T} :=
    convex_halfSpace_ge swapMean.isLinear 0
  refine convexHull_min ?_ c hs
  rintro _ ⟨R,S,hR,hS,rfl⟩
  change 0 ≤ swapMean (product R S)
  rw [product_swap]
  exact Dichotomy.Mat.pay_pos hR.1 hS.1

theorem entangled_family {t : ℝ} (h : 0 < t) : ¬ separable (family t) := by
  intro hs
  have m := swap_nonneg hs
  rw [swap_family] at m
  linarith

theorem witness : density candidate ∧ swapMean candidate = -1/181 ∧ ¬ separable candidate := by
  rw [candidate_eq]
  exact ⟨⟨family_pos (by norm_num) (by norm_num),family_trace _⟩,
    (swap_family _).trans (by ring), entangled_family (by norm_num)⟩

theorem refute_of_powers (h : AllPowers) : ¬ LocEqSep8 := by
  intro eq
  exact witness.2.2 ((eq candidate witness.1).mp (powers_iff.mpr h))

theorem refute_of_parameter {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (loc : localPowers (family t)) : ¬ LocEqSep8 := by
  intro eq
  exact entangled_family ht ((eq _ ⟨family_pos ht.le hu,family_trace _⟩).mp loc)

end Werner.Merge
