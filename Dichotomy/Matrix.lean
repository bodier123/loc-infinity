module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
/-! Concrete complex matrix inequalities for the fixed scalar bank. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder
namespace Dichotomy.Mat

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev M (ι : Type) := Matrix ι ι ℂ
def eff (A : M ι) := A.PosSemidef ∧ (1-A).PosSemidef
def tr (A : M ι) := A.trace.re
def pay (A E : M ι) := tr (A*E)

theorem tr_pos {A : M ι} (h : A.PosSemidef) : 0 ≤ tr A := by
  apply (Complex.nonneg_iff.mp (show 0 ≤ A.trace from ?_)).1
  rw [Matrix.trace]
  apply sum_nonneg
  intro i _
  have hs : star (Pi.single i (1:ℂ) : ι → ℂ) = Pi.single i (1:ℂ) := by
    funext j
    by_cases he : j=i <;> simp [Pi.single_apply,he]
  have u := h.2 (Pi.single i 1)
  rw [hs] at u
  simpa using u

theorem pay_pos {A E : M ι} (ha : A.PosSemidef) (he : E.PosSemidef) :
    0 ≤ pay A E := by
  obtain ⟨B,rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp ha
  unfold pay tr
  rw [trace_mul_comm,← Matrix.mul_assoc,trace_mul_cycle]
  exact tr_pos (he.mul_mul_conjTranspose_same B)

theorem pay_le {A E F : M ι} (ha : A.PosSemidef) (h : (F-E).PosSemidef) :
    pay A E ≤ pay A F := by
  have t := pay_pos ha h
  simp only [pay,tr,Matrix.mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at t
  exact t

omit [DecidableEq ι] in
theorem congr_pos {A E : M ι} (ha : A.PosSemidef) (he : E.PosSemidef) :
    (E*A*E).PosSemidef := by
  simpa only [he.isHermitian.eq] using ha.conjTranspose_mul_mul_same E

theorem square_le {E : M ι} (he : eff E) : (E-E*E).PosSemidef := by
  have s := (congr_pos he.2 he.1).add (congr_pos he.1 he.2)
  convert s using 1
  noncomm_ring

theorem sandwich_le {E H : M ι} (he : eff E) (hh : eff H) : (E-E*H*E).PosSemidef := by
  have s := (square_le he).add (congr_pos hh.2 he.1)
  convert s using 1
  noncomm_ring

theorem sandwich_eff {E H : M ι} (he : eff E) (hh : eff H) : eff (E*H*E) := by
  refine ⟨congr_pos hh.1 he.1,?_⟩
  convert he.2.add (sandwich_le he hh) using 1
  noncomm_ring

theorem bank {E H : M ι} (he : eff E) (hh : eff H) :
    tr (E*H*E) ≤ tr H := by
  have h : (1-E*E).PosSemidef := by
    convert he.2.add (square_le he) using 1
    noncomm_ring
  have k := pay_le hh.1 h
  unfold pay tr at k
  rw [Matrix.mul_one,← Matrix.mul_assoc,trace_mul_cycle H E E] at k
  exact k

theorem loss {A E H : M ι} (ha : A.PosSemidef) (he : eff E) (hh : eff H)
    (proj : H * H = H) (comm : H*A = A*H) :
    pay A H - pay A (E*H*E) ≤ 2*(tr A-pay A E) := by
  have sub : (A-A*H).PosSemidef := by
    have h := congr_pos ha hh.2
    convert h using 1
    rw [Matrix.sub_mul,Matrix.one_mul,comm,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.mul_assoc A H H,proj]
    noncomm_ring
  have d := pay_pos sub he.2
  have k := pay_pos ha (congr_pos hh.1 he.2)
  have eq : (A * ((1-E)*H*(1-E))).trace =
      (A*H).trace - (A*H*E).trace - (A*H*E).trace + (A*(E*H*E)).trace := by
    have id1 : (A*E*H).trace = (A*H*E).trace := by rw [trace_mul_cycle,comm]
    rw [show A * ((1-E)*H*(1-E)) = A*H - A*E*H - A*H*E + A*(E*H*E) by noncomm_ring,
      trace_add,trace_sub,trace_sub,id1]
  unfold pay tr at d k ⊢
  rw [eq] at k
  simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,trace_add,
    Complex.sub_re,Complex.add_re] at d k
  linarith

/-- No commutation between response, target and separator is required.
Only the bank's spectral projector must commute with the target. -/
theorem sandwich {A R E H : M ι} (ha : A.PosSemidef) (hr : R.PosSemidef)
    (he : eff E) (hh : eff H) (proj : H*H = H) (comm : H*A = A*H)
    (c : ℝ) (hc : 0 ≤ c) :
    (pay A H - c * tr H) - (pay A (E*H*E) - pay R (E*H*E) - c * tr (E*H*E))
       ≤ 2*(tr A - pay A E) + pay R E := by
  linarith only [loss ha he hh proj comm, pay_le hr (sandwich_le he hh),
    mul_le_mul_of_nonneg_left (bank he hh) hc]

end Dichotomy.Mat
