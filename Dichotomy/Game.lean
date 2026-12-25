module

public import Dichotomy.Half

@[expose] public section
/-!
A test formulation of the score. Variables in the supremum are an entire
joint row and a common positive operator of trace at most one. The cash
multiplier supplies its trace budget. No independence of competing rows or
of the bank across sites is postulated.

'T' is the class of effect lists. 'P', 'R' and 'Z' are expected test
scores. H and B are upper envelopes for the two alternatives. The structure
records the physical input to the Lean theorem, not conclusions about limits.
See the companion note for the dictionary for quantum measurements.
-/
noncomputable section
open Real Filter Topology
namespace Dichotomy

structure Game (L : Law) where
  χ : ℝ
  χnn : 0 ≤ χ
  T : ℕ → Type
  Row : ℕ → Type
  Bank : ℕ → Type
  row0 : ∀ n, Row n
  flat : ∀ n, Bank n
  P : {n : ℕ} → T n → ℝ
  H : {n : ℕ} → T n → ℝ
  B : {n : ℕ} → T n → ℝ
  R : {n : ℕ} → Row n → T n → ℝ
  Z : {n : ℕ} → Bank n → T n → ℝ
  Punit : ∀ {n} (u : T n), 0 ≤ P u ∧ P u ≤ 1
  Hunit : ∀ {n} (u : T n), 0 ≤ H u ∧ H u ≤ 1
  row_le : ∀ {n} r (u : T n), 0 ≤ R r u ∧ R r u ≤ H u
  bank_le : ∀ {n} z (u : T n), 0 ≤ Z z u ∧ Z z u ≤ B u
  zero : ∀ n, ∃ u : T n, P u = 0 ∧ H u = 0 ∧ B u = 0
  /-- Compact convex separation for one measurement. -/
  separate : (∀ e : T 1, P e ≤ H e) → ∃ r : Row 1, ∀ e : T 1, R r e = P e
  /-- Empty simulation and tensoring one exact response with another. -/
  empty : ∃ r : Row 0, ∀ u : T 0, R r u = P u
  join : ∀ {n} (r : Row 1) (s : Row n),
    (∀ e, R r e = P e) → (∀ u, R s u = P u) →
      ∃ t : Row (n+1), ∀ v, R t v = P v
  /-- Two-outcome test e on the first block followed by u or v on the rest.
  The last inequality works for bounds a,b even if H u and H v are reversed. -/
  branch : ∀ {n} (e : T 1) (u v : T n), ∃ w : T (n+1),
    P w = (1-P e)*P u + P e*P v ∧ B w ≤ max (B u) (B v) ∧
    ∀ a b : ℝ, H u ≤ a → H v ≤ b → a ≤ b → H w ≤ (1-H e)*a + H e*b
  /-- Diagonal entries of a test conditional on the centered log likelihood.
  Zero eigenvalues can contribute additional flat-bank cost. -/
  diagonal : ∀ {n} (u : T n), ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    P u = L.W n f ∧ L.W n (fun x => exp (-x) * f x) ≤ exp (n*χ) * Z (flat n) u
  /-- Threshold projections. The envelope follows from the average marginal I/D. -/
  spectral : ∀ n (z : ℝ), ∃ u : T n,
    P u = 1 - L.F n z ∧ B u ≤ exp (-(n*χ + z))

namespace Game
variable {L : Law} (G : Game L)

def Exact := ∃ r : G.Row 1, ∀ e, G.R r e = G.P e

/-- Supremum of the guaranteed coverage. For effects, infimum over all
tests is one minus the sum of traces of positive parts. -/
def attainable (n : ℕ) (t : ℝ) (banks : G.Bank n → Prop) : Set ℝ :=
  {s | ∃ (r : G.Row n) (z : G.Bank n), banks z ∧
       ∀ u : G.T n, s + G.P u ≤ 1 + G.R r u + exp (n*G.χ + t) * G.Z z u}

def U (n : ℕ) (t : ℝ := 0) := sSup (G.attainable n t (fun _ => True))
def fixed (n : ℕ) (t : ℝ := 0) := sSup (G.attainable n t (fun z => z = G.flat n))
def soft (n : ℕ) (t : ℝ := 0) := L.W n (fun x => min 1 (exp (t - x)))

theorem cap {n : ℕ} {t : ℝ} {b : G.Bank n → Prop} {s : ℝ}
    (hs : s ∈ G.attainable n t b) : s ≤ 1 := by
  obtain ⟨r,z,_,h⟩ := hs
  obtain ⟨u,hp,hh,hb⟩ := G.zero n
  have hr := (G.row_le r u).2.trans_eq hh
  have hz := (G.bank_le z u).2.trans_eq hb
  have ht := h u
  rw [hp] at ht
  linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos (n*G.χ+t)).le hz]

/-- The truncated likelihood, including the partial mass just above the threshold. -/
theorem soft_mem (n : ℕ) (t : ℝ) (b : G.Bank n → Prop) (h : b (G.flat n)) :
    soft (L:=L) n t ∈ G.attainable n t b := by
  refine ⟨G.row0 n, G.flat n,h,?_⟩
  intro u
  obtain ⟨f,hf,hp,hz⟩ := G.diagonal u
  have k : ∀ x, min 1 (exp (t-x)) + f x ≤ 1 + exp t * (exp (-x)*f x) := by
    intro x
    rw [← mul_assoc,← exp_add,← sub_eq_add_neg]
    rcases le_total (exp (t-x)) 1 with hx|hx
    · rw [min_eq_right hx]
      nlinarith [(hf x).2]
    · rw [min_eq_left hx]
      nlinarith [(hf x).1]
  have j := L.Wmo n k
  unfold soft
  rw [Law.Wadd, Law.Wadd, Law.Wc, Law.Wmul] at j
  have hdiag := mul_le_mul_of_nonneg_left hz (exp_pos t).le
  rw [hp, add_comm ((n:ℝ)*G.χ) t, exp_add, mul_assoc]
  linarith only [j,hdiag,(G.row_le (G.row0 n) u).1]

theorem base_le_soft (n : ℕ) (t : ℝ) : L.F n t ≤ soft (L:=L) n t := by
  apply L.Wmo
  intro x
  unfold Law.cut
  split
  · exact le_min le_rfl (Real.one_le_exp_iff.mpr (by linarith))
  · exact le_min zero_le_one (exp_pos _).le

theorem soft_le (n : ℕ) (t : ℝ) : soft (L:=L) n t ≤ G.fixed n t :=
  le_csSup (show BddAbove _ from ⟨1,fun _ ha => G.cap ha⟩)
    (G.soft_mem n t _ rfl)

theorem fixed_le (n : ℕ) (t : ℝ) : G.fixed n t ≤ G.U n t := by
  apply csSup_le ⟨_, G.soft_mem n t (fun z => z = G.flat n) rfl⟩
  rintro s ⟨r,z,_,h⟩
  exact le_csSup (show BddAbove _ from ⟨1,fun _ ha => G.cap ha⟩) ⟨r,z,trivial,h⟩

theorem base_le (n : ℕ) (t : ℝ) : L.F n t ≤ G.U n t :=
  (base_le_soft n t).trans ((G.soft_le n t).trans (G.fixed_le n t))

theorem capU (n : ℕ) (t : ℝ) : G.U n t ≤ 1 :=
  csSup_le ⟨_,G.soft_mem n t _ trivial⟩ (fun _ h => G.cap h)

theorem repeat_exact (h : G.Exact) (n : ℕ) : ∃ r : G.Row n, ∀ u, G.R r u = G.P u := by
  induction n with
  | zero => exact G.empty
  | succ n ih =>
    obtain ⟨r,hr⟩ := h
    obtain ⟨s,hs⟩ := ih
    exact G.join r s hr hs

theorem exact_fixed (h : G.Exact) (n : ℕ) (t : ℝ) : G.fixed n t = 1 := by
  apply le_antisymm ((G.fixed_le n t).trans (G.capU n t))
  obtain ⟨r,hr⟩ := G.repeat_exact h n
  apply le_csSup (show BddAbove _ from ⟨1,fun _ ha => G.cap ha⟩)
  refine ⟨r,G.flat n,rfl,?_⟩
  intro u
  rw [hr]
  exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (G.bank_le _ _).1)

theorem exact_one (h : G.Exact) (n : ℕ) (t : ℝ) : G.U n t = 1 :=
  le_antisymm (G.capU n t) ((G.exact_fixed h n t).symm.le.trans (G.fixed_le n t))

theorem upper {n : ℕ} (t : ℝ) (u : G.T n) :
    G.U n t ≤ 1 - G.P u + G.H u + exp (n*G.χ+t) * G.B u := by
  apply csSup_le ⟨_, G.soft_mem n t _ trivial⟩
  rintro s ⟨r,z,_,h⟩
  have hr := (G.row_le r u).2
  have hz := mul_le_mul_of_nonneg_left (G.bank_le z u).2 (exp_pos (n*G.χ+t)).le
  linarith [h u]

theorem gap (h : ¬ G.Exact) : ∃ e : G.T 1, G.H e < G.P e := by
  by_contra! h'
  exact h (G.separate h')

theorem fail {e : G.T 1} (h : G.H e < G.P e) : ¬ G.Exact := by
  rintro ⟨r,hr⟩
  exact (not_le.mpr h) ((hr e).symm.le.trans (G.row_le r e).2)

end Game
end Dichotomy
