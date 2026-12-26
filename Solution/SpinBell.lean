module

public import Solution.SpinQIT
public import Solution.SpinPerturb
public import Werner.Diagonal

/-!
# Bell locality of the spin state for correlated perturbations

Bob may use any joint POVM. Alice's expansions need not agree across
settings. There is no bound on the number of registers.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Kronecker Matrix
namespace Werner.Spin
open Exclusion (box)

def signMean (n : ℕ) : Mean (Hidden (Fin n)) where
  E := {
    toFun f := prior (Fin n) * ∑ u, f u
    map_add' f g := by simp only [ContinuousMap.add_apply,sum_add_distrib,mul_add]
    map_smul' c f := by
      simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul,← Finset.mul_sum]
      ring }
  mono := fun f g h => mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => h u)
    (prod_nonneg fun _ _ => by norm_num)
  norm := by
    have h := prior_sum (Fin n)
    change prior (Fin n) * ∑ _u : Hidden (Fin n), (1:ℝ) = 1
    rw [Finset.mul_sum]
    simpa only [mul_one] using h

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def bob (D : Y → POVM B (Reg (Fin n))) : Bob (Hidden (Fin n)) Y B where
  p y b := ⟨fun u => ((D y).effects b * box (Q ∘ u)).trace.re,continuous_of_discreteTopology⟩
  nonneg y b u := Dichotomy.Mat.pay_pos ((D y).pos b) (Qbox_pos u)
  norm y u := by
    change ∑ b, ((D y).effects b * box (Q ∘ u)).trace.re = 1
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,(D y).sum_eq_one,Matrix.one_mul,
      Qbox_trace,Complex.one_re]

theorem candidate_power (n : ℕ) : (onWords candidate n).m = Exclusion.copies (Fin n) (state (21/100)) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [onWords_apply,matrix]
  rfl

variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]

theorem response_local (M : X → POVM A (Reg (Fin n))) (D : Y → POVM B (Reg (Fin n)))
    (p : ∀ x, Response (M x).effects) :
    QIT.Bell.IsLocal (measured (onWords candidate n) M D) := by
  apply (local_iff _).mp
  apply local_of_positive _ (signMean n) (bob D)
    (fun x a => ⟨(p x).prob a,continuous_of_discreteTopology⟩)
  · intro x u
    exact ((p x).total u).trans (by rw [(M x).sum_eq_one,signed_one])
  · exact fun x a u => (p x).pos a u
  · intro x a y b
    rw [measured_entry,candidate_power]
    exact simulate ((M x).pos a).isHermitian.eq ((p x).moment a) ((D y).effects b)

/-- The virtual local factors may be indefinite and have different
totals. Only the actual coarse-grained measurement must be a POVM. -/
theorem correlated_local {Ω C : X → Type} [∀ x, Fintype (Ω x)] [∀ x, Fintype (C x)]
    (M : X → POVM A (Reg (Fin n))) (D : Y → POVM B (Reg (Fin n)))
    (P : ∀ x, Ω x → Fin n → Perturb (C x)) (w : ∀ x, Ω x → ℝ)
    (g : ∀ x, Ω x → (Fin n → C x) → A → ℝ)
    (hw : ∀ x v, 0 ≤ w x v) (hg : ∀ x v b a, 0 ≤ g x v b a)
    (hn : ∀ x v b, ∑ a, g x v b a = 1)
    (eq : ∀ x, (M x).effects = correlated (P x) (w x) (g x)) :
    QIT.Bell.IsLocal (measured (onWords candidate n) M D) := by
  apply response_local M D
  intro x
  rw [eq x]
  exact correlated_response _ _ _ (hw x) (hg x) (hn x)

end Werner.Spin
