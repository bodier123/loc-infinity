module

public import Solution.SpinBell

/-!
# A signed frame used in both laboratories

In a setting where the readout is nonnegative on every outcome, the
two-sided formula gives a stochastic response. The hidden matrices can
have negative eigenvalues, even at one site.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Kronecker Matrix
namespace Werner.Spin.Two
open Exclusion (box)

def frame (s : ℝ) (u : Label) := (1/4:ℝ) • ((1 : Mat Lab) + s • obs (dir u))

theorem frame_adj (s : ℝ) (u : Label) : (frame s u)ᴴ = frame s u := by
  simp [frame,obs_herm]

theorem frame_trace (s : ℝ) (u : Label) : (frame s u).trace = 1 := by
  simp [frame,obs_trace,Complex.real_smul,Lab,Bit]

theorem frame_pair (s : ℝ) :
    (1/16:ℝ) • ∑ u, frame s u ⊗ₖ frame s u = state (s^2/5) := by
  simp only [frame,smul_kronecker,kronecker_smul,add_kronecker,kronecker_add,one_kronecker_one,
    ← Finset.smul_sum,sum_add_distrib,← sum_k,← k_sum,obs_sum,obs_cross]
  simp only [zero_kronecker,kronecker_zero,add_zero,zero_add,smul_zero,sum_const,card_univ,
    Label,Fintype.card_fin]
  ext i j : 1
  simp only [state,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow,nsmul_eq_mul (α:=ℂ),Nat.cast_ofNat]
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

def hidden (s : ℝ) (u : Hidden I) := box (frame s ∘ u)
def prob (s : ℝ) (M : Mat (Reg I)) (u : Hidden I) := (M * hidden s u).trace.re

omit [DecidableEq I] in
theorem hidden_adj (s : ℝ) (u : Hidden I) : (hidden s u)ᴴ = hidden s u :=
  adj_box _ fun i => frame_adj s (u i)

theorem hidden_trace (s : ℝ) (u : Hidden I) : (hidden s u).trace = 1 := by
  simp [hidden,tr_box,frame_trace]

theorem total {A : Type} [Fintype A] (s : ℝ) (M : A → Mat (Reg I))
    (h : ∑ a, M a = 1) (u : Hidden I) : ∑ a, prob s (M a) u = 1 := by
  simp only [prob,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,h,Matrix.one_mul,
    hidden_trace,Complex.one_re]

theorem tensor (s : ℝ) :
    Exclusion.copies I (state (s^2/5)) =
    prior I • ∑ u : Hidden I, hidden s u ⊗ₖ hidden s u := by
  rw [← frame_pair]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Exclusion.copies,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,kronecker_apply,
    prod_mul_distrib,Fintype.prod_sum,hidden,Exclusion.box,Function.comp_apply,prior,Complex.ofReal_prod]

theorem exact_table (s : ℝ) {M : Mat (Reg I)} (hm : Mᴴ = M) (D : Mat (Reg I)) :
    ((M ⊗ₖ D) * Exclusion.copies I (state (s^2/5))).trace.re =
      prior I * ∑ u, prob s M u * prob s D u := by
  rw [tensor]
  simp only [Matrix.mul_smul,Matrix.mul_sum,trace_smul,trace_sum,← mul_kronecker_mul,
    trace_kronecker,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_sum,prob]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← Complex.re_ofReal_mul,trace_real hm (hidden_adj s u)]

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def passes (s : ℝ) (M : X → POVM A (Reg (Fin n))) : Prop :=
  ∀ x a u, 0 ≤ prob s ((M x).effects a) u

def answer (s : ℝ) (D : Y → POVM B (Reg (Fin n))) (h : passes s D) :
    Bob (Hidden (Fin n)) Y B where
  p y b := ⟨prob s ((D y).effects b),continuous_of_discreteTopology⟩
  nonneg := h
  norm y u := total s _ (D y).sum_eq_one u

theorem words (n : ℕ) (s : ℝ) {ρ : MState Joint} (h : ρ.m = state (s^2/5)) :
    (onWords ρ n).m = Exclusion.copies (Fin n) (state (s^2/5)) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [onWords_apply,h]
  rfl

variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]

theorem bell (s : ℝ) {ρ : MState Joint} (h : ρ.m = state (s^2/5))
    (M : X → POVM A (Reg (Fin n))) (D : Y → POVM B (Reg (Fin n)))
    (hp : passes s M) (hq : passes s D) :
    QIT.Bell.IsLocal (measured (onWords ρ n) M D) := by
  apply (local_iff _).mp
  apply local_of_positive _ (signMean n) (answer s D hq)
    (fun x a => ⟨prob s ((M x).effects a),continuous_of_discreteTopology⟩)
  · exact fun x u => total s _ (M x).sum_eq_one u
  · exact hp
  · intro x a y b
    rw [measured_entry,words n s h]
    exact exact_table s ((M x).pos a).isHermitian.eq ((D y).effects b)

end Werner.Spin.Two
