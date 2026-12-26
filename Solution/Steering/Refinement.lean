module

public import Solution.Steering.RandomMarginal
public import Solution.Steering.StarLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Product refinement of every all-powers steering model

A single hidden state may entangle all the registers in the lab. Use
the original hypothesis on the menu of *all* placements, and charge an
arbitrarily small scalar at just one setting of each placement.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat value)
open Probes (eval eval_def)

variable {I X A H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype K]
  [DecidableEq H] [DecidableEq K] [Fintype X] [Fintype A]
  [DecidableEq X] [DecidableEq A] [Nonempty A] {n : ℕ}

omit [DecidableEq A] [Nonempty A] in
theorem cost_raise {T : Mat (H × K)} (ht : T.trace = 1)
    {M : X → A → Mat H} (hm : Menu M) (G : X → A → Mat K) (x₀ : X) (ε : ℝ) :
    cost T M (fun x a => G x a + if x = x₀ then ε • 1 else 0) = cost T M G + ε := by
  have e (x : X) : (∑ a, eval (induced T (M x a))
      (if x = x₀ then ε • (1:Mat K) else 0)) = if x = x₀ then ε else 0 := by
    by_cases hx : x = x₀
    · simp only [if_pos hx,map_smul,smul_eq_mul,← Finset.mul_sum]
      simp only [eval_def,Matrix.one_mul,← Complex.re_sum,← trace_sum,← induced_sum,
        hm.total,induced_one_trace,ht,Complex.one_re,mul_one]
    simp [hx]
  simp only [cost,value_eval,map_add,sum_add_distrib,e,Fintype.sum_ite_eq']

open scoped Classical in
omit [DecidableEq X] in
theorem lift_cost {T : Mat (H × K)} (ht : T.trace = 1)
    (M : X → A → Mat (Fin n → H)) (G : X → A → Mat (Fin n → K))
    (s : Fin n → I) :
    cost (Exclusion.copies I T) (fun x => place M (s,x)) (fun x a => liftTest s (G x a)) =
      if Function.Injective s then cost (Exclusion.copies (Fin n) T) M G else 0 := by
  classical
  by_cases hs : Function.Injective s
  · simp only [cost,place,liftTest,if_pos hs,value_pad hs ht]
  simp [cost,liftTest,hs,value]

/-- This uses the normalization of the edge, with no symmetry assumption
on it. The tests are finite and range over arbitrary joint POVMs. -/
theorem Simple.stable [Nonempty K] {T : Mat (H × K)} (h : Simple T) (ht : T.trace = 1) :
    Stable T := by
  classical
  intro n _ X A _ _ _ _ _ M G hm hg hv
  by_contra! hneg
  let U := cost (Exclusion.copies (Fin n) T) M G
  let ε := -U/3
  have he : 0 < ε := by unfold ε U; linarith
  let V (d : X → A) := ∑ x, G x (d x)
  have hV (d : X → A) : (V d).IsHermitian := sum_herm fun x _ => hg _ _
  obtain ⟨a,ha⟩ := random_psd hV (fun d => hv d) he
  obtain ⟨b,hb⟩ := Matching.Game.remove_collisions (Fin n) (abs_nonneg U) he
  let m := a+b+1
  have hm0 : 0 < m := Nat.succ_pos _
  let : NeZero m := ⟨hm0.ne'⟩
  let x₀ := Classical.arbitrary X
  let W (z : (Fin n → Fin m) × X) (a : A) :=
    liftTest z.1 (G z.2 a) + if z.2 = x₀ then ε • 1 else 0
  have hW (z) (a) : (W z a).IsHermitian := by
    refine (liftTest_herm _ (hg _ _)).add ?_
    split
    · exact isHermitian_one.smul (by simp [IsSelfAdjoint])
    exact isHermitian_zero
  have valid (d : ((Fin n → Fin m) × X) → A) : (∑ z, W z (d z)).PosSemidef := by
    rw [Fintype.sum_prod_type]
    have hw := ha (Fin m) (by rw [Fintype.card_fin]; unfold m; omega) (fun s x => d (s,x))
    convert hw using 1
    refine sum_congr rfl fun s _ => ?_
    simp only [W,sum_add_distrib,Fintype.sum_ite_eq',V]
    by_cases hs : Function.Injective s
    · simp only [liftTest,if_pos hs,map_sum]
    simp [liftTest,hs]
  have nonneg := h m (place M) W hm.place hW valid
  let f (s : Fin n → Fin m) := if Function.Injective s then U else 0
  have e (s : Fin n → Fin m) :
      (∑ x, ∑ a, (value (Exclusion.copies (Fin m) T) (place M (s,x) a) (W (s,x) a)).re) =
        f s + ε := by
    have hh : Menu (fun x => place M (s,x)) :=
      ⟨fun x => hm.place.pos (s,x),fun x => hm.place.total (s,x)⟩
    exact (cost_raise (Exclusion.copies_trace ht) hh
      (fun x a => liftTest s (G x a)) x₀ ε).trans (congrArg (· + ε) (lift_cost ht M G s))
  rw [cost,Fintype.sum_prod_type] at nonneg
  simp only [e] at nonneg
  have upper : (𝔼 s, -f s) ≤ ε := by
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),sum_neg_distrib]
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at nonneg
    linarith
  have low := hb m (by unfold m; omega) hm0 (fun s => -f s) (-U)
    (fun s => by unfold f; split; exact neg_le_neg (le_abs_self _); simp)
    (neg_le_abs _) (fun s hs => by simp [f,hs])
  change U < 0 at hneg
  unfold ε at *
  linarith

end Werner.Steering
