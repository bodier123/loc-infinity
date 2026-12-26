module

public import Werner.AlignmentQuantum
public import Merge.SheetLaw

/-!
An obstruction to removing the order cutoff in (6). Each lab has one
computational-basis measurement. Look only at the joint all-zero event.
The perturbed array is signed, even though the original menu is physical.
-/

@[expose] public noncomputable section
open Finset Classical
open scoped Kronecker
namespace Werner.Alignment.MaskLimit
open Werner.Merge

abbrev menu (n : ℕ) : Unit → WordPOVM n (Word n) := fun _ => POVM.coordinate (Word n)
abbrev event (n : ℕ) : Cells Unit Unit (Word n) (Word n) :=
  (fun _ => 0, fun _ => 0, (), ())

def base (n : ℕ) := readout (menu n) (menu n) (patch ∅ scaledFlip (family 0))

def weight {n : ℕ} (a : ℝ) (S : Finset (Fin n)) := -(a * (-1)^S.card)

theorem weight_abs {n : ℕ} (a : ℝ) (S : Finset (Fin n)) :
    |weight a S| = |a| := by simp [weight, abs_mul, abs_pow]

/-- The proposed sum with m = 1, including every nonempty subset. -/
def allOrders (n : ℕ) (a : ℝ) :=
  base n + ∑ S ∈ (univ : Finset (Fin n)).powerset with 1 ≤ S.card,
    weight a S • readout (menu n) (menu n) (patch S (candidate - family 0) (family 0))

private theorem reflected (n : ℕ) (a : ℝ) :
    allOrders n a = base n + a • (base n -
      readout (menu n) (menu n) (patch univ (family (-1/181)) (family 0))) := by
  have f : ((univ : Finset (Fin n)).powerset.filter fun S => 1 ≤ S.card) =
      univ.powerset.erase ∅ := by
    ext S
    simp [Nat.one_le_iff_ne_zero]
  have b : patch (∅ : Finset (Fin n)) (candidate - family 0) (family 0) =
      patch ∅ scaledFlip (family 0) := by
    ext i j : 1
    simp [patch]
  have line : (-1:ℝ) • (candidate - family 0) + (1:ℝ) • family 0 =
      family (-1/181) := by
    rw [candidate_eq]
    unfold family
    module
  have e := congrArg (readout (menu n) (menu n))
    (patch_expand (univ : Finset (Fin n)) (candidate - family 0) (family 0) (-1) 1)
  simp only [line, map_sum, one_pow, mul_one, map_smul] at e
  rw [allOrders, f]
  simp only [weight, neg_smul, mul_smul, sum_neg_distrib, ← Finset.smul_sum]
  rw [sum_erase_eq_sub (show ∅ ∈ (univ : Finset (Fin n)).powerset by simp),
    ← e, card_empty, pow_zero, one_smul, b, ← smul_neg, neg_sub]
  rfl

private theorem entry (n : ℕ) (t : ℝ) :
    readout (menu n) (menu n) (patch univ (family t) (family 0)) (event n) =
      ((1-t)/72)^n := by
  have diag : family t (0,0) (0,0) = (((1-t)/72:ℝ):ℂ) := by
    simp [family,flipOp,Complex.real_smul]
    ring
  simp only [readout, LinearMap.coe_mk, AddHom.coe_mk, menu, event, POVM.coordinate_effects,
    Matrix.single_kronecker_single, one_mul, Matrix.trace_single_mul, one_smul]
  simp only [patch, mem_univ, if_true, diag, prod_const, card_univ,
    Fintype.card_fin, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem base_entry (n : ℕ) : base n (event n) = (1/72:ℝ)^n := by
  have e : patch (∅ : Finset (Fin n)) scaledFlip (family 0) =
      patch univ (family 0) (family 0) := by
    ext i j : 1
    simp [patch]
  rw [base, e, entry, sub_zero]

/-- The reference event has probability 72^(-n). Alternating signs
subtract the absolute value of each change from this event. -/
theorem allOrders_entry (n : ℕ) (a : ℝ) :
    allOrders n a (event n) = (1 + a - a * (182/181)^n) * (1/72:ℝ)^n := by
  rw [reflected, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, base_entry, entry,
    show (1- -1/181)/72 = (182/181:ℝ)*(1/72) by norm_num, mul_pow]
  ring

private theorem event_nonneg {n : ℕ} (t : Table Unit Unit (Word n) (Word n)) :
    0 ≤ deterministic t (event n) := by
  rw [event, deterministic_apply]
  split_ifs <;> norm_num

private theorem fails {n : ℕ} {a : ℝ} (h : 1 + a < a * (182/181)^n) :
    ¬ InLocalHull (allOrders n a) := by
  intro localLaw
  obtain ⟨p, hp, hd⟩ := full_law localLaw
  have nn : 0 ≤ allOrders n a (event n) := by
    rw [← ((decode_iff _ _).mp hd).2, Finset.sum_apply]
    exact sum_nonneg fun t _ => mul_nonneg (hp t) (event_nonneg t)
  rw [allOrders_entry] at nn
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity : 0 < (1/72:ℝ)^n)).not_ge nn

private theorem threshold {n : ℕ} (hn : 74 ≤ n) : (3/2:ℝ) < (182/181)^n :=
  lt_of_lt_of_le (show (3/2:ℝ) < (182/181)^74 by norm_num)
    (pow_le_pow_right₀ (by norm_num) hn)

/-- Even the lower density requirement of (6) fails for this one sign choice.
No normalization, upper bound, or simultaneity assumption is needed. -/
theorem no_shared {n : ℕ} (hn : 74 ≤ n) :
    ¬ ∃ p q : Table Unit Unit (Word n) (Word n) → ℝ,
      decode p = (1, base n) ∧ decode q = (1, allOrders n 1) ∧
      ∀ t, p t / 2 ≤ q t := by
  rintro ⟨p, q, hp, hq, le⟩
  have h : base n (event n) / 2 ≤ allOrders n 1 (event n) := by
    rw [← ((decode_iff _ _).mp hp).2, ← ((decode_iff _ _).mp hq).2,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_div]
    refine sum_le_sum fun t _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le t) (event_nonneg t)
  rw [base_entry, allOrders_entry] at h
  linarith only [h, mul_lt_mul_of_pos_right (threshold hn) (by positivity : 0 < (1/72:ℝ)^n)]

/-- With multipliers of magnitude two the event is already negative at 74. -/
theorem doubled {n : ℕ} (hn : 74 ≤ n) : ¬ InLocalHull (allOrders n 2) :=
  fails (by linarith only [threshold hn])

/-- With unit signs even ordinary positivity is lost at 126.
This is a signed perturbation, with no implication of nonlocality for W. -/
theorem unit_signs {n : ℕ} (hn : 126 ≤ n) : ¬ InLocalHull (allOrders n 1) := by
  have h : (2:ℝ) < (182/181)^n :=
    lt_of_lt_of_le (show (2:ℝ) < (182/181)^126 by norm_num)
      (pow_le_pow_right₀ (by norm_num) hn)
  exact fails (by linarith only [h])

end Werner.Alignment.MaskLimit
