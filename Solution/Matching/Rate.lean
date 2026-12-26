module

public import Solution.Matching.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root rate for moments

Fix the order of the tensor and the two norm bounds, then take sufficiently
many repetitions. The hidden label alphabet may be chosen last.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace Werner.Matching

theorem rising_eventually {d b : ℝ} (hd : 0 < d) (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, rising d n ≤ b^n * n.factorial := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ha' : 0 < a := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (d/(a-1))
  let C := rising d N / (a^N * N.factorial)
  have hf (n : ℕ) : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hc : 0 < C := div_pos (rising_pos hd _) (mul_pos (pow_pos ha' _) (hf _))
  have est (n : ℕ) (hn : N ≤ n) : rising d n ≤ C * (a^n * n.factorial) := by
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (mul_pos (pow_pos ha' _) (hf _)).ne').symm.le
    | succ n hn ih =>
      have hnd := (div_lt_iff₀ (by linarith : 0 < a-1)).mp
        (hN.trans_le (Nat.cast_le.mpr hn))
      rw [rising,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      exact (mul_le_mul (show d+(n:ℝ) ≤ a*(n+1) by linarith) ih (rising_pos hd _).le
        (by positivity)).trans_eq (by ring)
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha').mpr hab)
  refine ((eventually_ge_atTop N).and (ht.eventually (eventually_ge_atTop C))).mono ?_
  rintro n ⟨hn,h⟩
  change C ≤ (b/a)^n at h
  rw [div_pow,le_div_iff₀ (by positivity : 0 < a^n)] at h
  refine (est n hn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (hf n).le

private theorem choose_delta (k : ℕ) {W V : ℝ} (h : W < V) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (1+δ)^k * ((1+δ)^k * (W+k*δ*R)) < V := by
  let f (δ : ℝ) := (1+δ)^k * ((1+δ)^k * (W+k*δ*R))
  have ht : Tendsto f (𝓝 (0:ℝ)) (𝓝 (f 0)) := by
    apply Continuous.tendsto
    unfold f
    fun_prop
  have h0 : f 0 < V := by simpa [f]
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 ∧ f x < V :=
    eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds zero_lt_one).and (ht.eventually (eventually_lt_nhds h0)))
  obtain ⟨δ,hd,hm,hf⟩ := (Eventually.and (p:=fun x : ℝ => 0 < x)
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin) h1).exists
  exact ⟨δ,hd,hm.le,hf⟩

theorem mean_eventually (k : ℕ) {W V : ℝ} (hw : 0 ≤ W) (h : W < V) (R : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ {K G : Type} [Fintype K] [DecidableEq K] [Fintype G]
      (Q : Quad r G) {T : (Fin k → K) → ℂ}, Bound T W → sizeSq T ≤ R →
      Q.mean T ≤ (r.factorial : ℝ)^k * V^r := by
  obtain ⟨δ,hd,hd',he⟩ := choose_delta k h R
  refine (rising_eventually (show 0 < (δ^2)⁻¹ by positivity)
    (show 1 < 1+δ by linarith)).mono ?_
  intro r hr K G _ _ _ Q T hT hR
  have h0 : 0 ≤ sizeSq T := sizeSq_nonneg _
  have hg : 0 ≤ R := h0.trans hR
  refine (Q.moment_bound hd hd' hw hT).trans ?_
  calc
    _ ≤ ((1+δ)^r * r.factorial)^k * ((1+δ)^k * (W+k*δ*R))^r := by
      refine mul_le_mul (pow_le_pow_left₀ (rising_pos (by positivity) _).le hr _) ?_
        (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hR (by positivity)))
          (by positivity)) _
    _ = (r.factorial:ℝ)^k * ((1+δ)^k * ((1+δ)^k * (W+k*δ*R)))^r := by
      simp only [mul_pow,pow_right_comm (1+δ) r k]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he.le r) (by positivity)

end Werner.Matching
