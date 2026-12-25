module

public import Merge.AllN.Test
public import Merge.Masked

@[expose] public section
/-! A negative control with a genuine all-length locality proof. Use the
alignment coefficient bound on every nonempty subset at once. -/
noncomputable section
open Finset
namespace Werner.AllN
open Werner.Merge Werner.Alignment

private theorem budget (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (cap : (n:ℝ)*z ≤ 50) :
    (1 + z*(5/724))^n ≤ (11:ℝ)/6 := by
  have H := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (z*(5/724))) n
  rw [add_comm,← Real.exp_nat_mul] at H
  apply H.trans
  apply (Real.exp_le_exp.mpr (show (n:ℝ)*(z*(5/724)) ≤ 250/724 by linarith)).trans
  have e := Real.add_one_le_exp (-(250/724))
  rw [Real.exp_neg,← one_div] at e
  linarith only [(le_div_iff₀ (Real.exp_pos _)).mp e]

/-- A single proof for all lengths. The cap is in the linear coordinate
z = 181t. The all-n tests themselves use normalized angles. -/
theorem inverse_local {n : ℕ} {z : ℝ} (hz : 0 ≤ z) (cap : (n:ℝ)*z ≤ 50) :
    LocalAt n (z/181) := by
  intro X Y A B _ _ _ _ _ _ M D
  apply local_of_tests
  intro f u hu
  obtain ⟨b,hb,h₀,e⟩ := quantum_tests M D f u hu
  let L := (scoreMap f).comp (readout M D)
  let P := fun S : Finset (Fin n) => patch S (candidate - family 0) (family 0)
  let F := (univ : Finset (Fin n)).powerset
  have mem : ∅ ∈ F := mem_powerset.mpr (empty_subset _)
  have eq : family (z/181) = z • (candidate - family 0) + (1:ℝ) • family 0 := by
    rw [candidate_eq,family,family,family]
    module
  have ref : b ∅ = u - L (P ∅) := by
    have same : patch (∅ : Finset (Fin n)) scaledFlip (family 0) = P ∅ := by
      ext i j : 1
      simp [P,patch]
    rw [same] at h₀
    exact h₀
  change L (patch univ (family (z/181)) (family 0)) ≤ u
  rw [eq,patch_expand,map_sum,← add_sum_erase _ _ mem]
  simp only [map_smul,smul_eq_mul,one_pow,mul_one,card_empty,pow_zero,one_mul]
  rw [add_comm,← le_sub_iff_add_le,← ref]
  calc
    _ ≤ ∑ S ∈ F.erase ∅, (z*(5/724))^S.card * (6/5*b ∅) := by
      apply sum_le_sum
      intro S hS
      have ne := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
      have score_eq : L (P S) = -term b S := e S ne
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self (L (P S))).trans
        (by rw [score_eq,abs_neg]; exact term_bound hb S)) (pow_nonneg hz _)
    _ = ((1+z*(5/724))^n - 1) * (6/5*b ∅) := by
      rw [← sum_mul, sum_erase_eq_sub mem, card_empty,pow_zero]
      have sum : (∑ S ∈ F, (z*(5/724))^S.card) = (1+z*(5/724))^n := by
        have h := sum_pow_mul_eq_add_pow (z*(5/724)) 1 (univ : Finset (Fin n))
        simpa [F,add_comm] using h
      rw [sum]
    _ ≤ b ∅ := by
      have h := mul_le_mul_of_nonneg_right (budget n z hz cap) hb.ref_nonneg
      linarith only [h]

def inverse (n : ℕ) := strength ((50/(n:ℝ))/181)

theorem inverse_certified : Certified inverse := by
  intro n hn
  have pos : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le : (50:ℝ)/n ≤ 50 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (safe_iff ⟨by positivity,by linarith⟩).mpr
    (inverse_local (by positivity) (by rw [mul_div_cancel₀ _ (by positivity)]))

theorem inverse_rejected : ¬ Scaling inverse := by
  intro h
  apply bounded_tail (s:=inverse) (N:=1) (C:=50/181 / angle (1/181)) _ h.2
  intro n hn
  have hn' : 0 < n := hn
  let t := (50/(n:ℝ))/181
  have le : angle t ≤ t := (angle_bounds (show t ∈ Set.Icc (0:ℝ) 1 from by
    have b : (50:ℝ)/n ≤ 50 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn])
    unfold t
    exact ⟨by positivity,by linarith⟩)).2
  change (n:ℝ) * (angle t / angle (1/181)) ≤ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ unit_pos.le
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (n:ℝ))).trans_eq
    (by unfold t; rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)])

end Werner.AllN
