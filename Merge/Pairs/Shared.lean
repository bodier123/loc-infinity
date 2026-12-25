module

public import Merge.Pairs.Locality
public import Merge.Shared

/-!
A single nonnegative remainder lifts any local law of the measured
reference to a law of the actual experiment. The common law for all
high-order perturbations can consequently be chosen before the signs.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Pairs
open Werner.Merge Werner.Alignment

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] (M : X → WordPOVM n A) (D : Y → WordPOVM n B)

/-- A single residual mass, independent of how the reference table
is implemented. The same residual works for every perturbation. -/
theorem residual (hn : n ≤ 119) :
    let P := readout M D (patch ∅ scaledFlip (family 0))
    let c := (g n:ℝ) / (55 * 1448^n)
    ∃ r : Table X Y A B → ℝ, 0 ≤ r ∧ decode r = (1-c, experiment M D - c • P) := by
  intro P c
  by_cases h : n = 0
  · subst n
    have e : P = experiment M D := by
      unfold P
      rw [experiment_eq, ← readout_state]
      congr 1
      ext ⟨i,j⟩ ⟨k,l⟩ : 1
      simp [patch,onWords_apply]
    have hc : c = 1 := by norm_num [c,g,run]
    exact ⟨0,le_rfl,by simp [hc,e]; rfl⟩
  have pc : 0 < 1-c := sub_pos.mpr (margin_lt_one hn h)
  have L : InLocalHull ((1-c)⁻¹ • (experiment M D - c • P)) := by
    apply local_of_tests
    intro f u hu
    have b : c * (u - scoreMap f P) ≤ u - scoreMap f (experiment M D) := by
      unfold c
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (u - _)]
      exact (gap M D f u hu hn).2
    change scoreMap f _ ≤ u
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ pc, map_sub, map_smul, smul_eq_mul]
    linarith only [b]
  obtain ⟨p,hp,ep⟩ := full_law L
  refine ⟨(1-c) • p, smul_nonneg pc.le hp, ?_⟩
  rw [map_smul, ep]
  exact Prod.ext (by simp) (by simp [smul_smul,pc.ne'])

/-- One distribution for the actual experiment, chosen before the
multipliers. Every complete table keeps between 1/2 and 3/2 of its mass. -/
theorem shared (hn : n ≤ 119) (m : ℕ) (hm : 1 ≤ m) (hk : n ≤ 50*m) :
    let δ := fun S : Finset (Fin n) => readout M D (patch S (candidate - family 0) (family 0))
    let H := (univ : Finset (Fin n)).powerset.filter fun S => m ≤ S.card
    let c := (g n:ℝ) / (55 * 1448^n)
    ∃ p : Table X Y A B → ℝ, 0 ≤ p ∧ decode p = (1,experiment M D) ∧
      ∀ ξ : Finset (Fin n) → ℝ, (∀ S ∈ H, |ξ S| ≤ 1) → ∃ q : Table X Y A B → ℝ,
        0 ≤ q ∧ decode q = (1,experiment M D + c • ∑ S ∈ H, ξ S • δ S) ∧
        ∀ t, p t/2 ≤ q t ∧ q t ≤ 3*p t/2 := by
  intro δ H c
  obtain ⟨r,hr,er⟩ := residual M D hn
  obtain ⟨p,hp,ep,v⟩ := Alignment.shared M D m hm hk
  have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 3/400) (margin hn).le
  refine ⟨r + c • p, add_nonneg hr (smul_nonneg hc hp), ?_, ?_⟩
  · rw [map_add,map_smul,er,ep]
    exact Prod.ext (by simp [c]) (by simp [c])
  intro ξ hξ
  obtain ⟨q,hq,eq,w⟩ := v ξ hξ
  refine ⟨r + c • q, add_nonneg hr (smul_nonneg hc hq), ?_, ?_⟩
  · rw [map_add,map_smul,er,eq]
    exact Prod.ext (by simp [c]) (by simp [c,δ,H,smul_add,← add_assoc])
  intro t
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith only [show 0 ≤ r t from hr t,
    mul_le_mul_of_nonneg_left (w t).1 hc, mul_le_mul_of_nonneg_left (w t).2 hc]

end Werner.Pairs
