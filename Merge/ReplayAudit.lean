import Merge.Finite

/-! Exact strength of Replay at positive lengths within the schedule.
Slice stores equalities of means and a pointwise inequality. Nothing
in its type requires a physical origin for those means. Singleton
slices therefore witness the converse of Replay.compare. The actual
inequality for the physical integrals is still required. -/

noncomputable section
namespace Werner.Merge
open WernerAudit725 (error)

private def singletonMean : Mean Unit where
  E := { toFun := fun f => f (), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  mono := fun _ _ h => h ()
  norm := rfl

private theorem constant_step {i : ℕ} {G B H A : ℝ} (prev : Replay i H A)
    (bound : (1-2*error (i+1))*B + |G-multiplier i*H| ≤ multiplier i*(1-2*error i)*A) :
    Replay (i+1) G B := by
  let s : Slice i G B :=
    { Z := Unit, Y := Unit
      μ := singletonMean, ν := singletonMean
      g := ContinuousMap.const Unit G, b := ContinuousMap.const Unit B
      h := ContinuousMap.const Unit H, a := ContinuousMap.const Unit A
      H := ContinuousMap.const Unit H, A := ContinuousMap.const Unit A
      signed := rfl, absolute := rfl, switchH := rfl, switchA := rfl
      ray := fun _ _ => bound }
  exact Replay.next s (fun _ => prev)

theorem Replay.of_compare {n : ℕ} (pos : 0 < n) (cap : n ≤ 725) {G B : ℝ}
    (bound : (1-2*error n)*B ≤ G) : Replay n G B := by
  induction n generalizing G B with
  | zero => omega
  | succ i ih =>
    let H := max G 0 / multiplier i
    let A := H / (1-2*error i)
    have pm := multiplier_pos i
    have h : multiplier i * H = max G 0 := mul_div_cancel₀ _ pm.ne'
    have pe : 0 < 1-2*error i := by linarith only [(errors (n:=i) (by omega)).2]
    have a : (1-2*error i)*A = H := mul_div_cancel₀ _ pe.ne'
    have old : Replay i H A := by
      by_cases z : i = 0
      · subst i
        have n : 0 ≤ H := div_nonneg (le_max_right _ _) pm.le
        simpa only [A, error, mul_zero, sub_zero, div_one] using Replay.root H n
      · exact ih (by omega) (by omega) a.le
    apply constant_step old
    rw [h, mul_assoc, a, h, abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
    linarith

/-- There is no added constraint from choosing the auxiliary spaces. -/
theorem replay_iff {n : ℕ} (pos : 0 < n) (cap : n ≤ 725) (G B : ℝ) :
    Replay n G B ↔ (1-2*error n)*B ≤ G :=
  ⟨fun h => h.compare cap, Replay.of_compare pos cap⟩

theorem ray_proof_iff {n : ℕ} (pos : 0 < n) (cap : n ≤ 725)
    {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A]
    (F : Frame Ω n) (M : POVM n A) :
    RayProof F M ↔ ∀ i j (D : Op n),
      (1-2*error n)*F.μ.E (|signed F M i * signed F M j| * |observable F D|) ≤
      F.μ.E (signed F M i * signed F M j * |observable F D|) := by
  simp only [RayProof,replay_iff pos cap]

end Werner.Merge
