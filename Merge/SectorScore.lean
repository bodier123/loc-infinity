module

public import Merge.Sector

@[expose] public section
/-! The safety premise in (9) for the actual tensor product at 2/47. -/
noncomputable section
open Finset
open scoped Matrix Kronecker
namespace Werner.Alignment
open Werner.Merge

variable {n : ℕ} {X Y A B C : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C] (c : Letter → C) (r : Letter → Fin 6)
  (M : X → WordPOVM n A) (D : Y → WordPOVM n B)

/-- After Alice dephases the sites, precisely these matrix entries can contribute. -/
def respects (c : Letter → C) (M : X → WordPOVM n A) : Prop :=
  ∀ x a i j, (M x).effects a i j ≠ 0 → ∀ s, c (i s) = c (j s)

omit [Fintype X] [Fintype Y] in
theorem readout_pinched (inj : Function.Injective (fun i => (c i,r i))) (hM : respects c M) :
    readout M D (patch univ (pinched c r) (family 0)) =
    readout M D (patch univ (family (2/47)) (family 0)) := by
  funext ⟨a,b,x,y⟩
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.kroneckerMap_apply,patch,mem_univ,if_true]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  apply sum_congr rfl
  rintro ⟨k,l⟩ _
  by_cases h : (M x).effects a i k = 0
  · simp [h]
  congr 1
  exact prod_congr rfl fun s _ => pinched_entry c r inj _ _ _ _ (hM x a i k h s).symm

variable [Nonempty A] [Nonempty B]

theorem sector_local (inj : Function.Injective (fun i => (c i,r i))) (hM : respects c M) :
    InLocalHull (readout M D (patch univ (family (2/47)) (family 0))) := by
  apply local_of_tests
  intro f u hu
  have h := surround_of_nonneg (pinched c r) (pinched_nonneg c r) (slack M D f u)
    (slack_ray M D hu) univ (fun _ => 1) (fun _ => 1)
  have e : surround (univ : Finset (Fin n)) (fun _ => 1) (fun _ => 1) (pinched c r) =
      patch univ (pinched c r) (family 0) := by
    ext i j : 1
    simp [surround,patch,ray,Matrix.vecMulVec]
  have tr : (pinched c r).trace = 1 := by
    have eq : (pinched c r).trace = (family (2/47)).trace := by
      exact sum_congr rfl fun i _ => pinched_entry c r inj i.1 i.2 i.1 i.2 rfl
    rw [eq,family_trace]
  rw [e] at h
  change 0 ≤ u * (patch (univ : Finset (Fin n)) (pinched c r) (family 0)).trace.re -
    score (readout M D (patch univ (pinched c r) (family 0))) f at h
  rw [readout_pinched c r M D inj hM,trace_patch] at h
  simpa [tr,sub_nonneg] using h

end Werner.Alignment
