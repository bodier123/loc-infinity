module

public import Merge.Schedule725
public import Merge.Repair

@[expose] public section
/-! The 725 schedule acts on opposite-sign pairs, independently of the
older 231 reserve schedule. A Slice records the two orders of integration
used on p. 6 of Correcting Werner probabilities. -/
noncomputable section
open Finset
namespace Werner.Merge
open WernerAudit725 (error passes schedule725 update)

def multiplier (i : ℕ) : ℝ := 189/181 - (WernerAudit725.row i).delta/10000

private theorem stage_ite {c : Prop} [Decidable c] {g h : WernerAudit725.Stage}
    (hg : g.delta ≤ 331) (hh : h.delta ≤ 331) : (if c then g else h).delta ≤ 331 := by
  split <;> assumption

theorem multiplier_pos (i : ℕ) : 0 < multiplier i := by
  have h : (WernerAudit725.row i).delta ≤ 331 := by
    unfold WernerAudit725.row
    repeat' first | apply stage_ite | decide
  have h' : ((WernerAudit725.row i).delta : ℝ) ≤ 331 := by exact_mod_cast h
  unfold multiplier
  linarith

theorem errors {n : ℕ} (hn : n ≤ 725) : 0 ≤ error n ∧ error n < 1/2 := by
  cases n with
  | zero => norm_num [error]
  | succ i =>
    obtain ⟨lo,_,out⟩ := schedule725.1 i (by omega)
    exact ⟨by rw [error,update]; positivity, out⟩

/-- All normalized slice weights have been restored. The two equalities
relate the slice averages to averages of shorter *positive compressions*.
A common multiplier is fixed before either average is taken. -/
structure Slice (i : ℕ) (G B : ℝ) where
  Z : Type
  Y : Type
  /-- Topology for the first average. -/
  [topZ : TopologicalSpace Z]
  /-- Topology for the second average. -/
  [topY : TopologicalSpace Y]
  μ : Mean Z
  ν : Mean Y
  g : C(Z,ℝ)
  b : C(Z,ℝ)
  h : C(Z,ℝ)
  a : C(Z,ℝ)
  H : C(Y,ℝ)
  A : C(Y,ℝ)
  signed : μ.E g = G
  absolute : μ.E b = B
  switchH : μ.E h = ν.E H
  switchA : μ.E a = ν.E A
  ray : passes i → ∀ z,
    (1-2*update (WernerAudit725.row i) (error i))*b z +
      |g z - multiplier i*h z| ≤ multiplier i*(1-2*error i)*a z

attribute [instance] Slice.topZ Slice.topY

theorem Slice.step {i : ℕ} {G B : ℝ} (s : Slice i G B) (hi : i < 725)
    (prev : ∀ y, (1-2*error i)*s.A y ≤ s.H y) :
    (1-2*error (i+1))*B ≤ G := by
  have old := s.ν.mono (show (1-2*error i) • s.A ≤ s.H from
    ContinuousMap.le_def.mpr prev)
  rw [map_smul,smul_eq_mul] at old
  have p := s.μ.mono (show (1-2*error (i+1)) • s.b + multiplier i • s.h ≤
      s.g + (multiplier i*(1-2*error i)) • s.a from by
    apply ContinuousMap.le_def.mpr
    intro z
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,error]
    linarith only [s.ray (schedule725.1 i hi) z, neg_le_abs (s.g z - multiplier i*s.h z)])
  simp only [map_add,map_smul,smul_eq_mul,s.absolute,s.signed,s.switchH,s.switchA] at p
  linarith only [p,mul_le_mul_of_nonneg_left old (multiplier_pos i).le]

/-- Evidence must reach ordinary nonnegative pairs at the leaves. -/
inductive Replay : ℕ → ℝ → ℝ → Prop where
  | root (b : ℝ) (hb : 0 ≤ b) : Replay 0 b b
  | next {i : ℕ} {G B : ℝ} (s : Slice i G B)
      (prev : ∀ y, Replay i (s.H y) (s.A y)) : Replay (i+1) G B

theorem Replay.compare {n : ℕ} {G B : ℝ} (r : Replay n G B) (hn : n ≤ 725) :
    (1-2*error n)*B ≤ G := by
  induction r with
  | root b hb => simp [error]
  | next s prev ih => exact s.step (by omega) (fun y => ih y (by omega))

variable {Ω A : Type} [TopologicalSpace Ω] [Fintype A] [Nonempty A] {n : ℕ}
  (F : Frame Ω n)

/-- The right data to construct from a concrete ray law and equation (7).
No locality, positive row or dichotomy assertion is part of this premise. -/
def RayProof (M : WordPOVM n A) : Prop :=
  ∀ (i j : A) (D : Op n), Replay n
    (F.μ.E (signed F M i * signed F M j * |observable F D|))
    (F.μ.E (|signed F M i * signed F M j| * |observable F D|))

/-- Common conclusion of both ray estimates. This is a condition on the
actual integrals for one frame and every ordered pair of outcomes. -/
def PairEstimate (M : WordPOVM n A) (e : ℝ) : Prop :=
  ∀ i j (D : Op n),
    (1-2*e)*F.μ.E (|signed F M i * signed F M j| * |observable F D|) ≤
    F.μ.E (signed F M i * signed F M j * |observable F D|)

theorem pair_repair (M : WordPOVM n A) {e : ℝ} (he : 0 ≤ e) (he' : e < 1/2)
    (pair : PairEstimate F M e) :
    ∃ J : Joint F.μ A, (∀ h ∈ tests F A, J.law h = value F.μ (signed F M) h) ∧
      ∀ h, (∀ i z, 0 ≤ h i z) →
        retained e*value F.μ
          (clip (signed F M) (response_sum _ M F.trace_kernel)) h ≤ J.law h :=
  matrix_repair F.μ (observable F) (signed F M) (response_sum _ M F.trace_kernel) he he' pair

theorem ray_repair (M : WordPOVM n A) (hn : n ≤ 725) (ray : RayProof F M) :
    ∃ J : Joint F.μ A, (∀ h ∈ tests F A, J.law h = value F.μ (signed F M) h) ∧
      ∀ h, (∀ i z, 0 ≤ h i z) →
        retained (error n)*value F.μ
          (clip (signed F M) (response_sum _ M F.trace_kernel)) h ≤ J.law h :=
  pair_repair F M (errors hn).1 (errors hn).2 fun i j D => (ray i j D).compare hn

theorem ray_exact (M : WordPOVM n A) (hn : n ≤ 725) (ray : RayProof F M) : Exact F M := by
  obtain ⟨J,he,_⟩ := ray_repair F M hn ray
  exact ⟨J,he⟩

def FiniteInput (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : TopologicalSpace Ω) (F : Frame Ω n),
    ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A), RayProof F M

theorem through725 (input : ∀ n, 0 < n → n ≤ 725 → FiniteInput n) :
    ∀ n, 0 < n → n ≤ 725 → AllMeasurementsLocal n := by
  intro n hn h
  obtain ⟨Ω,inst,F,ray⟩ := input n hn h
  exact all_of_exact F fun M => ray_exact F M h (ray M)

theorem last_retention : 18515/100000 < retained (error 725) :=
  schedule725.2.2.2

end Werner.Merge
