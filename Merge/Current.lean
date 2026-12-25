module

public import Merge.Majority
public import Merge.Finite
public import Merge.State

@[expose] public section
/-! Public proof endpoints. All open inputs are propositions or explicit
arguments. There is no declaration asserting that those inputs are true. -/
noncomputable section
namespace Werner.Merge

/-- Each measurement can use its own argument. All measurements at a
given length share the same prior. -/
def Block (m : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : TopologicalSpace Ω) (F : Frame Ω m),
    ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM m A),
      (m ≤ 725 ∧ RayProof F M) ∨ Majority F M

def OpenInput : Prop := ∀ m, 0 < m → Block m

theorem block_local {m : ℕ} (input : Block m) : AllMeasurementsLocal m := by
  obtain ⟨Ω,inst,F,cert⟩ := input
  apply all_of_exact F
  intro A _ _ M
  rcases cert M with ⟨hm,ray⟩ | test
  · exact ray_exact F M hm ray
  · exact majority_exact F M test

theorem all_powers (input : OpenInput) : AllPowers :=
  fun m hm => block_local (input m hm)

/-- This is a conditional counterexample at the specified matrix.
Inspect OpenInput before using the theorem. -/
theorem current (input : OpenInput) :
    wernerState.m = candidate ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState ∧ localPowers candidate ∧ ¬ LocEqSep8 :=
  ⟨witness.1,witness.2.2,powers_iff.mpr (all_powers input),refute_of_powers (all_powers input)⟩

def LateInput : Prop :=
  ∀ m, 725 < m → ∃ (Ω : Type) (_ : TopologicalSpace Ω) (F : Frame Ω m),
    ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM m A), Majority F M

theorem by_length (early : ∀ n, 0 < n → n ≤ 725 → FiniteInput n)
    (late : LateInput) : OpenInput := by
  intro m hm
  by_cases h : m ≤ 725
  · obtain ⟨Ω,inst,F,r⟩ := early m hm h
    exact ⟨Ω,inst,F,fun M => .inl ⟨h,r M⟩⟩
  · obtain ⟨Ω,inst,F,r⟩ := late m (by omega)
    exact ⟨Ω,inst,F,fun M => .inr (r M)⟩

/-- Unconditional necessary condition. At a failing Bell length every
supplied frame must exhibit a fixed measurement and a fixed binary test
obstructing all three methods at every repetition count. No converse to
the implication from joint hidden laws to ordinary Bell locality is used. -/
theorem necessary_at_failure {m : ℕ} (bad : ¬ AllMeasurementsLocal m)
    {Ω : Type} [TopologicalSpace Ω] (F : Frame Ω m) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (M : WordPOVM m A),
      ¬ Exact F M ∧ (m ≤ 725 → ¬ RayProof F M) ∧
      ∃ h : ListFn Ω A, Centered F M h ∧ ceiling F.μ h < value F.μ (signed F M) h ∧
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n credit,
          Evidence F.μ (value F.μ (signed F M) h) h (1/2) 2 n credit → credit ≤ 3*r^n := by
  have fail : ¬ ∀ (A : Type) (_ : Fintype A) (_ : Nonempty A) (M : WordPOVM m A),
      Exact F M := fun ok => bad (all_of_exact F (fun M => ok _ _ _ M))
  push Not at fail
  obtain ⟨A,fa,na,M,h⟩ := fail
  exact ⟨A,fa,na,M,h,fun hm r => h (ray_exact F M hm r),majority_obstruction F M h⟩

open Filter Real in
/-- One sufficient quantitative target. Only a subsequence is needed
for each list. No finite ray certificates are required on this route. -/
theorem from_sqrt (bound : ∀ m, 0 < m →
    ∃ (Ω : Type) (_ : TopologicalSpace Ω) (F : Frame Ω m),
      ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM m A) (h : ListFn Ω A),
        Centered F M h → ∃ᶠ n : ℕ in atTop,
          Evidence F.μ (value F.μ (signed F M) h) h (1/2) 2 n (exp (-√(n:ℝ)))) :
    localPowers candidate ∧ ¬ LocEqSep8 := by
  have h : OpenInput := by
    intro m hm
    obtain ⟨Ω,inst,F,H⟩ := bound m hm
    exact ⟨Ω,inst,F,fun M => .inr (fun f hf => sqrt_suffices (H M f hf))⟩
  exact (current h).2.2

/-- This second route concerns Bell tables directly. If an entire
parameter interval fails, an amplified cover gives cheap games. This is
the unformalized direction of Swap Games, p. 2. No local entangled
parameter or existence of a largest parameter is assumed. -/
def SwapCover (w : ℕ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 →
    (∀ t : ℝ, τ ≤ t → t ≤ 1 → ¬ localPowers (family t)) →
    ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, w n ≤ (8+τ)/9 + η

theorem some_parameter {w : ℕ → ℝ} (cover : SwapCover w)
    {d : ℝ} (hd : 1000000 ≤ d)
    (near : Swap.ApproxSequence w d (2000000*d) (1/(20*d))) :
    ∃ t : ℝ, 9/(20*d) ≤ t ∧ t ≤ 1 ∧ localPowers (family t) := by
  have hp : 0 < d := by linarith
  have hi : 9/(20*d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  by_contra! no
  have up := cover (9/(20*d)) (by positivity) hi no
  exact (lt_irrefl _) (Swap.parameter_from_approximation up hd near).2

theorem swap_route {w : ℕ → ℝ} (cover : SwapCover w)
    {d : ℝ} (hd : 1000000 ≤ d)
    (near : Swap.ApproxSequence w d (2000000*d) (1/(20*d))) :
    ¬ LocEqSep8 := by
  obtain ⟨t,ht,hu,loc⟩ := some_parameter cover hd near
  have hp : 0 < d := by linarith
  exact refute_of_parameter (lt_of_lt_of_le (by positivity) ht) hu loc

theorem cutoff_route {w : ℕ → ℝ} (cover : SwapCover w)
    {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : d = 2000000^k)
    (near : Swap.ApproxSequence w d ((k:ℝ)*d*d) (1/(36*d))) :
    ¬ LocEqSep8 := by
  have h : 1 ≤ d := by rw [hd]; exact one_le_pow₀ (by norm_num)
  have hp : 0 < d := by linarith
  have hi : 1/(3*d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  intro eq
  have up := cover (1/(3*d)) (by positivity) hi (fun t ht hu loc =>
    refute_of_parameter (lt_of_lt_of_le (by positivity) ht) hu loc eq)
  have low := (Swap.parameter_from_cutoff up hk hd near).2
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at low
  linarith

/-- A third, purely Bell-level input from the original project. -/
theorem sparse_route (games : Games) (amp : AmplificationBridge games)
    (bound : ∀ b, 0 < b → SparseBound games b) : ¬ LocEqSep8 :=
  refute_of_powers (all_powers_from_sparse games amp bound)

end Werner.Merge
