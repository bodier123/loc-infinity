module

public import Merge

@[expose] public section
/-!
**Lean.** The candidate W is entangled. Arbitrary finite joint POVMs are
Bell local through 119 copies by the paired comparison. Alignment also
controls simultaneous changes to the high orders at every length. The
independent sphere construction gives a stronger response through 30. On the original
phase prior the separate-pair condition fails by 27 and the full pooled
condition by 76. Both failures concern proof methods.

**Paper.** The independent Haar proof covers all POVMs through 1026
copies. In Lean the Haar comparison is an explicit input. See
paper/haar.tex and Merge/Haar.lean.

**Open.** Does the same state remain local at every length?
-/

open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending

/-- One proposed sufficient condition. Alice's measurement acts on all n
copies. Each score in r is a real matrix test on Bob's hidden product ray. -/
def Pooled (n : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (M : WordPOVM n A)
    (r : ListFn (Seeds n) A), r ∈ testSpace n A →
      0 ≤ (law n).E (signedTotal (signedRow M) r)

variable {n : ℕ}

/-- The stronger pairwise condition already supplies the initial cases. -/
theorem pooled_of_pairs (h : PairSafe n) : Pooled n := by
  intro A _ _ M r hr
  simp only [signedTotal, map_sum]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  have a : r i ∈ LinearMap.range (testMap n) := hr i (Set.mem_univ _)
  have b : r j ∈ LinearMap.range (testMap n) := hr j (Set.mem_univ _)
  obtain ⟨D, hd⟩ := (LinearMap.range (testMap n)).sub_mem a b
  rw [← hd]
  exact (pair_eq (M.effects i) (M.effects j) D).symm ▸ h _ _ D (M.pos i) (M.pos j)

theorem pooled_through_five (hn : n ≤ 5) : Pooled n :=
  pooled_of_pairs (safe (by omega))

theorem pooled_through_eleven (hn : n ≤ 11) : Pooled n :=
  pooled_of_pairs (safe_eleven hn)

theorem pooled_through_fourteen (hn : n ≤ 14) : Pooled n :=
  pooled_of_pairs (safe_fourteen hn)

/-- Uses normalization across the whole POVM at the fifteenth copy. -/
theorem pooled_through_fifteen (hn : n ≤ 15) : Pooled n :=
  fun M r hr => row_fifteen M r hr hn

/-- An explicit legal full list. The threshold 76 is for this family. -/
theorem pooled_failure (hn : 76 ≤ n) : ¬ Pooled n := by
  intro h
  exact not_lt.mpr (h (Wheel.measure n) (Wheel.scores n) (Wheel.allowed n))
    ((Wheel.full_iff n).mpr hn)

theorem pooling_route_fails : ¬ (∀ n, 6 ≤ n → Pooled n) :=
  fun h => pooled_failure (n:=76) le_rfl (h _ (by decide))

/-- On this same prior it suffices to use scores from one Bob POVM
and a unit reward for matching Alice's answer. -/
theorem pooled_iff_matching : Pooled n ↔
    ∀ {A : Type} [Fintype A] [Nonempty A] (M D : WordPOVM n A),
      0 ≤ (law n).E (signedTotal (signedRow M) (fun i => response (bob n) (D.effects i))) := by
  constructor
  · intro h A _ _ M D
    exact h M _ (fun i _ => ⟨D.effects i,rfl⟩)
  · intro h A _ _ M r hr
    obtain ⟨D,c,pc,hd⟩ := matching_total M r hr
    exact nonneg_of_mul_nonneg_right ((h M D).trans_eq hd) pc

/-- One positive joint law works for all scores on each measurement. -/
theorem pooled_le (h : Pooled n) {A : Type} [Fintype A] [Nonempty A]
    (M : WordPOVM n A) (r : ListFn (Seeds n) A) (hr : r ∈ testSpace n A) :
    value (law n) (signedRow M) r ≤ ceiling (law n) r := by
  let p := signedRow M
  have hp : ∀ z, ∑ i, p i z = 1 :=
    response_sum (alice n) M (fun _ _ => K_unit _)
  have ub := (law n).mono (show signedTotal p r ≤
      (2:ℝ) • (Swap.top r - ∑ i, p i*r i) from by
    apply ContinuousMap.le_def.mpr
    intro z
    simpa only [signedTotal, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      using threshold (fun i => p i z) (fun i => r i z) (Swap.top r z)
        (hp z) (fun i => le_top r i z))
  rw [map_smul,smul_eq_mul,map_sub] at ub
  change (law n).E (∑ i, p i*r i) ≤ (law n).E (Swap.top r)
  have nonneg : 0 ≤ (law n).E (signedTotal p r) := h M r hr
  linarith only [ub,nonneg]

theorem common_row_of_pooled (h : Pooled n) {A : Type} [Fintype A] [Nonempty A]
    (M : WordPOVM n A) : ∃ J : Joint (law n) A, ∀ r ∈ testSpace n A,
      J.law r = value (law n) (signedRow M) r :=
  extend _ _ _ (pooled_le h M)

theorem local_of_pooled (h : Pooled n) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  exact local_of_matrix_rows _ (law n) (answers D) (fun y => signedRow (M y)) (testMap n)
    (fun x a y b => reproduce _ _ ((M x).pos a).isHermitian)
    (fun y b => ⟨(D y).effects b,rfl⟩) fun x => pooled_le h (M x)

theorem through_fifteen (hn : n ≤ 15) : AllMeasurementsLocal n :=
  local_of_pooled (pooled_through_fifteen hn)

/-- A binary, product-projection obstruction, separate from the wheel. -/
theorem binary_failure (hn : 4911135 ≤ n) : ¬ Pooled n :=
  fun h => not_lt.mpr (h (Angular.binary n) (Angular.scores n) (Angular.admissible n))
    (Angular.negative hn)

theorem not_all_pooled : ¬ ∀ n, Pooled n :=
  fun h => pooled_failure (n:=76) le_rfl (h _)

/-- Historical sufficient condition. Its premise is false by `pooling_route_fails`. -/
theorem via_pooling (more : ∀ n, 6 ≤ n → Pooled n) :
    wernerState.m = candidate ∧ ¬ QIT.IsSeparable.{0,0,0} wernerState ∧ localPowers wernerState ∧ ¬ LocEqSep8 :=
  current_from_six fun n hn => local_of_pooled (more n hn)

/-- Ignoring an extra site preserves every score and both responses. -/
theorem pooled_step (h : Pooled (n+1)) : Pooled n := by
  intro A _ _ M r hr
  rw [← Padding.pooled]
  exact h _ _ (Padding.test hr)

theorem pooled_down {m : ℕ} (le : m ≤ n) (h : Pooled n) : Pooled m := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (pooled_step h)

theorem pairs_down {m : ℕ} (le : m ≤ n) (h : PairSafe n) : PairSafe m := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (Padding.pairs h)

theorem local_down {m : ℕ} (le : m ≤ n) (h : AllMeasurementsLocal n) : AllMeasurementsLocal m := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (Padding.local_step h)

private theorem threshold_exists {P : ℕ → Prop} {l u : ℕ}
    (down : ∀ {m n}, m ≤ n → P n → P m) (lo : P l) (hi : ¬ P u) :
    ∃ k, l < k ∧ k ≤ u ∧ ∀ n, P n ↔ n < k := by
  classical
  have ex : ∃ k, ¬ P k := ⟨u,hi⟩
  refine ⟨Nat.find ex, ?_, Nat.find_min' ex hi, fun n => ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun e => Nat.find_spec ex (down e lo)
  · exact fun h => lt_of_not_ge fun e => Nat.find_spec ex (down e h)
  · exact fun e => not_not.mp (Nat.find_min ex e)

/-- Each criterion has a first and permanent failure. These are bounds,
with no assertion that either endpoint is sharp. -/
theorem failure_windows :
    ∃ j k : ℕ, 15 ≤ j ∧ j ≤ 27 ∧ j ≤ k ∧ 16 ≤ k ∧ k ≤ 76 ∧
      (∀ n, PairSafe n ↔ n < j) ∧ (∀ n, Pooled n ↔ n < k) := by
  obtain ⟨j,l,r,p⟩ := threshold_exists (P := PairSafe) (l := 14) (u := 27)
    pairs_down (safe_fourteen le_rfl) (Probe.pair_failure le_rfl)
  obtain ⟨k,l2,s,q⟩ := threshold_exists (P := Pooled) (l := 15) (u := 76)
    pooled_down (pooled_through_fifteen le_rfl) (pooled_failure le_rfl)
  exact ⟨j,k,l,r,le_of_not_gt fun e => lt_irrefl k ((q k).mp
    (pooled_of_pairs ((p k).mpr e))),l2,s,p,q⟩

/-- For the actual Bell target, proving locality on any cofinal collection
of lengths suffices, with no signed inequality as a hypothesis. -/
theorem cofinal_iff : localPowers wernerState ↔
    ∀ m, ∃ n, m ≤ n ∧ AllMeasurementsLocal n := by
  rw [powers_iff]
  constructor
  · exact fun h m => ⟨m+1, Nat.le_succ _, h _ (Nat.succ_pos _)⟩
  · intro h m _
    obtain ⟨n,e,p⟩ := h m
    exact local_down e p

/-- The independent finite sphere law works at every length up to thirty. -/
theorem through_thirty (hn : n ≤ 30) : AllMeasurementsLocal n :=
  Sphere.of_pairs hn

theorem pair_failure_with_locality (lo : 27 ≤ n) (hi : n ≤ 119) :
    ¬ PairSafe n ∧ AllMeasurementsLocal n :=
  ⟨Probe.pair_failure lo, Pairs.through_119 hi⟩

/-- Failure of the *full* pooled condition coexists with unconditional
locality for arbitrary joint POVMs on every length in this interval. -/
theorem pooled_failure_with_locality (lo : 76 ≤ n) (hi : n ≤ 119) :
    ¬ Pooled n ∧ AllMeasurementsLocal n :=
  ⟨pooled_failure lo, Pairs.through_119 hi⟩

/-- Only a reduction. It imposes neither PairSafe nor Pooled. -/
theorem from_120_iff : localPowers wernerState ↔
    ∀ n, 120 ≤ n → AllMeasurementsLocal n := by
  rw [powers_iff]
  constructor
  · exact fun h n hn => h n (by omega)
  · intro h n _
    by_cases e : n ≤ 119
    · exact Pairs.through_119 e
    · exact h n (by omega)

/-- If a violation exists, it has a permanent first length. The
unconditional Lean lower bound here is independent of the 1,026-copy estimate. -/
theorem violation_iff : ¬ localPowers wernerState ↔
    ∃ k, 120 ≤ k ∧ ∀ n, AllMeasurementsLocal n ↔ n < k := by
  constructor
  · intro h
    rw [from_120_iff] at h
    push Not at h
    obtain ⟨n,_,bad⟩ := h
    obtain ⟨k,p,_,r⟩ := threshold_exists (l:=119) (u:=n) (P:=AllMeasurementsLocal)
      local_down (Pairs.through_119 le_rfl) bad
    exact ⟨k,p,r⟩
  · rintro ⟨k,p,r⟩ h
    exact lt_irrefl k ((r k).mp (from_120_iff.mp h k p))

end Werner.Merge.Lending
