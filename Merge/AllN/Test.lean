module

public import Merge.AllN.Dimensions
public import Merge.AllN.Rate
public import Merge.AllN.Safety

@[expose] public section
/-! Three separate tests. Only the last two assert all-copy locality of
a fixed entangled state. No speed assumption enters any certificate. -/
noncomputable section
open Filter
namespace Werner.AllN
open Werner.Merge

def Scaling (s : ℕ → ℝ) : Prop := Certified s ∧ UnboundedTotal s
def SomeWerner (s : ℕ → ℝ) : Prop := Certified s ∧ 0 < limsup s atTop
def FixedW (s : ℕ → ℝ) : Prop := Certified s ∧ 1 ≤ limsup s atTop

variable {s : ℕ → ℝ} {t : ℝ}

theorem unbounded_of_positive (lo : ∀ n, 0 < n → 0 ≤ s n)
    (h : 0 < limsup s atTop) : UnboundedTotal s := by
  let a := limsup s atTop / 2
  have ha : 0 < a := half_pos h
  have high : ∃ᶠ n in atTop, a < s n :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le _
      ((eventually_gt_atTop 0).mono lo)) (half_lt_self h)
  intro C
  obtain ⟨N,hN⟩ := exists_nat_gt (C/a)
  obtain ⟨n,hn,le⟩ := (high.and_eventually (eventually_gt_atTop N)).exists
  refine ⟨n, (Nat.zero_le N).trans_lt le, ?_⟩
  exact ((div_lt_iff₀ ha).mp hN).le.trans
    (mul_le_mul (Nat.cast_le.mpr le.le) hn.le ha.le (by positivity))

theorem SomeWerner.scaling (h : SomeWerner s) : Scaling s :=
  ⟨h.1, unbounded_of_positive (fun n hn => (h.1 n hn).bounds.1) h.2⟩

theorem FixedW.someWerner (h : FixedW s) : SomeWerner s :=
  ⟨h.1, zero_lt_one.trans_le h.2⟩

theorem FixedW.of_ge_one (cert : Certified s) (ge : ∀ n, 0 < n → 1 ≤ s n) : FixedW s := by
  obtain ⟨x, hx, large⟩ := cert.subseq
  exact ⟨cert,ge_of_tendsto hx ((large.eventually (eventually_gt_atTop 0)).mono
    fun i hi => ge _ hi)⟩

theorem parameter_iff (ht : t ∈ Set.Icc (0:ℝ) 1) :
    localParameter t ↔ Certified (fun _ => strength t) := by
  constructor
  · rintro ⟨ρ,e,h⟩ n hn
    exact (safe_iff ht).mpr ((at_iff e).mpr (h n hn))
  · intro h
    let ρ := MState.ofMatrix (family t) (family_pos ht.1 ht.2) (family_trace t)
    have e : ρ.m = family t := MState.matrix_ofMatrix _ _ _
    exact ⟨ρ,e,fun n hn => (at_iff e).mp ((safe_iff ht).mp (h n hn))⟩

/-- Extract one fixed state at the limiting strength, with no optimization
oracle and no uniformity assumption on the finite menu models. -/
theorem SomeWerner.witness (h : SomeWerner s) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, strength t = limsup s atTop ∧ localParameter t := by
  obtain ⟨t, ht, eq, _⟩ := h.1.limit 1
  have pos : 0 < t := ht.1.lt_of_ne fun e => by
    rw [← e,strength_zero] at eq
    exact h.2.ne eq
  refine ⟨t,⟨pos,ht.2⟩,eq,(parameter_iff ht).mpr ?_⟩
  intro n _
  rw [eq]
  exact h.1.limit n

/-- A counterexample need not lie on the Werner line. -/
theorem refute_of_state {ρ : MState Pair} (locality : localPowers ρ)
    (entangled : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep8 :=
  fun eq => entangled ((eq ρ).mp locality)

theorem SomeWerner.refutes (h : SomeWerner s) : ¬ LocEqSep8 := by
  obtain ⟨_,ht,_,loc⟩ := h.witness
  exact refute_of_parameter ht.1 loc

theorem FixedW.localPowers (h : FixedW s) : Merge.localPowers wernerState :=
  powers_iff.mpr fun n _ => safe_one.mp ((h.1.limit n).weaken zero_le_one h.2)

/-- An agent may work entirely in the original Werner parameter and
supply isolated successes of arbitrarily large n*t. Compactness selects
a single certified schedule. No speed-limit theorem is needed. -/
theorem scaling_iff : (∃ s, Scaling s) ↔
    ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ ∃ t ∈ Set.Icc (0:ℝ) 1, LocalAt n t ∧ C ≤ (n:ℝ)*t := by
  constructor
  · rintro ⟨s,cert,rate⟩ C
    obtain ⟨n, hn, le⟩ := rate (C / angle (1/181))
    obtain ⟨t, ht, eq, loc⟩ := cert n hn
    rw [← eq,strength,← mul_div_assoc,div_le_div_iff_of_pos_right unit_pos] at le
    exact ⟨n,hn,t,ht,loc,le.trans (mul_le_mul_of_nonneg_left (angle_bounds ht).2
      (by positivity))⟩
  · intro h
    let S (n : ℕ) := Set.Icc (0:ℝ) 1 ∩ {t | LocalAt n t}
    have maxAt (n : ℕ) : ∃ t ∈ S n, ∀ u ∈ S n, strength u ≤ strength t := by
      obtain ⟨m,_,t,ht,loc,le⟩ := h n
      have nm : n ≤ m := Nat.cast_le.mp (le.trans
        (mul_le_of_le_one_right (by positivity) ht.2))
      have compact : IsCompact (S n) := isCompact_Icc.inter_right (localAt_closed n)
      exact compact.exists_isMaxOn ⟨t,ht,loc.down nm⟩ (strength_cont.mono (fun _ a => a.1.1))
    choose t ht best using maxAt
    refine ⟨fun n => strength (t n), fun n _ => ⟨_,(ht n).1,rfl,(ht n).2⟩,fun C => ?_⟩
    obtain ⟨n,hn,u,hu,loc,le⟩ := h (4*C*angle (1/181))
    refine ⟨n,hn,le_trans ?_ (mul_le_mul_of_nonneg_left
      (best n u ⟨hu,loc⟩) (by positivity : 0 ≤ (n:ℝ)))⟩
    rw [strength,← mul_div_assoc,le_div_iff₀ unit_pos]
    linarith only [le,mul_le_mul_of_nonneg_left (angle_bounds hu).1 (by positivity : 0 ≤ (n:ℝ))]

/-- Necessity is over all certified schedules. A particular lower bound
can always underestimate the true threshold. -/
theorem someWerner_iff : (∃ s, SomeWerner s) ↔
    ∃ t ∈ Set.Ioc (0:ℝ) 1, localParameter t := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨t,ht,_,loc⟩ := h.witness
    exact ⟨t,ht,loc⟩
  · rintro ⟨t,ht,loc⟩
    refine ⟨_, (parameter_iff ⟨ht.1.le,ht.2⟩).mp loc, ?_⟩
    rw [limsup_const,← strength_zero]
    exact strength_strict (show (0:ℝ) ≤ 0 from le_rfl) ht.1.le ht.1

theorem fixedW_iff : (∃ s, FixedW s) ↔ localPowers wernerState := by
  refine ⟨fun ⟨_,h⟩ => h.localPowers, fun h => ⟨fun _ => 1, ?_, (limsup_const 1).ge⟩⟩
  exact fun n hn => safe_one.mpr (powers_iff.mp h n hn)

/-- A scalar countermodel to all three inferences from a finite record
and the speed inequalities alone. No statement about W's actual tail. -/
theorem finite_record {h : ℕ → ℝ} {N : ℕ} (endpos : 0 ≤ h N)
    (steps : ∀ n, 0 < n → n < N → Step n (h n) (h (n+1))) :
    ∃ H, Speed H ∧ (∀ n ≤ N, H n = h n) ∧
      ∀ s : ℕ → ℝ, (∀ n, 0 < n → 0 ≤ s n ∧ s n ≤ H n) →
        ¬ UnboundedTotal s ∧ limsup s atTop ≤ 0 ∧ ¬ 1 ≤ limsup s atTop := by
  obtain ⟨H,sp,pre,fail⟩ := speed_insufficient endpos steps
  refine ⟨H,sp,pre,fun s hs => ?_⟩
  have no := fail s fun n hn => (hs n hn).2
  have le := le_of_not_gt fun gt => no (unbounded_of_positive (fun n hn => (hs n hn).1) gt)
  exact ⟨no, le, (le.trans_lt zero_lt_one).not_ge⟩

/-- The comparisons used by the command-line test. A direct refutation
can be independent of every Werner claim. -/
inductive Gate where
  | scale | werner | w | n12 | any
  deriving DecidableEq

def Gate.Claim : Gate → Prop
  | .scale => ∃ s, Scaling s
  | .werner => ∃ s, SomeWerner s
  | .w => localPowers wernerState
  | .n12 => ¬ LocEqSep8
  | .any => ¬ LocEqSep

def Gate.meets : Gate → Gate → Bool
  | .w, _ | .werner, .n12 | .werner, .scale | .werner, .any | .n12, .any => true
  | a, b => decide (a = b)

theorem Gate.sound {a b : Gate} (ok : a.meets b) (proof : a.Claim) : b.Claim := by
  cases a with
  | w =>
    obtain ⟨s,hs⟩ := fixedW_iff.mpr proof
    cases b with
    | scale => exact ⟨s,hs.someWerner.scaling⟩
    | werner => exact ⟨s,hs.someWerner⟩
    | w => exact proof
    | n12 => exact hs.someWerner.refutes
    | any => exact refute_of_eight hs.someWerner.refutes
  | werner =>
    obtain ⟨s,hs⟩ := proof
    cases b with
    | scale => exact ⟨s,hs.scaling⟩
    | werner => exact ⟨s,hs⟩
    | w => contradiction
    | n12 => exact hs.refutes
    | any => exact refute_of_eight hs.refutes
  | scale => cases b <;> first | exact proof | contradiction
  | n12 => cases b <;> first | exact proof | exact refute_of_eight proof | contradiction
  | any => cases b <;> first | exact proof | contradiction

end Werner.AllN
