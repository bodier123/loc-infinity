module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! A scalar test, independent of the quantum problem. A speed limit on the
best possible threshold need not hold for a particular certified lower bound. -/
noncomputable section
open Filter
namespace Werner.AllN

/-- Every fixed total must eventually be beaten at *every* later length. -/
def BeatsInverse (s : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * s n) atTop atTop

/-- No fixed constant bounds the total strength. No monotonicity required. -/
def UnboundedTotal (s : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C ≤ (n : ℝ)*s n

variable {s h : ℕ → ℝ} {N : ℕ}

theorem beats_iff : BeatsInverse s ↔
    ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C ≤ (n : ℝ) * s n := by
  simp only [BeatsInverse, tendsto_atTop, eventually_atTop]

theorem BeatsInverse.unbounded (h : BeatsInverse s) : UnboundedTotal s := by
  intro C
  obtain ⟨m, hm⟩ := beats_iff.mp h C
  exact ⟨m+1,Nat.succ_pos _,hm _ (Nat.le_succ _)⟩

theorem unbounded_iff : UnboundedTotal s ↔
    ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, C ≤ (n : ℝ)*s n := by
  constructor
  · intro h C N
    obtain ⟨b, hb⟩ := ((Set.finite_Iio N).image (fun n : ℕ => (n : ℝ)*s n)).bddAbove
    obtain ⟨n,_,hn⟩ := h (max C (b+1))
    refine ⟨n,le_of_not_gt fun hlt => ?_, (le_max_left _ _).trans hn⟩
    have le : (n : ℝ)*s n ≤ b := hb (Set.mem_image_of_mem _ hlt)
    exact (lt_add_one b).not_ge ((le_max_right _ _).trans (hn.trans le))
  · intro h C
    exact h C 1

theorem bounded_tail {C : ℝ} (bound : ∀ n ≥ N, (n : ℝ) * s n ≤ C) :
    ¬ UnboundedTotal s := by
  intro rate
  obtain ⟨m, hm, h⟩ := unbounded_iff.mp rate (C+1) N
  exact (lt_add_one C).not_ge (h.trans (bound m hm))

/-- Written without division. On positive lengths this is exactly the
angular speed limit n/(n+1) Hₙ ≤ Hₙ₊₁ ≤ Hₙ. -/
def Step (n : ℕ) (a b : ℝ) : Prop := b ≤ a ∧ (n : ℝ)*a ≤ (n+1 : ℝ)*b

def Speed (h : ℕ → ℝ) : Prop := ∀ n, 0 < n → Step n (h n) (h (n+1))

theorem step_iff {n : ℕ} {a b : ℝ} :
    Step n a b ↔ (n : ℝ)/(n+1)*a ≤ b ∧ b ≤ a := by
  rw [Step, and_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_comm b]

/-- Unbounded samples suffice only with control between samples. -/
theorem Speed.beats_iff_unbounded (hs : Speed s) :
    BeatsInverse s ↔ UnboundedTotal s := by
  refine ⟨BeatsInverse.unbounded, fun hu => beats_iff.mpr ?_⟩
  intro C
  obtain ⟨m, hm, hC⟩ := hu C
  refine ⟨m, ?_⟩
  intro n hmn
  induction n,hmn using Nat.le_induction with
  | base => exact hC
  | succ n hn ih =>
    push_cast
    exact ih.trans (hs n (hm.trans_le hn)).2

/-- A continuation of a finite record that spends exactly zero extra
total strength after N. This is a scalar countermodel, not a Werner bound. -/
def frozenTotal (h : ℕ → ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then h n else (N : ℝ) * h N / n

theorem frozen_eq (h : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) : frozenTotal h N n = h n :=
  if_pos hn

theorem frozen_total (h : ℕ → ℝ) {n : ℕ} (hn : N ≤ n) :
    (n : ℝ) * frozenTotal h N n = (N : ℝ) * h N := by
  rcases hn.eq_or_lt with rfl | hn
  · rw [frozen_eq h le_rfl]
  · have pos : 0 < n := Nat.zero_le N |>.trans_lt hn
    rw [frozenTotal,if_neg hn.not_ge,mul_div_cancel₀ _ (by positivity)]

theorem frozen_speed (endpos : 0 ≤ h N)
    (steps : ∀ n, 0 < n → n < N → Step n (h n) (h (n+1))) :
    Speed (frozenTotal h N) := by
  intro n hn
  by_cases lt : n < N
  · rw [frozen_eq h lt.le, frozen_eq h lt]
    exact steps n hn lt
  have le := le_of_not_gt lt
  have cur := frozen_total h le
  have nxt := frozen_total h (le.trans (Nat.le_succ n))
  push_cast at nxt
  have pos : 0 ≤ frozenTotal h N (n+1) := by
    unfold frozenTotal
    rw [if_neg (Nat.lt_succ_of_le le).not_ge]
    positivity
  refine ⟨?_, (cur.trans nxt.symm).le⟩
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  linarith only [pos,cur,nxt]

/-- Even the *best* lower bound justified by this continuation fails.
This quantifies over all finite records, including arbitrarily long ones. -/
theorem speed_insufficient (endpos : 0 ≤ h N)
    (steps : ∀ n, 0 < n → n < N → Step n (h n) (h (n+1))) :
    ∃ H, Speed H ∧ (∀ n ≤ N, H n = h n) ∧
      ∀ s : ℕ → ℝ, (∀ n, 0 < n → s n ≤ H n) → ¬ UnboundedTotal s := by
  refine ⟨frozenTotal h N, frozen_speed endpos steps, fun _ hn => frozen_eq h hn, ?_⟩
  intro s hs
  apply bounded_tail (N:=N+1) (C:=(N : ℝ)*h N)
  intro n hn
  rw [← frozen_total h (Nat.le_of_succ_le hn)]
  exact mul_le_mul_of_nonneg_left (hs n (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn)) (by positivity)

end Werner.AllN
