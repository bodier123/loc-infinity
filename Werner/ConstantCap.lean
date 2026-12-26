module

public import Werner.Amplification

@[expose] public section
/-! No *uniformity in the fixed cap* is needed. A separate asymptotic
estimate for each fixed block works by choosing that block before repeating. -/
noncomputable section
namespace Werner

def AtFixedCap (games : Games) (b : ℕ) : Prop :=
  ∃ F : ℕ → ℝ, Sublinear F ∧ Upper games (fun _ => b) F

theorem fixed_cap_suffices {games : Games} {b : ℕ}
    {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {P : Behavior X Y A B} (hb : 0 < b)
    (h : AtFixedCap games b) (amp : ¬ InLocalHull P → Amplifies games b) :
    InLocalHull P := by
  obtain ⟨F,sub,up⟩ := h
  by_contra bad
  exact no_amplification hb (cap:=fun _ => b) (fun N => ⟨N,le_rfl,le_rfl⟩) sub up (amp bad)

/-- The block overhead may be an arbitrarily large function of b times
any sublinear function of n. The n threshold can also depend on b. -/
theorem overhead {F : ℕ → ℝ} (sub : Sublinear F) (C : ℝ) (hC : 0 ≤ C) :
    Sublinear (fun n => C*F n) := by
  rcases hC.eq_or_lt with h|h
  · subst C
    intro ε he
    exact ⟨0, fun n _ => by simp; positivity⟩
  intro ε he
  obtain ⟨N,hN⟩ := sub (ε/C) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  change C * F n ≤ _
  apply (mul_le_mul_of_nonneg_left (hN n hn) hC).trans
  rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

theorem fixed_caps_all_lengths {games : Games} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (beh : ℕ → Behavior X Y A B)
    (amp : ∀ b, 0 < b → ¬ InLocalHull (beh b) → Amplifies games b)
    (price : ∀ b, 0 < b → AtFixedCap games b) :
    ∀ b, 0 < b → InLocalHull (beh b) :=
  fun b hb => fixed_cap_suffices hb (price b hb) (amp b hb)

/-- An existential argument for the contrapositive useful in a search
for counterexamples. A fixed violation forces every valid upper charge to
exceed a positive linear price infinitely often at the same block size. -/
theorem obstruction {games : Games} {b : ℕ} (hb : 0 < b) (h : Amplifies games b)
    {F : ℕ → ℝ} (up : Upper games (fun _ => b) F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ε*n < F n := by
  by_contra! hn
  apply no_amplification hb (cap:=fun _ => b) (fun N => ⟨N,le_rfl,le_rfl⟩) _ up h
  exact hn

end Werner
