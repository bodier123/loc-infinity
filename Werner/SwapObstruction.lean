module

public import Werner.SwapMenu

@[expose] public section
/-! The exact support requirement in the old page 5 proposal fails.
A signed character detects the high-order component. The pairing proof
works for any finite carrier and any finite number of lower-order terms. -/
noncomputable section
open Finset
namespace Werner.Swap

variable {Ω J : Type} [Fintype Ω] [Fintype J]

/-- Each term is insensitive to some sign-flipping permutation of inputs.
On the binary cube, flip any bit outside its support. -/
theorem character_zero (χ : Ω → ℝ) (f : J → Ω → ℝ)
    (flip : ∀ j, ∃ e : Equiv.Perm Ω, ∀ x, χ (e x) = -χ x ∧ f j (e x) = f j x) :
    ∑ x, χ x * (∑ j, f j x) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  obtain ⟨e,he⟩ := flip j
  have hs : (∑ x, χ (e x)*f j (e x)) = ∑ x, χ x * f j x :=
    Equiv.sum_comp e (fun x => χ x * f j x)
  have hh : (∑ x, χ (e x)*f j (e x)) = -(∑ x, χ x*f j x) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [(he x).1,(he x).2,neg_mul]
  linarith

theorem parity_impossible [Nonempty Ω] (χ : Ω → ℝ) (hχ : ∀ x, χ x^2 = 1)
    (f : J → Ω → ℝ)
    (flip : ∀ j, ∃ e : Equiv.Perm Ω, ∀ x, χ (e x) = -χ x ∧ f j (e x) = f j x) :
    ¬∀ x, χ x = ∑ j, f j x := by
  intro h
  have hz := character_zero χ f flip
  have h1 : ∀ x, χ x * (∑ j, f j x) = 1 := by
    intro x; rw [← h x,← sq,hχ]
  simp_rw [h1] at hz
  simp at hz

theorem raw_conflict_floor {m n j : ℝ}
    (small : 1/27/1000000 ≤ m^2) (hm : 0 ≤ m)
    (large : n^2 ≤ 1/9/100000000) (gap : m - n ≤ 2*j) :
    79/1000000 < j := by
  have h1 : 192/10^6 < m := by nlinarith
  have h2 : n < 34/10^6 := by nlinarith
  linarith

end Werner.Swap
