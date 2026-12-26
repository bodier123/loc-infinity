module

public import Merge.Angular.Operators
public import Merge.Completion

@[expose] public section
/-! The angular example uses letters 0 and 1 in its off-diagonal entries.
The common completion gives the explicit product response for this example. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Angular
variable {n : ℕ}

private theorem letters (i j : Word n) (s : Fin n) (h : yes n i j ≠ 0) :
    (i s = 0 ∨ i s = 1) ∧ (j s = 0 ∨ j s = 1) := by
  have e : proj (i s) (j s) ≠ 0 := fun u => h (prod_eq_zero (mem_univ s) u)
  constructor
  · by_contra! bad
    exact e (by simp [proj,ket,bad.1,bad.2])
  · by_contra! bad
    exact e (by simp [proj,ket,bad.1,bad.2])

theorem binary_admissible (n : ℕ) (b : Bool) : Damped.Admissible ((binary n).effects b) := by
  apply Damped.Admissible.piece _ (fun _ i => if i=0 then 0 else 1) ((binary n).pos b)
  intro i j h s
  by_cases e : i=j
  · exact Or.inl (by rw [e])
  have u : yes n i j ≠ 0 := by
    cases b <;> simpa [binary,Matrix.one_apply,e] using h
  obtain ⟨r|r,t|t⟩ := letters i j s u <;> simp [r,t]

def adjusted (s : SiteSeed) : ℝ := match s.1 with
  | .inl _ => (1 - 3/20 * cosine s)/8
  | .inr _ => q s

theorem pair_adjusted (s : SiteSeed) : pairing (Damped.L s) proj = (adjusted s:ℂ) := by
  rcases s with ⟨⟨a,r⟩|⟨i,j⟩,p⟩
  · let t : SiteSeed := (.inl (a,r),p)
    have act : Probe.active t ≠ 0 := one_ne_zero
    have d (i) : Damped.L t i i = 1/8 := by simp [Damped.L,Probe.diag_A t act]
    have off : (conj α * Damped.L t 1 0).re = -(3/20) * cosine t / 8 := by
      have k : conj α * Damped.L t 1 0 = (-3/20:ℂ)/8 * (conj α * Probe.phase t) := by
        simp [Damped.L,Probe.phase]
        ring
      rw [k]
      simp [cosine, Complex.mul_re]
      ring
    change pairing (Damped.L t) proj = (((1 - 3/20 * cosine t)/8:ℝ):ℂ)
    rw [pair_proj _ (Damped.herm t 1 0), d, d, off]
    push_cast
    ring
  · have e : Damped.L (.inr (i,j),p) = K (.inr (i,j),p) :=
      funext fun a => funext fun b => Damped.match_diag i j p a b
    rw [e,pair_alice]
    rfl

theorem product_response (z : Seeds n) :
    Damped.probabilities (binary n) true z = ∏ i, adjusted (z i) := by
  change (evalC (Damped.field n) (yes n) z).re = _
  rw [yes, eval_product Damped.L _ (by intros; rfl)]
  simp only [pair_adjusted, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem adjusted_range (s : SiteSeed) : 0 ≤ adjusted s ∧ adjusted s ≤ 1 := by
  let z : Seeds 1 := fun _ => s
  have h (b) : 0 ≤ Damped.probabilities (binary 1) b z := (binary_admissible 1 b).nonneg z
  have e := Damped.probabilities_sum (binary 1) z
  have p := h true
  rw [Fintype.sum_bool, product_response, Fintype.prod_unique] at e
  rw [product_response, Fintype.prod_unique] at p
  change adjusted s + _ = 1 at e
  exact ⟨p,by linarith only [e,h false]⟩

/-- All scores on this prior are matched simultaneously. -/
theorem simulated (n : ℕ) :
    ∃ J : Joint (law n) Bool, ∀ r ∈ testSpace n Bool,
      J.law r = value (law n) (signedRow (binary n)) r :=
  Damped.simulated _ (binary_admissible n)

end Werner.Merge.Lending.Angular
