module

public import Solution.Blocked
public import Merge.AllN.Dimensions
public import Werner.SeparableLocal

/-!
# One-sided exclusion for the QuantumLib Bell problem

All outcomes, including failures, are passed to the ordinary Bell
polytope. No communication, local filtering or postselection is assumed.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Kronecker Matrix
namespace Werner.Exclusion
open Werner.Merge

variable {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
  {ρ : MState (H × K)}

theorem tables_on_words (loc : localPowersOn ρ) (n : ℕ) (hn : 0 < n) :
    Tables (copies (Fin n) ρ.m) := by
  have e : copies (Fin n) ρ.m = (onWords ρ n).m := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    exact (onWords_apply ρ n i k j l).symm
  rw [e]
  intro X Y A B _ _ _ _ _ _ _ _ M D hM nM hD nD
  let E (x : X) := POVM.ofMatrices (M x) (hM x) (nM x)
  let F (y : Y) := POVM.ofMatrices (D y) (hD y) (nD y)
  obtain ⟨Ω,_,w,z,hw,ht,hz,he⟩ :=
    mem_convexHull_iff_exists_fintype.mp ((legacy_polytope _).mp (loc n hn E F))
  simp only [Set.mem_range] at hz
  choose t ht' using hz
  refine ⟨Ω,inferInstance,w,fun i => (t i).1,fun i => (t i).2,hw,ht,?_⟩
  intro x y a b
  have h := congrFun he.symm (x,a,y,b)
  rw [Finset.sum_apply] at h
  simp only [Pi.smul_apply,smul_eq_mul,← ht'] at h
  have entry := measured_entry (onWords ρ n) E F a b x y
  simp only [E,F,POVM.effects_ofMatrices] at entry
  exact entry.symm.trans h

/-- Every density matrix passing the exclusion test has a Bell violation
on some finite power. The test only uses product zeros and Bob's marginal. -/
theorem Program.nonlocal {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    (p : Program K Y Z) {r : ℕ} (hit : p.Hits ρ.m r)
    (gap : ∑ y, p.error ρ.m y < r) : ¬ localPowersOn ρ := by
  obtain ⟨n,hn,no⟩ := p.blocks ρ.psd ρ.tr' hit gap
  exact fun loc => no (tables_on_words loc n hn)

end Werner.Exclusion
