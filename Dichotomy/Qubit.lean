module

public import Dichotomy.Controls
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! Reduction on one qubit is a unitary conjugate of transpose. -/
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace Dichotomy.Qubit
open Mat Controls

abbrev Two := Fin 2
abbrev D := Two × Two

def refOp (ρ : M D) : M D := Matrix.of fun i j =>
  if i.1 = j.1 then ρ (0,i.2) (0,j.2) + ρ (1,i.2) (1,j.2) else 0

def pt (ρ : M D) : M D := Matrix.of fun i j => ρ (j.1,i.2) (i.1,j.2)

def spin : M D := Matrix.of fun i j =>
  if i.2 = j.2 ∧ i.1 ≠ j.1 then (if i.1 = 0 then 1 else -1) else 0

theorem reduction (ρ : M D) :
    spinᴴ * (refOp ρ - ρ) * spin = pt ρ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type,Fin.sum_univ_two,spin,pt,refOp,Matrix.of_apply]
  all_goals fin_cases x <;> fin_cases y <;> simp

def energy (A : M D) (v : D → ℂ) := (star v ⬝ᵥ A *ᵥ v).re

theorem ray {ρ : M D} (herm : ρ.IsHermitian) (refHerm : (refOp ρ).IsHermitian)
    (ent : ¬(pt ρ).PosSemidef) :
    ∃ v, energy (refOp ρ) v < energy ρ v := by
  by_contra! h
  have hA : (refOp ρ - ρ).IsHermitian := refHerm.sub herm
  apply ent
  rw [← reduction]
  apply Matrix.PosSemidef.conjTranspose_mul_mul_same
  apply hA.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  rw [hA.eigenvalues_eq]
  generalize (WithLp.equiv 2 (D → ℂ)) (hA.eigenvectorBasis i) = v
  simp only [Matrix.sub_mulVec,dotProduct_sub,map_sub]
  exact sub_nonneg.mpr (h _)

theorem npt {ρ : M D} (herm : ρ.IsHermitian) (refHerm : (refOp ρ).IsHermitian)
    (pos : ∀ v, v ≠ 0 → 0 < energy (refOp ρ) v)
    (ent : ¬(pt ρ).PosSemidef) :
    ∃ v, 1 < energy ρ v / energy (refOp ρ) v ∧
      ∀ᶠ m : ℕ in atTop, ∀ A : Average 2 (energy ρ v / energy (refOp ρ) v) m,
      ∃ b, ¬(A.game b).Exact ∧ Tendsto (fun n => (A.game b).U n 0) atTop (𝓝 (1/2)) := by
  obtain ⟨v,hv⟩ := ray herm refHerm ent
  have hn : v ≠ 0 := by
    intro h
    subst v
    simp [energy] at hv
  have hr := (one_lt_div (pos v hn)).mpr hv
  exact ⟨v,hr,qubit hr⟩
end Dichotomy.Qubit
