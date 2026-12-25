module

public import Merge.ProbeTotals

@[expose] public section
/-! An obstruction in the full prior. It defeats the sufficient
pairwise criterion for this representation. It is not a Bell violation. -/
noncomputable section
open Finset
open scoped ComplexOrder
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def pairValue (n : ℕ) :=
    (law n).E (response (alice n) (effect n 1) * response (alice n) (effect n (-1)) *
    |response (bob n) (effect n 1) - response (bob n) (effect n (-1))|)

theorem full_formula (hn : 0 < n) :
    pairValue n = scale n^3 * (160/181)^n *
      (a₁-a₃*(1623/1600:ℝ)^n+(b₁-b₃)*(3/7:ℝ)^n) := by
  let i : Fin n := ⟨0,hn⟩
  have e : pairValue n = ∑ z : Seeds n, mass z * probe z := by
    rw [pairValue,law,Six.discrete_apply]
    rfl
  have e' : pairValue n = ∑ z : Seeds n, mass z * probe (rotate i z) := by
    rw [e,← Equiv.sum_comp (rotate i) (fun z => mass z*probe z)]
    exact sum_congr rfl fun z _ => by rw [(rotate_formula i z).1]
  have h : pairValue n + pairValue n =
      ∑ z : Seeds n, mass z * (probe z + probe (rotate i z)) := by
    simp only [mul_add,sum_add_distrib,← e,← e']
  have eq (z : Seeds n) : mass z * (probe z + probe (rotate i z)) =
      2*scale n^3 * (a₁*(mass z*R z) + b₁*(mass z*(Z z^4).re) -
       (a₃*(mass z*G z^2)+b₃*(mass z*(G z^2*(Z z^4).re)))) := by
    rw [combine]; ring
  simp only [eq,← mul_sum,sum_add_distrib,sum_sub_distrib,mean_R,mean_G,mean_Z,mean_GZ] at h
  rw [mul_pow (160/181:ℝ) (3/7),mul_pow (160/181:ℝ) (1623/1600)] at h
  linarith only [h]

/-- The very same three-outcome POVM on each side. The test is the
difference of the first two Bob response functions. -/
theorem probe_iff (hn : 0 < n) :
    let M := measurement hn
    (law n).E (response (alice n) (M.effects 0) * response (alice n) (M.effects 1) *
      |response (bob n) (M.effects 0) - response (bob n) (M.effects 1)|) < 0 ↔ 27 ≤ n := by
  change pairValue n < 0 ↔ _
  rw [full_formula hn,← edge]
  have hp : 0 < scale n^3 * (160/181:ℝ)^n := by unfold scale; positivity
  constructor
  · intro h
    by_contra! e
    exact not_lt.mpr (mul_nonneg hp.le e) h
  · exact mul_neg_of_pos_of_neg hp

theorem pair_failure (h : 27 ≤ n) : ¬ PairSafe n := by
  have hn : 0 < n := by omega
  let M := measurement hn
  have t := (probe_iff hn).mpr h
  have e : response (bob n) (M.effects 0) - response (bob n) (M.effects 1) =
      response (bob n) (M.effects 0 - M.effects 1) :=
    (map_sub (testMap n) _ _).symm
  intro safe
  have q : 0 ≤ (law n).E (response (alice n) (M.effects 0) * response (alice n) (M.effects 1) *
      |response (bob n) (M.effects 0) - response (bob n) (M.effects 1)|) := by
    rw [e,pair_eq]
    exact safe _ _ _ (M.pos 0) (M.pos 1)
  exact not_lt.mpr q t

end Werner.Merge.Lending.Probe
