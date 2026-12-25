module

public import Werner.Quantum

/-! A complete physical example, with no comparison or frame hypothesis.
Alice can use an arbitrary joint classical postprocessing of a fixed product
basis. Bob's POVMs can entangle every site. -/
@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Werner

variable {X Y A B Ω : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B]

theorem local_of_positive {Ω : Type} [TopologicalSpace Ω]
    (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    (p : X → A → C(Ω,ℝ)) (hn : ∀ x z, ∑ a, p x a z = 1)
    (hp : ∀ x a z, 0 ≤ p x a z)
    (repr : ∀ x a y b, P (x,a,y,b) = μ.E (p x a * R.p y b)) : IsLocal P := by
  apply local_of_rows P μ R
  intro g x
  rw [score_identity P μ R p repr g x]
  apply μ.mono
  apply ContinuousMap.le_def.mpr
  intro z
  rw [ContinuousMap.sum_apply]
  calc
    _ ≤ ∑ a, p x a z * best R g x z := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (answer_le_best R g x a z) (hp _ _ _)
    _ = _ := by rw [← sum_mul,hn,one_mul]

namespace Diagonal
variable {n : ℕ}

def mass (i j : Letter) : ℝ := (23 - 3 * (if i = j then 1 else 0))/1448
def law (i j : Word n) : ℝ := ∏ s, mass (i s) (j s)

theorem law_nonneg (i j : Word n) : 0 ≤ law i j := by
  apply prod_nonneg
  intro s _
  unfold mass
  split <;> norm_num

theorem mass_sum (i : Letter) : ∑ j, mass i j = 1/8 := by
  unfold mass
  rw [← sum_div,sum_sub_distrib,← mul_sum]
  simp
  norm_num

theorem law_sum (n : ℕ) : ∑ i : Word n, ∑ j, law i j = 1 := by
  have h (i : Word n) : ∑ j, law i j = (1/8:ℝ)^n := by
    unfold law
    rw [← Fintype.prod_sum (fun s j => mass (i s) j)]
    simp [mass_sum]
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

theorem diagonal_entry (i j l : Word n) :
    Wpow i l i j = if j = l then (law i j : ℂ) else 0 := by
  by_cases h : j=l
  · subst l
    rw [if_pos rfl,law,Complex.ofReal_prod,Wpow]
    apply prod_congr rfl
    intro s _
    by_cases hh : i s = j s
    · simp [mass,W,unitEntry,hh]
    · simp [mass,W,unitEntry,hh,Ne.symm hh]
  · rw [if_neg h]
    obtain ⟨s,hs⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ s)
    by_cases hh : i s = j s
    · simp [W,unitEntry,hh,hs,Ne.symm hs]
    · simp [W,unitEntry,hh,Ne.symm hs]

theorem diag_pos {M : Op n} (hm : M.PosSemidef) (i : Word n) : 0 ≤ (M i i).re := by
  have h := hm.2 (Pi.single i 1)
  have hs : star (Pi.single i 1 : Word n → ℂ) = (Pi.single i 1 : Word n → ℂ) := by
    ext j
    by_cases hj : j = i <;> simp [Pi.single_apply,hj]
  rw [hs, Matrix.mulVec_single_one, single_dotProduct, one_mul] at h
  exact (Complex.nonneg_iff.mp h).1

omit [Nonempty A] in
theorem diag_sum (M : POVM n A) (i : Word n) : ∑ a, (M.op a i i).re = 1 := by
  rw [← Complex.re_sum,← Matrix.sum_apply,M.total,Matrix.one_apply_eq,Complex.one_re]

theorem born_eq (M D : Op n) (hM : M.IsHermitian)
    (h : ∀ i j, i ≠ j → M i j = 0) :
    born M D = ∑ i, ∑ j, law i j * ((M i i).re * (D j j).re) := by
  unfold born
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single j]
    · rw [diagonal_entry,if_pos rfl]
      have hm := Complex.conj_eq_iff_im.mp (show conj (M i i) = M i i from hM.apply i i)
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hm]
      ring
    · intro l _ hl; rw [diagonal_entry,if_neg (Ne.symm hl),mul_zero]
    · simp
  · intro k _ hk; simp [h i k (Ne.symm hk)]
  · simp

abbrev Seed (n : ℕ) := Word n × Word n

def discreteMean (n : ℕ) : Mean (Seed n) where
  E := {
    toFun := fun f => ∑ i, ∑ j, law i j * f (i,j)
    map_add' := by intro f g; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,mul_sum]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring }
  mono := by
    intro f g h
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h (i,j)) (law_nonneg i j)
  norm := by simp [law_sum]

def alice (M : X → POVM n A) (x : X) (a : A) : C(Seed n,ℝ) :=
  ⟨fun z => ((M x).op a z.1 z.1).re, continuous_of_discreteTopology⟩
def bob (D : Y → POVM n B) : Bob (Seed n) Y B where
  p y b := ⟨fun z => ((D y).op b z.2 z.2).re, continuous_of_discreteTopology⟩
  nonneg y b z := diag_pos ((D y).positive b) z.2
  norm y z := diag_sum (D y) z.2

/-- All lengths, any finite questions and outcomes, no constraint on Bob.
Alice's effects must all be diagonal in the displayed computational basis. -/
theorem all_powers (M : X → POVM n A) (D : Y → POVM n B)
    (diag : ∀ x a i j, i ≠ j → (M x).op a i j = 0) :
    IsLocal (experiment M D) := by
  apply local_of_positive _ (discreteMean n) (bob D) (alice M)
  · exact fun x z => diag_sum (M x) z.1
  · exact fun x a z => diag_pos ((M x).positive a) z.1
  · exact fun x a y b => born_eq _ _ ((M x).positive a).isHermitian (diag x a)

end Diagonal
end Werner
