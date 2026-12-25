module

public import Merge.State
public import Werner.SeparableLocal

/-!
The original all-powers question used raw matrices and the cell order
(x,a,y,b). The QuantumLib target uses states, POVMs and (a,b,x,y).
Compare the full propositions in both directions, for every density matrix.
-/

@[expose] public noncomputable section
open Finset
open scoped ComplexOrder Kronecker
namespace Werner

section States

variable {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A]

/-- QuantumLib takes the diagonal of the output of a measurement channel.
Physlib computes the inner product of an effect with a state. -/
theorem prob_eq_measure (ρ : MState ι) (M : POVM A ι) (a : A) :
    (M.prob ρ a : ℝ) = (M.measure ρ a : ℝ) := by
  rw [POVM.prob_eq_trace_re, Matrix.trace_mul_comm]
  change _ = inner ℝ (M.mats a) ρ.M
  rw [HermitianMat.inner_eq_re_trace]
  rfl

/-- A finite set of product pairs and QuantumLib's nested ensembles define
the same separable states. The reverse direction first groups duplicate pairs. -/
theorem separable_iff_qit (ρ : MState (ι × κ)) :
    MState.IsSeparable ρ ↔ QIT.IsSeparable.{0,0,0} ρ := by
  classical
  rw [Werner.separable_iff_hull]
  constructor
  · rintro ⟨s,p,h⟩
    refine mem_convexHull_of_exists_fintype (fun z : s => (p z : ℝ))
      (fun z => (z.val.1.prod z.val.2).m)
      (fun z => (p z).property.1) p.normalized
      (fun z => ⟨z.val.1,z.val.2,rfl⟩) ?_
    rw [← DensityOp.mat_M, h, HermitianMat.mat_finset_sum]
    exact sum_congr rfl fun z _ => congrArg ((p z : ℝ) • ·) (MState.prod_m _ _)
  · intro h
    obtain ⟨I, _, w, t, hw, hs, ht, he⟩ := mem_convexHull_iff_exists_fintype.mp h
    change ∀ i, ∃ (R : MState ι) (S : MState κ), t i = (R.prod S).m at ht
    choose R S ht using ht
    let f : I → MState ι × MState κ := fun i => (R i, S i)
    let s := univ.image f
    let q : I → s := fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩
    let p : ProbDistribution s := .mk' (fun z => ∑ i with q i = z, w i)
      (fun _ => sum_nonneg fun i _ => hw i) ((univ.sum_fiberwise q w).trans hs)
    refine ⟨s,p,?_⟩
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    change ρ.m = ∑ z : s, (∑ i with q i = z, w i) • (z.val.1.m ⊗ₖ z.val.2.m)
    rw [← he, ← univ.sum_fiberwise q (fun i => w i • t i)]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [ht, MState.prod_m, ← (mem_filter.mp hi).2]

end States

namespace Merge

theorem entangled_physlib : ¬ MState.IsSeparable wernerState :=
  fun h => witness.2.2 ((separable_iff_qit _).mp h)

open Classical

/-- All the raw effects form complete menus. The hull is taken once for
the whole menu, after the choice of the two families of measurements. -/
def matrixLocalPowers (R : PairMatrix) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : X → A → Op n) (D : Y → B → Op n),
    (∀ x a, (M x a).PosSemidef) → (∀ y b, (D y b).PosSemidef) →
    (∀ x, ∑ a, M x a = 1) → (∀ y, ∑ b, D y b = 1) →
    (fun c : X × A × Y × B =>
      (∑ i, ∑ k, ∑ j, ∑ l, M c.1 c.2.1 i k * D c.2.2.1 c.2.2.2 j l *
        ∏ s, R (k s,l s) (i s,j s)).re) ∈
      convexHull ℝ (Set.range fun t : (X → A) × (Y → B) =>
        fun c : X × A × Y × B =>
          if c.2.1 = t.1 c.1 then (if c.2.2.2 = t.2 c.2.2.1 then (1:ℝ) else 0) else 0)

theorem matrixLocalPowers_iff (ρ : MState Pair) :
    matrixLocalPowers ρ.m ↔ localPowers ρ := by
  constructor
  · intro h n hn X Y A B _ _ _ _ _ _ da db M D
    -- The raw indicators use classical equality. The local hull is independent
    -- of which decision procedures the caller supplied.
    rw [← local_iff]
    clear da db
    rw [local_iff, legacy_polytope]
    have e := h n hn (fun x => (M x).effects) (fun y => (D y).effects)
      (fun x => (M x).pos) (fun y => (D y).pos)
      (fun x => (M x).sum_eq_one) (fun y => (D y).sum_eq_one)
    simpa only [paired_eq_prob, QIT.Bell.Behavior.realTable] using e
  · intro h n hn X Y A B _ _ _ _ _ _ M D hm hd sm sd
    let E : X → WordPOVM n A := fun x => POVM.ofMatrices (M x) (hm x) (sm x)
    let F : Y → WordPOVM n B := fun y => POVM.ofMatrices (D y) (hd y) (sd y)
    have e := (legacy_polytope _).mp (h n hn E F)
    have entry (a b x y) :
        ((measured (onWords ρ n) E F).prob a b x y : ℝ) =
          (∑ i, ∑ k, ∑ j, ∑ l, M x a i k * D y b j l *
            ∏ s, ρ.m (k s,l s) (i s,j s)).re := by
      simpa only [E, F, POVM.effects_ofMatrices, QIT.Bell.Behavior.realTable]
        using (paired_eq_prob ρ E F a b x y).symm
    simpa only [entry] using e

/-- On the parameter interval used in SwapCover the matrix automatically
has a physical representative. Outside it, signed polynomials still make
sense but need not come from states. -/
theorem localParameter_iff_matrices {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    localParameter t ↔ matrixLocalPowers (family t) := by
  constructor
  · rintro ⟨ρ, he, h⟩
    rw [← he, matrixLocalPowers_iff]
    exact h
  · intro h
    let ρ := MState.ofMatrix (family t) (family_pos lo hi) (family_trace t)
    have he : ρ.m = family t := MState.matrix_ofMatrix _ _ _
    exact ⟨ρ, he, (matrixLocalPowers_iff ρ).mp (by rwa [he])⟩

/-- The original conjecture itself, including its density and product predicates. -/
theorem locEqSep8_iff_matrices :
    LocEqSep8 ↔ ∀ R : PairMatrix, R.PosSemidef ∧ R.trace = 1 →
      (matrixLocalPowers R ↔ R ∈ convexHull ℝ
        {T | ∃ P Q : Single, (P.PosSemidef ∧ P.trace = 1) ∧
          (Q.PosSemidef ∧ Q.trace = 1) ∧ T = P ⊗ₖ Q}) := by
  constructor
  · intro h R hR
    let ρ := MState.ofMatrix R hR.1 hR.2
    have e := (matrixLocalPowers_iff ρ).trans ((h ρ).trans (separable_iff_matrices ρ))
    simpa only [ρ, MState.matrix_ofMatrix] using e
  · intro h ρ
    exact (matrixLocalPowers_iff ρ).symm.trans
      ((h ρ.m ⟨ρ.psd,ρ.tr'⟩).trans (separable_iff_matrices ρ).symm)

end Merge
end Werner
