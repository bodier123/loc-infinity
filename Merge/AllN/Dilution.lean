module

public import Merge.Ancilla

@[expose] public section
/-! Locality at a Werner parameter implies locality at every weaker parameter.
The input is a model for arbitrary joint measurements at one fixed length.
Discarding a subset and preparing W₀ there does not require tensoring models. -/
noncomputable section
open Finset
open scoped Kronecker ComplexOrder
namespace Werner.AllN
open Werner.Merge Werner.Alignment

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- In the physical interval this is exactly QuantumLib locality, by `at_iff`. -/
def LocalAt (n : ℕ) (t : ℝ) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : X → WordPOVM n A) (D : Y → WordPOVM n B),
    InLocalHull (readout M D (patch univ (family t) (family 0)))

theorem at_iff {ρ : MState Pair} {t : ℝ} (e : ρ.m = family t) :
    LocalAt n t ↔ ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
      (M : X → WordPOVM n A) (D : Y → WordPOVM n B),
      QIT.Bell.IsLocal (measured (onWords ρ n) M D) := by
  have eq : (onWords ρ n).m = patch (univ : Finset (Fin n)) (family t) (family 0) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [onWords_apply,e,patch]
  constructor
  · intro h X Y A B _ _ _ _ _ _ _ _ M D
    rw [← local_iff,← readout_state,eq]
    exact h M D
  · intro h X Y A B _ _ _ _ _ _ M D
    classical
    rw [← eq,readout_state,local_iff]
    exact h M D

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def ignoreRest (p : Word n ≃ ι × κ) (M : POVM A ι) : WordPOVM n A :=
  POVM.ofMatrices
    (fun a => (M.effects a ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix
      p p)
    (fun a => ((M.pos a).kronecker Matrix.PosSemidef.one).submatrix _)
    (by
      ext i j : 1
      rw [Matrix.sum_apply]
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        ← sum_mul, ← Matrix.sum_apply, M.sum_eq_one]
      change ((1 : Matrix ι _ ℂ) ⊗ₖ (1 : Matrix κ _ ℂ))
        (p i) (p j) = _
      simp only [Matrix.one_kronecker_one, Matrix.one_apply, Equiv.apply_eq_iff_eq])

omit [Fintype X] [Fintype Y] in
private theorem discard (p : Word n ≃ ι × κ) (M : X → POVM A ι) (D : Y → POVM B ι)
    (U : PairOp (Word n)) (R : PairOp ι) (T : PairOp κ) (ht : T.trace = 1)
    (state : let e := (p.prodCongr p).trans (Equiv.prodProdProdComm _ _ _ _)
             U = (R ⊗ₖ T).submatrix e e) :
    readout (fun x => ignoreRest p (M x)) (fun y => ignoreRest p (D y)) U = readout M D R := by
  let e := (p.prodCongr p).trans (Equiv.prodProdProdComm _ _ _ _)
  rw [state]
  funext ⟨a,b,x,y⟩
  let E := (M x).effects a ⊗ₖ (D y).effects b
  have op : (ignoreRest p (M x)).effects a ⊗ₖ (ignoreRest p (D y)).effects b =
      (E ⊗ₖ (1 : PairOp κ)).submatrix e e := by
    rw [← Matrix.one_kronecker_one]
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    change ((M x).effects a (p i).1 (p k).1 *
      (1 : Matrix κ _ ℂ) (p i).2 (p k).2) *
      ((D y).effects b (p j).1 (p l).1 *
      (1 : Matrix κ _ ℂ) (p j).2 (p l).2) = _
    exact mul_mul_mul_comm _ _ _ _
  change (((ignoreRest p (M x)).effects a ⊗ₖ (ignoreRest p (D y)).effects b) *
    (R ⊗ₖ T).submatrix e e).trace.re = (E * R).trace.re
  have tr (U : Matrix _ _ ℂ) : (U.submatrix e e).trace = U.trace :=
    Equiv.sum_comp e (fun i => U i i)
  rw [op,Matrix.submatrix_mul_equiv,tr,← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker,ht,mul_one]

end

/-- Both parties discard the first pair. The measurements on the remaining
copies can still be collective. -/
theorem LocalAt.drop {t : ℝ} (h : LocalAt (n+1) t) : LocalAt n t := by
  let p : Word (n+1) ≃ Word n × Letter :=
    (Fin.consEquiv (fun _ : Fin (n+1) => Letter)).symm.trans (Equiv.prodComm _ _)
  intro X Y A B _ _ _ _ _ _ M D
  have H := h (fun x => ignoreRest p (M x)) (fun y => ignoreRest p (D y))
  rw [discard p M D _ (patch univ (family t) (family 0)) _ (family_trace t)] at H
  · exact H
  · ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, patch,mem_univ,if_true]
    rw [Fin.prod_univ_succ, mul_comm]
    rfl

theorem LocalAt.down {t : ℝ} {m : ℕ} (h : LocalAt n t) (le : m ≤ n) : LocalAt m t := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih h.drop

omit [Fintype X] [Fintype Y] in
private theorem discard_subset (S : Finset (Fin n)) (M : X → POVM A (S → Letter))
    (D : Y → POVM B (S → Letter)) (t : ℝ) :
    readout (fun x => ignoreRest (splitWord S) (M x)) (fun y => ignoreRest (splitWord S) (D y))
      (patch univ (family t) (family 0)) =
    readout M D (patch univ (family t) (family 0)) := by
  let e := ((splitWord S).prodCongr (splitWord S)).trans (Equiv.prodProdProdComm _ _ _ _)
  let R := patch (univ : Finset S) (family t) (family 0)
  let T := patch (univ : Finset {k // k ∉ S}) (family t) (family 0)
  have state : patch (univ : Finset (Fin n)) (family t) (family 0) =
      (R ⊗ₖ T).submatrix e e := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, R,T,patch,mem_univ,if_true]
    have split := (Fintype.prod_subtype_mul_prod_subtype (· ∈ S)
      (fun a => family t (i a,j a) (k a,l a))).symm
    rw [Subsingleton.elim (Subtype.fintype (fun k => k ∈ S)) (Finset.Subtype.fintype S)] at split
    exact split
  exact discard (splitWord S) M D _ R T (by simp [T,trace_patch,family_trace]) state

variable [Nonempty A] [Nonempty B]

private theorem subset_slack {t : ℝ} (h : LocalAt n t)
    (M : X → WordPOVM n A) (D : Y → WordPOVM n B) {f : Behavior X Y A B} {u : ℝ}
    (hu : ∀ b : Table X Y A B, score (deterministic b) f ≤ u) (S : Finset (Fin n)) :
    0 ≤ slack M D f u (patch S (family t) (family 0)) := by
  let R := patch (univ : Finset S) (family t) (family 0)
  have e : patch S (family t) (family 0) = liftBlock S R := by
    ext i j : 1
    rw [split_patch, liftBlock_apply]
    congr 1
    simp only [R,patch,mem_univ,if_true,restrictWord]
    exact (Finset.prod_attach S _).symm
  rw [e]
  apply absorb
  intro M' D'
  have H := h (fun x => ignoreRest (splitWord S) (M' x)) (fun y => ignoreRest (splitWord S) (D' y))
  rw [discard_subset] at H
  change 0 ≤ u * R.trace.re - score (readout M' D' R) f
  rw [show R.trace = 1 by simp [R,trace_patch,family_trace],Complex.one_re,mul_one,sub_nonneg]
  exact ceiling H hu

theorem LocalAt.weaken {r t : ℝ} (h : LocalAt n t) (hr : 0 ≤ r) (hrt : r ≤ t) :
    LocalAt n r := by
  rcases (hr.trans hrt).eq_or_lt with ht | ht
  · rwa [le_antisymm hrt (ht.symm.trans_le hr)]
  let a := r / t
  have ha : 0 ≤ a := div_nonneg hr ht.le
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one ht).mpr hrt)
  have e : family r = a • family t + (1-a) • family 0 := by
    have eq : r = a*t := (div_mul_cancel₀ _ ht.ne').symm
    conv => lhs; rw [eq]
    unfold family
    module
  intro X Y A B _ _ _ _ _ _ M D
  apply local_of_tests
  intro f u hu
  suffices H : 0 ≤ slack M D f u (patch univ (family r) (family 0)) by
    change 0 ≤ u * (patch (univ : Finset (Fin n)) (family r) (family 0)).trace.re -
      score (readout M D (patch univ (family r) (family 0))) f at H
    simpa [trace_patch,family_trace,sub_nonneg] using H
  rw [e,patch_expand,map_sum]
  apply sum_nonneg
  intro S _
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (subset_slack h M D hu S)

end Werner.AllN
