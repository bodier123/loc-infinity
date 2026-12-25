module

public import QuantumLib.LeanQIT.Nonlocality.Bell
public import QuantumLib.LeanQIT.Entanglement.Separable
public import QuantumLib.LeanQIT.Util.TensorPower

@[expose] public section
/-! Bridges for the old matrix interface. The finite mixture index lives in Type. -/
noncomputable section
open Finset Classical
open scoped ComplexOrder Kronecker NNReal
namespace Werner

variable {ι κ A B X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

/-- The two old predicates on a matrix are exactly the data in an MState. -/
def densityEquiv : MState ι ≃ {m : Matrix ι ι ℂ // m.PosSemidef ∧ m.trace = 1} where
  toFun ρ := ⟨ρ.m, ρ.psd, ρ.tr'⟩
  invFun t := MState.ofMatrix t.val t.property.1 t.property.2
  left_inv ρ := MState.ofMatrix_matrix ρ
  right_inv t := Subtype.ext (MState.matrix_ofMatrix t.val t.property.1 t.property.2)

/-- No outcome, including a zero effect, is discarded. -/
def measurementEquiv :
    POVM A ι ≃ {E : A → Matrix ι ι ℂ // (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1} where
  toFun M := ⟨M.effects, M.pos, M.sum_eq_one⟩
  invFun t := POVM.ofMatrices t.val t.property.1 t.property.2
  left_inv _ := POVM.ext_effects rfl
  right_inv t := Subtype.ext (funext (POVM.effects_ofMatrices t.val t.property.1 t.property.2))

/-- Flatten arbitrarily nested ensembles, and conversely realize a hull
witness as one finite ensemble of product states. -/
theorem separable_iff_hull (ρ : MState (ι × κ)) :
    QIT.IsSeparable.{0,0,0} ρ ↔ ρ.m ∈ convexHull ℝ
      {T | ∃ (R : MState ι) (S : MState κ), T = (R.prod S).m} := by
  constructor
  · intro h
    induction h with
    | product R S => exact subset_convexHull ℝ _ ⟨R,S,rfl⟩
    | averageState E _ ih =>
      rw [← (convex_convexHull ℝ _).convexHull_eq]
      refine mem_convexHull_of_exists_fintype (fun i => (E.probs i : ℝ))
        (fun i => (E.states i).m) E.prob_nonneg ?_ ih ?_
      · rw [← NNReal.coe_sum,E.weights_sum,NNReal.coe_one]
      · rw [E.averageState_matrix]
        exact sum_congr rfl fun i _ => (NNReal.smul_def _ _).symm
  · intro h
    obtain ⟨I, fI, w, t, hw, hs, ht, he⟩ := mem_convexHull_iff_exists_fintype.mp h
    change ∀ i, ∃ (R : MState ι) (S : MState κ), t i = (R.prod S).m at ht
    choose R S hRS using ht
    let p : I → ℝ≥0 := fun i => ⟨w i, hw i⟩
    have hp : ∑ i, p i = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_sum, NNReal.coe_one]
      exact hs
    let E := MEnsemble.ofProbs p hp (fun i => (R i).prod (S i))
    have eq : E.averageState = ρ := by
      apply MState.ext
      rw [E.averageState_matrix, ← he]
      apply sum_congr rfl
      intro i _
      rw [hRS i, NNReal.smul_def]
      rfl
    rw [← eq]
    exact QIT.IsSeparable.averageState E (fun i => .product (R i) (S i))

theorem separable_iff_matrices (ρ : MState (ι × κ)) :
    QIT.IsSeparable.{0,0,0} ρ ↔ ρ.m ∈ convexHull ℝ
      {T | ∃ (R : Matrix ι ι ℂ) (S : Matrix κ κ ℂ),
        (R.PosSemidef ∧ R.trace = 1) ∧ (S.PosSemidef ∧ S.trace = 1) ∧ T = R ⊗ₖ S} := by
  rw [separable_iff_hull]
  suffices {T | ∃ (R : MState ι) (S : MState κ), T = (R.prod S).m} =
      {T | ∃ (R : Matrix ι ι ℂ) (S : Matrix κ κ ℂ),
        (R.PosSemidef ∧ R.trace = 1) ∧ (S.PosSemidef ∧ S.trace = 1) ∧ T = R ⊗ₖ S} by rw [this]
  ext T
  constructor
  · rintro ⟨R,S,rfl⟩
    exact ⟨R.m,S.m,⟨R.psd,R.tr'⟩,⟨S.psd,S.tr'⟩,MState.prod_m _ _⟩
  · rintro ⟨R,S,hR,hS,rfl⟩
    exact ⟨MState.ofMatrix R hR.1 hR.2,MState.ofMatrix S hS.1 hS.2,
      by rw [MState.prod_m,MState.matrix_ofMatrix,MState.matrix_ofMatrix]⟩

/-- A joint measurement for two independent laboratories. -/
def jointMeasurement (M : POVM A ι) (D : POVM B κ) : POVM (A × B) (ι × κ) :=
  POVM.ofMatrices (fun o => M.effects o.1 ⊗ₖ D.effects o.2)
    (fun o => (M.pos o.1).kronecker (D.pos o.2)) (by
      rw [Fintype.sum_prod_type, ← Matrix.one_kronecker_one]
      ext ⟨i,j⟩ ⟨k,l⟩ : 1
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← mul_sum, ← sum_mul]
      rw [← Matrix.sum_apply,← Matrix.sum_apply,M.sum_eq_one,D.sum_eq_one])

def measured (ρ : MState (ι × κ)) (M : X → POVM A ι) (D : Y → POVM B κ) :
    QIT.Bell.Behavior X Y A B where
  prob a b x y := (jointMeasurement (M x) (D y)).prob ρ (a,b)
  prob_mem_stdSimplex x y := ⟨fun _ => zero_le, (jointMeasurement (M x) (D y)).sum_prob ρ⟩

theorem measured_quantum (ρ : MState (ι × κ)) (M : X → POVM A ι) (D : Y → POVM B κ) :
    QIT.Bell.IsQuantum (measured ρ M D) := by
  refine ⟨{ HA := ι, HB := κ, rho := ρ, alice := M, bob := D,
            joint := fun x y => jointMeasurement (M x) (D y), joint_effects := ?_ }, ?_⟩
  · intro x y o
    rfl
  · intro a b x y
    rfl

theorem measured_entry (ρ : MState (ι × κ)) (M : X → POVM A ι) (D : Y → POVM B κ)
    (a : A) (b : B) (x : X) (y : Y) :
    (measured ρ M D).realTable (a,b,x,y) =
      (((M x).effects a ⊗ₖ (D y).effects b) * ρ.m).trace.re := by
  rw [Matrix.trace_mul_comm]
  exact POVM.prob_eq_trace_re _ _ _

/-- QuantumLib's bipartite tensor power in the project's word coordinates. -/
def onWords (ρ : MState (ι × κ)) (n : ℕ) : MState ((Fin n → ι) × (Fin n → κ)) :=
  (ρ.tensorPowerBipartite n).reindex
    ((QIT.tensorPowerEquiv n).prodCongr (QIT.tensorPowerEquiv n))

theorem onWords_apply (ρ : MState (ι × κ)) (n : ℕ) (i k : Fin n → ι) (j l : Fin n → κ) :
    (onWords ρ n).m (i,j) (k,l) = ∏ s, ρ.m (i s,j s) (k s,l s) := by
  induction n with
  | zero => simp [onWords, MState.reindex_matrix, QIT.tensorPowerEquiv,
      QIT.tensorPowerProdEquiv,Subsingleton.elim i k,Subsingleton.elim j l]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (fun s => i s.succ) (fun s => k s.succ) (fun s => j s.succ) (fun s => l s.succ)]
    simp only [onWords, MState.reindex_matrix, MState.tensorPowerBipartite_matrix,
      MState.tensorPower_succ_matrix, Matrix.submatrix_apply]
    rfl

end Werner
