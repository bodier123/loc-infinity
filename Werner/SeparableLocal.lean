module

public import Werner.Diagonal
public import Werner.Physical

@[expose] public section
/-! Passage between the legacy score coordinates and quantum behaviors. -/
noncomputable section
open Finset Classical
open scoped Kronecker
namespace Werner
variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The original polytope used the order x,a,y,b and nested indicators. -/
theorem legacy_polytope [DecidableEq A] [DecidableEq B] (p : QIT.Bell.Behavior X Y A B) :
    QIT.Bell.IsLocal p ↔
      (fun c : X × A × Y × B => (p.prob c.2.1 c.2.2.2 c.1 c.2.2.1 : ℝ)) ∈
        convexHull ℝ (Set.range fun t : (X → A) × (Y → B) =>
          fun c : X × A × Y × B =>
            if c.2.1 = t.1 c.1 then (if c.2.2.2 = t.2 c.2.2.1 then (1:ℝ) else 0) else 0) := by
  let e : Behavior X Y A B →ₗ[ℝ] (X × A × Y × B → ℝ) :=
    { toFun := fun q c => q (c.2.1,c.2.2.2,c.1,c.2.2.1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [← local_iff]
  have he (t : Table X Y A B) :
      e (deterministic t) = fun c =>
        if c.2.1 = t.1 c.1 then (if c.2.2.2 = t.2 c.2.2.1 then (1:ℝ) else 0) else 0 := by
    funext ⟨x,a,y,b⟩
    exact deterministic_apply t x a y b
  let V := Set.range (deterministic (X:=X) (Y:=Y) (A:=A) (B:=B))
  have equiv : p.realTable ∈ convexHull ℝ V ↔ e p.realTable ∈ e '' convexHull ℝ V :=
    (Set.mem_image_iff_of_inverse
      (s:=convexHull ℝ V) (b:=e p.realTable) (f:=e) (g:=fun q c => q (c.2.2.1,c.1,c.2.2.2,c.2.1))
      (fun _ => rfl) (fun _ => rfl)).symm
  rw [LinearMap.image_convexHull] at equiv
  unfold V at equiv
  rw [← Set.range_comp] at equiv
  simp only [Function.comp_def,he] at equiv
  exact equiv

/-- Extend QuantumLib's probabilities linearly to signed inputs. -/
def readout (M : X → POVM A ι) (D : Y → POVM B κ) :
    Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Behavior X Y A B where
  toFun T := fun ⟨a,b,x,y⟩ => (((M x).effects a ⊗ₖ (D y).effects b) * T).trace.re
  map_add' _ _ := by
    funext ⟨a,b,x,y⟩
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c T := by
    funext ⟨a,b,x,y⟩
    simp [Matrix.trace_smul, Complex.real_smul]

theorem readout_state (M : X → POVM A ι) (D : Y → POVM B κ)
    (ρ : MState (ι × κ)) :
    readout M D ρ.m = (measured ρ M D).realTable := by
  funext ⟨a,b,x,y⟩
  exact (measured_entry ρ M D a b x y).symm

/-- One draw of a product state defines an answer distribution at every setting. -/
theorem measured_product [Nonempty A] [Nonempty B] (R : MState ι) (S : MState κ)
    (M : X → POVM A ι) (D : Y → POVM B κ) :
    InLocalHull (measured (R.prod S) M D).realTable := by
  let b : Bob Unit Y B :=
    { p := fun y j => ContinuousMap.const _ ((D y).measure S j : ℝ)
      nonneg := fun y j _ => NNReal.coe_nonneg ((D y).measure S j)
      norm := fun y _ => ((D y).measure S).normalized }
  refine local_of_positive _ (Mean.point ()) b
    (fun x a => ContinuousMap.const _ ((M x).measure R a : ℝ))
    (fun x _ => ((M x).measure R).normalized) (fun x a _ => NNReal.coe_nonneg ((M x).measure R a)) ?_
  intro x a y j
  rw [measured_entry, MState.prod_m, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Matrix.trace_mul_comm, Matrix.trace_mul_comm ((D y).effects j),
    ← (M x).coe_measure R a, ← (D y).coe_measure S j, ← Complex.ofReal_mul]
  rfl

theorem measured_separable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {ρ : MState (ι × κ)} (hs : QIT.IsSeparable.{0,0,0} ρ)
    (M : X → POVM A ι) (D : Y → POVM B κ) :
    QIT.Bell.IsLocal (measured ρ M D) := by
  rw [← local_iff,← readout_state]
  let V := Set.range (deterministic (X:=X) (Y:=Y) (A:=A) (B:=B))
  refine convexHull_min ?_ ((convex_convexHull ℝ V).linear_preimage (readout M D))
    ((separable_iff_hull ρ).mp hs)
  rintro _ ⟨R,S,rfl⟩
  change InLocalHull (readout M D (R.prod S).m)
  rw [readout_state]
  exact measured_product R S M D
end Werner
