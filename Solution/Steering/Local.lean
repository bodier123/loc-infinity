module

public import Solution.Steering.Primal
public import Solution.Steering.Physical

/-!
# Product hidden states give ordinary Bell locality

The dual inequalities already imply a single finite ensemble for the
entire measurement menu. Reading the hidden state with Bob's chosen POVM
gives a point of the original Bell polytope.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_psd)
open Probes (eval eval_def density)

variable {H K I X Y A B : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype H] [DecidableEq H] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]

def observe (D : Y → POVM B K) : (X → A → Mat K) →ₗ[ℝ] Behavior X Y A B where
  toFun S := fun ⟨a,b,x,y⟩ => eval ((D y).effects b) (S x a)
  map_add' S T := by funext ⟨a,b,x,y⟩; simp
  map_smul' c S := by funext ⟨a,b,x,y⟩; simp

omit [DecidableEq B] in
theorem atom_local (D : Y → POVM B (I → K)) (z : EnsemblePoint X A I K) :
    InLocalHull (observe D (atom z)) := by
  let R := box (fun i => (z.2 i).val)
  have hr : R.PosSemidef := box_psd (fun i => (z.2 i).property.1)
  have ht : R.trace = 1 := by
    have e (i) : (z.2 i).val.trace = 1 := (z.2 i).property.2
    simp only [R,box_trace,e,prod_const_one]
  let b : Bob Unit Y B := {
    p := fun y j => ContinuousMap.const _ (eval R ((D y).effects j))
    nonneg := fun y j _ => eval_pos hr ((D y).pos j)
    norm := fun y _ => by
      change (∑ j, eval R ((D y).effects j)) = 1
      rw [← map_sum,(D y).sum_eq_one,eval_def,Matrix.one_mul,ht,Complex.one_re] }
  refine local_of_positive _ (Mean.point ()) b
    (fun x a => ContinuousMap.const _ (if a = z.1 x then 1 else 0))
    (fun _ _ => by simp) (fun _ _ _ => by simp; split <;> norm_num) ?_
  intro x a y j
  change eval ((D y).effects j) (atom z x a) =
    (if a = z.1 x then 1 else 0) * eval R ((D y).effects j)
  by_cases ha : a = z.1 x
  · rw [atom,if_pos ha,if_pos ha,one_mul]
    exact eval_comm _ _
  simp [atom,ha]

omit [DecidableEq B] in
theorem Assembled.local_hull {S : X → A → Mat (I → K)} (h : Assembled S)
    (D : Y → POVM B (I → K)) : InLocalHull (observe D S) := by
  classical
  let V := Set.range (deterministic (X:=X) (Y:=Y) (A:=A) (B:=B))
  refine convexHull_min ?_ ((convex_convexHull ℝ V).linear_preimage (observe D)) h
  rintro _ ⟨z,rfl⟩
  exact atom_local D z

omit [DecidableEq B] [Nonempty B] [Fintype Y] [Fintype B] in
/-- A finite list for each entire menu, with no Bob setting as input. -/
theorem Stable.ensemble [Nonempty X] {ρ : MState (H × K)} (h : Stable ρ.m)
    (n : ℕ) [NeZero n] (M : X → POVM A (Fin n → H)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (d : Ω → X → A)
        (R : Ω → Fin n → density K),
      Matching.Prob w ∧ ∀ x a,
      induced (onWords ρ n).m ((M x).effects a) =
        ∑ j, w j • (if a = d j x then box (fun i => (R j i).val) else 0) := by
  have hk : Nonempty K := (inhabited_of_state ρ).map Prod.snd
  have e : Exclusion.copies (Fin n) ρ.m = (onWords ρ n).m := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    exact (onWords_apply ρ n i k j l).symm
  have hp : Pass (Exclusion.copies (Fin n) ρ.m) := h n
  rw [e] at hp
  have hm : Menu (fun x => (M x).effects) := ⟨fun _ => (M _).pos,fun _ => (M _).sum_eq_one⟩
  have ha := Pass.assemble hp (onWords ρ n).psd.isHermitian (onWords ρ n).tr' hm
  obtain ⟨Ω,_,w,z,hw,ht,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp ha
  choose f hf using hz
  refine ⟨Ω,inferInstance,w,fun i => (f i).1,fun i => (f i).2,⟨hw,ht⟩,fun x a => ?_⟩
  have e := congrFun (congrFun he.symm x) a
  simpa only [Finset.sum_apply,Pi.smul_apply,← hf,atom] using e

theorem Stable.local_powers {ρ : MState (H × K)} (h : Stable ρ.m) : Merge.localPowersOn ρ := by
  intro n hn X Y A B _ _ _ _ _ _ _ _ M D
  have : NeZero n := ⟨hn.ne'⟩
  rw [← local_iff]
  by_cases hx : Nonempty X
  · obtain ⟨Ω,_,w,d,R,hw,e⟩ := h.ensemble n M
    have ha : Assembled (fun x a => induced (onWords ρ n).m ((M x).effects a)) := by
      refine mem_convexHull_of_exists_fintype w (fun j => atom (d j,R j)) hw.1 hw.2
        (fun j => Set.mem_range_self _) ?_
      funext x a
      simpa only [Finset.sum_apply,Pi.smul_apply,atom] using (e x a).symm
    convert ha.local_hull D using 1
    funext ⟨a,b,x,y⟩
    rw [measured_entry]
    change (Exclusion.value (onWords ρ n).m ((M x).effects a) ((D y).effects b)).re = _
    rw [value_eval,eval_comm]
    rfl
  let d : Table X Y A B := (fun _ => Classical.arbitrary A,fun _ => Classical.arbitrary B)
  convert (local_iff _).mpr (QIT.Bell.deterministic_isLocal d) using 1
  funext ⟨_,_,x,_⟩
  exact (hx ⟨x⟩).elim

/-- Necessity and sufficiency with a single normalized NPT Werner
state, allowed to have a different dimension from the original one. -/
theorem counterexample_iff_werner : (¬ Merge.LocEqSep) ↔ HasWerner := by
  refine ⟨werner_of_counterexample,?_⟩
  rintro ⟨D,_,_,ρ,h⟩
  exact Merge.refute_any h.stable.local_powers h.entangled

theorem fixed_test_of_no_werner (h : ¬ HasWerner) {ρ : MState (H × K)}
    (he : ¬ QIT.IsSeparable.{0,0,0} ρ) : Repetition.FixedTest ρ :=
  Repetition.fixed_of_nonlocal (fun loc => h (negative_of_local loc he).state)

end Werner.Steering
