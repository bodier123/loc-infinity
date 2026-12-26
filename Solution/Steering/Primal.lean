module

public import Solution.Steering.Refinement
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Positivity

/-!
# Finite ensembles of product hidden states

Use separation only after the number of registers and the untrusted
measurement menu have been fixed. An atom consists of one deterministic
table and a normalized density matrix at each output register.
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_psd)
open Probes (density eval eval_def)

variable {I K H X A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype H] [DecidableEq H] [Fintype X] [Fintype A] [DecidableEq A]

abbrev EnsemblePoint (X A I K : Type) [Fintype K] := (X → A) × (I → density K)

def atom (z : EnsemblePoint X A I K) (x : X) (a : A) : Mat (I → K) :=
  if a = z.1 x then box (fun i => (z.2 i).val) else 0

def Assembled (S : X → A → Mat (I → K)) : Prop :=
  S ∈ convexHull ℝ (Set.range atom)

omit [DecidableEq K] [DecidableEq I] in
theorem atom_closed : IsClosed (convexHull ℝ
    (Set.range (atom (X:=X) (A:=A) (I:=I) (K:=K)))) := by
  classical
  let _ : TopologicalSpace (X → A) := ⊥
  let _ : DiscreteTopology (X → A) := ⟨rfl⟩
  let _ : CompactSpace (density K) := isCompact_iff_compactSpace.mp (Probes.density_compact K)
  apply Triad.closed_hull
  refine continuous_pi fun x => continuous_pi fun a => ?_
  let f (d : X → A) : ℝ := if a = d x then 1 else 0
  let g (z : EnsemblePoint X A I K) := box (fun i => (z.2 i).val)
  have hg : Continuous g := continuous_matrix fun u v => by
    change Continuous (fun z : EnsemblePoint X A I K => ∏ i, (z.2 i).val (u i) (v i))
    exact continuous_finsetProd _ fun i _ =>
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).matrix_elem _ _
  have eq : (fun z : EnsemblePoint X A I K => atom z x a) = fun z => f z.1 • g z := by
    funext z
    by_cases h : a = z.1 x <;> simp [f,g,atom,h]
  rw [eq]
  exact ((show Continuous f from continuous_of_discreteTopology).comp continuous_fst).smul hg

omit [DecidableEq K] in
theorem densities_suffice {M : Mat (I → K)}
    (h : ∀ R : I → density K, 0 ≤ eval (box (fun i => (R i).val)) M) :
    BlockPositive M := by
  intro R hr
  rw [eval_comm]
  by_cases h0 : ∃ i, R i = 0
  · obtain ⟨i,hi⟩ := h0
    have e : box R = 0 := by
      ext u v : 1
      exact prod_eq_zero (mem_univ i) (by simp [hi])
    rw [e,map_zero]
  push Not at h0
  let P (i : I) : density K := ⟨_,Probes.scale_density (hr i) (h0 i)⟩
  have v := h P
  rw [eval_comm] at v
  change 0 ≤ eval M (box (fun i => (R i).trace.re⁻¹ • R i)) at v
  rw [box_smul,map_smul,smul_eq_mul] at v
  exact nonneg_of_mul_nonneg_right v (prod_pos fun i _ =>
    inv_pos.mpr (Probes.trace_pos (hr i) (h0 i)))

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype A] in
def atCell [DecidableEq X] (x : X) (a : A) : Mat K →ₗ[ℝ] (X → A → Mat K) where
  toFun M y b := if x = y then if a = b then M else 0 else 0
  map_add' M N := by
    funext y b
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r M := by
    funext y b
    simp only [Pi.smul_apply,RingHom.id_apply]
    split_ifs <;> simp

theorem arrays_linear [Nonempty K] (L : (X → A → Mat K) →ₗ[ℝ] ℝ) :
    ∃ G : X → A → Mat K, (∀ x a, (G x a).IsHermitian) ∧
      ∀ S : X → A → Mat K, (∀ x a, (S x a).IsHermitian) →
        L S = ∑ x, ∑ a, eval (S x a) (G x a) := by
  classical
  obtain ⟨V,_,hv⟩ := Probes.enlarge (∅ : Finset (Probes.Vec K))
  choose G hg he using fun x a => (probe_frame hv).represent (L.comp (atCell x a))
  refine ⟨G,hg,fun S hs => ?_⟩
  have e : (∑ x, ∑ a, atCell x a (S x a)) = S := by
    funext x a
    simp only [Finset.sum_apply]
    change (∑ y, ∑ b, if y = x then if b = a then S y b else 0 else 0) = _
    simp [sum_ite_irrel]
  conv_lhs => rw [← e]
  simp only [map_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
    (he x a _ (hs x a)).symm.trans (eval_comm _ _)

omit [Fintype X] in
def totalAt (x : X) : (X → A → Mat K) →ₗ[ℝ] ℝ where
  toFun S := eval 1 (∑ a, S x a)
  map_add' S T := by simp [sum_add_distrib]
  map_smul' r S := by simp [← Finset.smul_sum]

omit [Fintype X] in
theorem total_atom (x : X) (z : EnsemblePoint X A I K) :
    totalAt x (atom z) = 1 := by
  change eval 1 (∑ a, atom z x a) = 1
  have e (i) : (z.2 i).val.trace = 1 := (z.2 i).property.2
  simp only [atom,Fintype.sum_ite_eq',eval_def,Matrix.mul_one,box_trace,e,prod_const_one,
    Complex.one_re]

theorem Pass.assemble [Nonempty X] [Nonempty A] [Nonempty K]
    {T : Mat (H × (I → K))} (pass : Pass T)
    (ht : T.IsHermitian) (hn : T.trace = 1)
    {M : X → A → Mat H} (hm : Menu M) :
    Assembled (fun x a => induced T (M x a)) := by
  classical
  let S x a := induced T (M x a)
  let x₀ := Classical.arbitrary X
  let V := X → A → Mat (I → K)
  let _ : LocallyConvexSpace ℝ V := NormedSpace.toLocallyConvexSpace
  by_contra bad
  obtain ⟨L,u,hL,hs⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) atom_closed bad
  let F := u • totalAt x₀ - L.toLinearMap
  have ev : totalAt x₀ S = 1 := by
    change eval 1 (∑ a, induced T (M x₀ a)) = 1
    rw [← induced_sum,hm.total,eval_def,Matrix.mul_one,induced_one_trace,hn,Complex.one_re]
  have neg : F S < 0 := by
    simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ev,mul_one,sub_neg]
    exact hs
  have pos (z : EnsemblePoint X A I K) : 0 ≤ F (atom z) := by
    simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,total_atom,mul_one,
      sub_nonneg]
    exact (hL _ (subset_convexHull ℝ _ (Set.mem_range_self z))).le
  obtain ⟨G,hg,he⟩ := arrays_linear F
  have ok : ProductTest G := by
    intro d
    apply densities_suffice
    intro R
    have h := pos (d,R)
    rw [he _ (by
      intro x a
      unfold atom
      split
      · exact (box_psd (fun i => (R i).property.1)).isHermitian
      · exact isHermitian_zero)] at h
    rw [map_sum]
    refine h.trans_eq (sum_congr rfl fun x _ => ?_)
    rw [sum_eq_single (d x)]
    · simp [atom]
    · intro a _ ha; simp [atom,ha,eval_def]
    · simp
  apply neg.not_ge
  rw [he S (fun x a => induced_herm ht (hm.pos x a).isHermitian)]
  simpa only [cost,value_eval,S] using pass M G hm hg ok

end Werner.Steering
