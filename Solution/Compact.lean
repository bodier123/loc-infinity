module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Compactness of finite mixtures

Carathéodory reduces the hull of a compact range to a finite union of
continuous images of compact spaces.
-/
@[expose] public noncomputable section
open Finset
namespace Werner.Triad

theorem closed_hull {A E : Type} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : A → E} (hf : Continuous f) : IsClosed (convexHull ℝ (Set.range f)) := by
  let d := Module.finrank ℝ E
  let bary (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → A)) :=
    ∑ i, p.1.val i • f (p.2 i)
  have hc (n : ℕ) : Continuous (bary n) := by
    unfold bary
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        (hf.comp ((continuous_apply i).comp continuous_snd))
  have eq : convexHull ℝ (Set.range f) =
      ⋃ n : Fin (d+2), Set.range (bary n.val) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι,_,z,w,hz,hi,hw,hw',he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have h : Fintype.card ι ≤ d+1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
      have pre (i) : ∃ a, f a = z i := hz (Set.mem_range_self i)
      choose a ha using pre
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le h⟩,
        (⟨fun j => w (e j),fun j => (hw _).le,(Equiv.sum_comp e w).trans hw'⟩,
         fun j => a (e j)),?_⟩
      change ∑ j, w (e j) • f (a (e j)) = x
      simp_rw [ha]
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    · refine Set.iUnion_subset fun n x hx => ?_
      obtain ⟨⟨w,a⟩,rfl⟩ := hx
      exact mem_convexHull_of_exists_fintype w.val (fun i => f (a i)) w.property.1
        w.property.2 (fun i => Set.mem_range_self _) rfl
  rw [eq]
  exact (isCompact_iUnion (fun n : Fin (d+2) => isCompact_range (hc n.val))).isClosed

end Werner.Triad
