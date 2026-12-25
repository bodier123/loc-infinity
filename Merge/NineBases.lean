module

public import Merge.Rows

@[expose] public section
/-! Why the uniform 72-ray proposal cannot itself solve the common-row
condition. We assume the equal weights and the defining unbiased
overlaps with one of the nine bases. No classification is used. -/
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Werner.Merge

theorem one_born (M D : Op 1) :
    born M D = ((23*M.trace*D.trace - 3*(M*D).trace)/1448).re := by
  have u (i j : Word 1) : unitEntry (i default) (j default) = if i=j then 1 else 0 := by
    have e : i default = j default ↔ i=j := by
      constructor
      · intro h; funext k; rwa [Subsingleton.elim k (default:Fin 1)]
      · exact fun h => congrFun h _
    simp only [unitEntry,e]
  have t (i k j l : Word 1) :
      M i k * D j l * Wpow k l i j =
       (23*(if l=j then (if k=i then M i k * D j l else 0) else 0) -
        3*(if l=i then (if k=j then M i k * D j l else 0) else 0))/1448 := by
    rw [Wpow,Fintype.prod_unique,W,u,u,u,u]
    split_ifs <;> ring
  have factor (d : Prop) [Decidable d] (f : Word 1 → ℂ) :
      (∑ j, if d then f j else 0) = if d then ∑ j, f j else 0 := by
    by_cases h : d <;> simp [h]
  unfold born
  congr 1
  simp only [t,← sum_div,sum_sub_distrib,← mul_sum,sum_ite_eq',sum_ite_eq,
    mem_univ,ite_true,factor,sum_const_zero]
  simp only [← mul_sum,← sum_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  ring

theorem matched_basis (M : WordPOVM 1 Letter)
    (rank : ∀ i, (M.effects i).trace = 1 ∧ M.effects i * M.effects i = M.effects i) :
    ∑ i, born (M.effects i) (M.effects i) = 20/181 := by
  have h (i : Letter) : born (M.effects i) (M.effects i) = 20/1448 := by
    rw [one_born,(rank i).2,(rank i).1]
    norm_num
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Letter]

/-- A common-prior functional obeys every pointwise lower bound on the
scores, including the expected minimum. -/
theorem common_lower {Ω : Type} [TopologicalSpace Ω] (F : Frame Ω 1)
    (M : WordPOVM 1 Letter) (hx : Exact F M) (b : C(Ω,ℝ))
    (hb : ∀ i z, b z ≤ observable F (M.effects i) z) :
    F.μ.E b ≤ ∑ i, born (M.effects i) (M.effects i) := by
  obtain ⟨J,hJ⟩ := hx
  let h := fun i => observable F (M.effects i)
  have e : h ∈ tests F Letter := fun i _ => ⟨M.effects i,rfl⟩
  have hh : J.law h = ∑ i, born (M.effects i) (M.effects i) := by
    rw [hJ h e]
    change F.μ.E (∑ i, signed F M i * h i) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => (signed_identity F _ _ (M.pos i).isHermitian).symm
  have s := J.positive (h - fun _ => b) (fun i z => sub_nonneg.mpr (hb i z))
  rw [map_sub,J.marginal,hh] at s
  exact sub_nonneg.mp s

abbrev Nine := Fin 9 × Letter

theorem nine_bases_fail (F : Frame Nine 1)
    (uniform : ∀ f : C(Nine,ℝ), F.μ.E f = (∑ z, f z)/72)
    (M : WordPOVM 1 Letter) (rank : ∀ i, (M.effects i).trace = 1 ∧ M.effects i * M.effects i = M.effects i)
    (a : Fin 9) (unbiased : ∀ (i : Letter) (z : Nine), z.1 ≠ a →
      observable F (M.effects i) z = 1/8) : ¬ Exact F M := by
  let b : C(Nine,ℝ) := ⟨fun z => if z.1 = a then 0 else 1/8,continuous_of_discreteTopology⟩
  have low (i : Letter) (z : Nine) : b z ≤ observable F (M.effects i) z := by
    change (if z.1 = a then (0:ℝ) else 1/8) ≤ _
    split
    · exact bob_nonnegative _ _ (M.pos i) _
    next h => exact (unbiased i z h).ge
  have mean : F.μ.E b = 1/9 := by
    have f (z : Nine) : b z = 1/8 - if z.1=a then 1/8 else 0 := by
      change (if z.1 = a then (0:ℝ) else 1/8) = _
      split <;> ring
    rw [uniform,Fintype.sum_prod_type]
    simp only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_ite_eq',mem_univ,ite_true]
    norm_num [Letter]
  intro ok
  have t := common_lower F M ok b low
  rw [matched_basis M rank,mean] at t
  norm_num at t

end Werner.Merge
