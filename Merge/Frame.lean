module

public import Merge.Moments

@[expose] public section
/-! Explicit frames with finite, setting-independent priors. -/
noncomputable section
open Finset
namespace Werner.Merge.Six

def μ : Mean Seed := discrete atom (fun z => scale_nn z.1.1) atom_sum
def rays : Rays Seed 1 := fun _ i => ⟨fun z => ray z i,continuous_of_discreteTopology⟩
def frame : Frame Seed 1 where
  μ := μ
  v := rays
  unit _ z := unit z
  first _ i k := (discrete_complex _ _ _ _).trans (avg_first i k)
  second _ i k j l := (discrete_complex _ _ _ _).trans (avg_second i k j l)
  product := by intro i k j l; simp only [Fintype.prod_unique]

variable {n : ℕ}
abbrev BlockSeed (n : ℕ) := Fin n → Seed
def jointWeight (z : BlockSeed n) := ∏ k, atom (z k)
theorem joint_sum (n : ℕ) : ∑ z : BlockSeed n, jointWeight z = 1 := by
  unfold jointWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) z => atom z)]
  simp [atom_sum]

def prior (n : ℕ) : Mean (BlockSeed n) :=
  discrete jointWeight (fun z => prod_nonneg fun k _ => scale_nn (z k).1.1) (joint_sum n)

theorem independent (f : Fin n → Seed → ℂ) :
    (∑ z : BlockSeed n, (jointWeight z:ℂ) * ∏ k, f k (z k)) = ∏ k, avg (f k) := by
  simp only [jointWeight,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun k z => (atom z:ℂ) * f k z)).symm

private theorem one_marginal {Z : Type} [Fintype Z] (w : Z → ℝ) (hw : ∑ z, w z = 1)
    (k : Fin n) (f : Z → ℂ) :
    (∑ z : Fin n → Z, ((∏ s, w (z s) : ℝ) : ℂ) * f (z k)) = ∑ z, (w z:ℂ) * f z := by
  have t := Fintype.prod_sum (fun i z => (w z:ℂ) * if i=k then f z else 1)
  have e (i : Fin n) : (∑ z, (w z:ℂ) * if i=k then f z else 1) =
      if i=k then ∑ z, (w z:ℂ) * f z else 1 := by
    by_cases eq : i=k
    · simp [eq]
    · simp [eq,← Complex.ofReal_sum,hw]
  simpa only [e,prod_mul_distrib,Complex.ofReal_prod,prod_ite_eq',mem_univ,ite_true] using t.symm

theorem marginal (k : Fin n) (f : Seed → ℂ) :
    (∑ z : BlockSeed n, (jointWeight z:ℂ) * f (z k)) = avg f :=
  one_marginal atom atom_sum k f

def wordRays (n : ℕ) : Rays (BlockSeed n) n :=
  fun k i => ⟨fun z => ray (z k) i,continuous_of_discreteTopology⟩

theorem moment_product (n : ℕ) (i k j l : Word n) :
    (prior n).complex (∏ s, kernel (wordRays n) s (i s) (k s) *
      projector (wordRays n) s (j s) (l s)) =
    ∏ s, (prior n).complex (kernel (wordRays n) s (i s) (k s) *
      projector (wordRays n) s (j s) (l s)) := by
  let f (s : Fin n) (z : Seed) := (kernel rays 0 (i s) (k s) *
      projector rays 0 (j s) (l s)) z
  have eval (g : C(BlockSeed n,ℂ)) :
      (prior n).complex g = ∑ z, (jointWeight z:ℂ) * g z :=
    discrete_complex jointWeight (fun z => prod_nonneg fun k _ => scale_nn (z k).1.1)
      (joint_sum n) g
  simp only [eval,ContinuousMap.prod_apply]
  exact (independent f).trans (prod_congr rfl fun s _ => (marginal s (f s)).symm)

/-- A concrete frame at every copy count. Success of the positive
response construction is established separately for one copy. -/
def finiteFrame (n : ℕ) : Frame (BlockSeed n) n where
  μ := prior n
  v := wordRays n
  unit s z := unit (z s)
  first s i k := (discrete_complex _ _ _ _).trans
    ((marginal s (fun z => entry z i k)).trans (avg_first i k))
  second s i k j l := (discrete_complex _ _ _ _).trans
    ((marginal s (fun z => entry z i k * entry z j l)).trans (avg_second i k j l))
  product := moment_product n

theorem frames_exist (n : ℕ) : Nonempty (Frame (BlockSeed n) n) := ⟨finiteFrame n⟩

end Werner.Merge.Six
