module

public import Solution.Matching.Change
public import Solution.Matching.Decode
public import Solution.Matching.Detector

/-!
# Rotating the measurement and changing scores in each port

The setting includes all local rotations. It suffices to verify a
single-port average of operator-valued scores.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace Werner.Matching.Game
open Exclusion (Mat box box_mul box_one)
open Spin.Detector (mean_apply mul_mean mean_mul)

variable {H X Y C L Z : Type} {k : ℕ} [Fintype H] [DecidableEq H]
  [Fintype X] [Fintype Y] [Fintype L] [Fintype Z]

def twist (U : Z → Mat H) (M : Menu k X Y H) : Menu k ((Fin k → Z) × X) Y H :=
  fun ⟨z,x⟩ y => box (U ∘ z) * M x y * (box (U ∘ z))ᴴ

omit [Fintype H] [DecidableEq H] in
theorem box_adj (U : Fin k → Mat H) : (box U)ᴴ = box (fun i => (U i)ᴴ) := by
  ext i j : 1
  simp [box,star_prod]

omit [Fintype H] [DecidableEq H] in
theorem mat_pair {K : Type} [Fintype K] (f : K × X → Mat H) :
    (𝔼 w, f w) = 𝔼 z, 𝔼 x, f (z,x) := by
  ext i j : 1
  simp only [mean_apply,avg_pair]

variable {M : Menu k X Y H} {A : L → Mat H} {F : Score k X Y L}

omit [Fintype H] [Fintype L] in
theorem Decodes.op (h : Decodes F M A) (c : Fin k → L) :
    (𝔼 x, ∑ y, F x y c • M x y) = box (A ∘ c) := by
  ext i j : 1
  simp only [mean_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,h.mean]

def port (U : Z → Mat H) (A : L → Mat H) (D : Change Z C L) (z : Z) (c : C) : Mat H :=
  ∑ l, D z c l • (U z * A l * (U z)ᴴ)

omit [Fintype Z] in
theorem Decodes.fixed (h : Decodes F M A) (U : Z → Mat H) (D : Change Z C L)
    (z : Fin k → Z) (c : Fin k → C) :
    (𝔼 x, ∑ y, change D F (z,x) y c • twist U M (z,x) y) =
      box (fun i => port U A D (z i) (c i)) := by
  have term (x : X) (y : Y) :
      change D F (z,x) y c • twist U M (z,x) y =
      ∑ a : Fin k → L, (∏ i, D (z i) (c i) (a i)) •
        (box (U ∘ z) * (F x y a • M x y) * (box (U ∘ z))ᴴ) := by
    simp only [change,combine,twist,Finset.sum_smul,Matrix.mul_smul,Matrix.smul_mul,
      smul_smul,mul_comm]
  simp only [term,sum_comm (s:=(univ : Finset Y)) (t:=(univ : Finset (Fin k → L))),
    expect_sum_comm univ (univ : Finset (Fin k → L)),← Finset.smul_sum,
    ← Matrix.sum_mul,← Matrix.mul_sum,← smul_expect,← mean_mul,← mul_mean,h.op,
    box_adj,box_mul]
  ext i j : 1
  simp only [port,box,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_prod,
    Fintype.prod_sum,prod_mul_distrib,Function.comp_apply]

theorem Decodes.rotate (h : Decodes F M A)
    {U : Z → Mat H} (hu : ∀ z, U z * (U z)ᴴ = 1)
    {D : Change Z C L} {B : C → Mat H}
    (hb : ∀ c, (𝔼 z, port U A D z c) = B c) :
    Decodes (change D F) (twist U M) B := by
  refine ⟨fun ⟨z,x⟩ y => (h.pos x y).mul_mul_conjTranspose_same _,
    fun ⟨z,x⟩ => ?_,fun c i j => ?_⟩
  · simp only [twist,← Matrix.sum_mul,← Matrix.mul_sum,h.total,Matrix.mul_one,
      box_adj,box_mul,Function.comp_apply,hu,box_one]
  have e : (𝔼 w, ∑ y, change D F w y c • twist U M w y) = box (B ∘ c) := by
    rw [mat_pair]
    simp only [h.fixed]
    ext i j : 1
    rw [mean_apply]
    simp only [box,Function.comp_apply,← hb,mean_apply]
    exact avg_prod (fun a z => port U A D z (c a) (i a) (j a))
  simpa only [mean_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul] using
    congrArg (fun T : Mat (Fin k → H) => T i j) e

end Werner.Matching.Game
