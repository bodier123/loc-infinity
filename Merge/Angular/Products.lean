import Merge.Angular.Operators

/-! Independent one-site measurements can be coarse-grained to the event
that every site answered true. These lemmas use an arbitrary finite seed
type, so they also apply to the older Frame construction. -/

noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Lending.Angular
variable {n : ℕ}

def wordOp (M : Fin n → Op 1) : Op n :=
  fun i j => ∏ k, M k (fun _ => i k) (fun _ => j k)

open scoped MatrixOrder in
theorem word_pos (M : Fin n → Op 1) (h : ∀ k, (M k).PosSemidef) :
    (wordOp M).PosSemidef := by
  choose B e using fun k => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h k).nonneg
  apply Matrix.nonneg_iff_posSemidef.mp
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨wordOp B,?_⟩
  ext i j : 1
  have p (k : Fin n) : M k (fun _ => i k) (fun _ => j k) =
      ∑ a : Letter, star (B k (fun _ => a) (fun _ => i k)) * B k (fun _ => a) (fun _ => j k) := by
    rw [e k,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Letter)
    intro a
    have z : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Subsingleton.elim _ i)
    change star (B k a _) * B k a _ =
      star (B k (fun _ => a 0) _) * B k (fun _ => a 0) _
    rw [z]
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  simp only [wordOp,p,Fintype.prod_sum,Matrix.conjTranspose_apply,star_prod,prod_mul_distrib]

private theorem word_sum (M : WordPOVM 1 Bool) (n : ℕ) :
    ∑ f : Fin n → Bool, wordOp (fun k => M.effects (f k)) = 1 := by
  ext i j : 1
  simp only [Matrix.sum_apply,wordOp]
  rw [← Fintype.prod_sum (fun k b => M.effects b (fun _ => i k) (fun _ => j k)), Matrix.one_apply]
  have e (a b : Letter) : (∑ t, M.effects t (fun _ => a) (fun _ => b)) = if a=b then 1 else 0 := by
    rw [← Matrix.sum_apply,M.sum_eq_one,Matrix.one_apply]
    simp only [show ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b from
      ⟨fun h => congrFun h 0, fun h => by rw [h]⟩]
  simp only [e]
  by_cases t : i = j
  · subst j; simp
  · obtain ⟨k,h⟩ := Function.ne_iff.mp t
    rw [if_neg t]
    exact prod_eq_zero (mem_univ k) (if_neg h)

private theorem psd_sum {ι : Type} (s : Finset ι) (f : ι → Op n) (h : ∀ i, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

def allYes (M : WordPOVM 1 Bool) (n : ℕ) : WordPOVM n Bool :=
  POVM.ofMatrices (fun b => if b then wordOp (n:=n) (fun _ => M.effects true) else 1 - wordOp (n:=n) (fun _ => M.effects true))
    (by
      intro b
      cases b
      · let f := fun _ : Fin n => true
        let Q := fun g : Fin n → Bool => wordOp (fun k => M.effects (g k))
        have e : (∑ g ∈ univ.erase f, Q g) + Q f = 1 :=
          (sum_erase_add _ _ (mem_univ f)).trans (word_sum M n)
        change (1 - Q f).PosSemidef
        rw [← eq_sub_of_add_eq e]
        exact psd_sum _ Q fun g => word_pos _ fun k => M.pos (g k)
      · exact word_pos _ fun _ => M.pos true)
    (by simp [Fintype.sum_bool])

variable {S : Type} [TopologicalSpace S]

theorem word_response (L : Site S 1) (R : Site (Fin n → S) n)
    (hr : ∀ i a b z, R i a b z = L 0 a b (z i))
    (ht : ∀ k a b s, conj (L k a b s) = L k b a s)
    (M : Fin n → Op 1) (hM : ∀ i, (M i).IsHermitian) (z : Fin n → S) :
    response R (wordOp M) z = ∏ i, response L (M i) (z i) := by
  have site (k) : (response L (M k) (z k) : ℂ) =
      ∑ a : Letter, ∑ b : Letter, M k (fun _ => a) (fun _ => b) * L 0 b a (z k) := by
    have e : (response L (M k) (z k) : ℂ) = evalC L (M k) (z k) := by
      apply Complex.ext
      · rfl
      · exact (eval_real L _ (hM k) ht _).symm
    rw [e]
    simp only [evalC, tensor, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      Fintype.prod_unique, smul_eq_mul]
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Letter)
    intro a
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Letter)
    intro b
    have u (v : Word 1) : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) Letter) v) = v :=
      funext fun i => congrArg v (Subsingleton.elim (default:Fin 1) i)
    rw [u a,u b]
    rfl
  have e : evalC R (wordOp M) z = ((∏ i, response L (M i) (z i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [site,evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      wordOp,tensor,ContinuousMap.prod_apply,hr,← prod_mul_distrib]
    rw [Fintype.prod_sum (fun i a => ∑ b : Letter,
      M i (fun _ => a) (fun _ => b) * L 0 b a (z i))]
    apply sum_congr rfl
    intro a _
    exact (Fintype.prod_sum (fun i b => M i (fun _ => a i) (fun _ => b) * L 0 b (a i) (z i))).symm
  exact (congrArg Complex.re e).trans (Complex.ofReal_re _)

end Werner.Merge.Lending.Angular
