module

public import Merge.Lending

/-! Tensoring the two labs' effects and Bob's tests with an identity
ignores the first site. The pooled and pairwise expressions and the
observed behavior are unchanged. -/

@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Werner.Merge.Lending.Padding
variable {n : ℕ} {A : Type} [Fintype A]

private theorem split_sum {S R : Type} [Fintype S] [AddCommMonoid R]
    (F : (Fin (n+1) → S) → R) :
    (∑ z, F z) = ∑ s : S, ∑ z : Fin n → S, F (Fin.cons s z) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S)) F,Fintype.sum_prod_type]
  rfl

def op (M : Op n) : Op (n+1) :=
  fun i j => if i 0 = j 0 then M (Fin.tail i) (Fin.tail j) else 0

private theorem entry (M : Op n) (a b : Letter) (i j : Word n) :
    op M (Fin.cons a i) (Fin.cons b j) = if a=b then M i j else 0 := by
  simp [op]

theorem positive {M : Op n} (h : M.PosSemidef) : (op M).PosSemidef := by
  obtain ⟨B,rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp h
  apply posSemidef_iff_eq_conjTranspose_mul_self.mpr
  refine ⟨op B,?_⟩
  ext i j : 1
  obtain ⟨⟨a,i⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Letter)).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Letter)).surjective j
  change op _ (Fin.cons a i) (Fin.cons b j) = ((op B)ᴴ * op B) (Fin.cons a i) (Fin.cons b j)
  rw [entry, Matrix.mul_apply,Matrix.mul_apply, split_sum, sum_eq_single_of_mem a (mem_univ a)]
  · by_cases e : a=b
    · subst b
      simp [Matrix.mul_apply,entry]
    · simp [entry,e]
  · intro k _ ne
    simp [entry,ne]

def measurement (M : POVM n A) : POVM (n+1) A where
  op a := op (M.op a)
  positive a := positive (M.positive a)
  total := by
    ext i j : 1
    rw [Matrix.sum_apply]
    by_cases e : i 0 = j 0
    · have k : Fin.tail i = Fin.tail j ↔ i = j := by
        constructor
        · intro h
          funext s
          cases s using Fin.cases with
          | zero => exact e
          | succ t => exact congrFun h t
        · rintro rfl; rfl
      simp only [op,if_pos e,← Matrix.sum_apply,M.total,Matrix.one_apply,k]
    · have ne : i ≠ j := by rintro rfl; exact e rfl
      simp [op,e,Matrix.one_apply,ne]

private def eval (L : SiteSeed → Letter → Letter → ℂ) (M : Op n) (z : Seeds n) :=
  ∑ i, ∑ j, M i j * ∏ k, L (z k) (j k) (i k)

private theorem eval_cons (L : SiteSeed → Letter → Letter → ℂ)
    (ht : ∀ s, ∑ a, L s a a = 1) (M : Op n) (s : SiteSeed) (z : Seeds n) :
    eval L (op M) (Fin.cons s z) = eval L M z := by
  have part (a : Letter) (i : Word n) :
      (∑ j, op M (Fin.cons a i) j * ∏ k, L ((Fin.cons s z : Seeds (n+1)) k) (j k) ((Fin.cons a i : Word (n+1)) k)) =
        L s a a * ∑ j, M i j * ∏ k, L (z k) (j k) (i k) := by
    rw [split_sum, sum_eq_single_of_mem a (mem_univ a)]
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [entry, if_true, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    · intro b _ ne
      simp [entry,Ne.symm ne]
  rw [eval,split_sum]
  simp only [part, ← mul_sum, ← sum_mul, ht, one_mul, eval]

theorem alice_cons (M : Op n) (s : SiteSeed) (z : Seeds n) :
    response (alice (n+1)) (op M) (Fin.cons s z) = response (alice n) M z := by
  simp only [response, reC_eval, evalC, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, tensor, ContinuousMap.prod_apply]
  exact congrArg Complex.re (eval_cons K K_unit M s z)

theorem bob_cons (M : Op n) (s : SiteSeed) (z : Seeds n) :
    response (bob (n+1)) (op M) (Fin.cons s z) = response (bob n) M z := by
  simp only [response, reC_eval, evalC, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, tensor, ContinuousMap.prod_apply]
  exact congrArg Complex.re (eval_cons Q Q_unit M s z)

theorem mean (g : C(Seeds (n+1),ℝ)) (f : C(Seeds n,ℝ))
    (h : ∀ s z, g (Fin.cons s z) = f z) : (law (n+1)).E g = (law n).E f := by
  rw [law,law,Six.discrete_apply,Six.discrete_apply,split_sum]
  simp only [mass, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,h,
    mul_assoc,← mul_sum,← sum_mul,weight_sum,one_mul]

def pull (r : ListFn (Seeds n) A) : ListFn (Seeds (n+1)) A :=
  fun a => ⟨fun z => r a (Fin.tail z), continuous_of_discreteTopology⟩

omit [Fintype A] in
theorem test {r : ListFn (Seeds n) A} (hr : r ∈ testSpace n A) :
    pull r ∈ testSpace (n+1) A := by
  intro a _
  obtain ⟨D,e⟩ := hr a (Set.mem_univ _)
  refine ⟨op D,?_⟩
  ext z
  obtain ⟨⟨s,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => SiteSeed)).surjective z
  change response (bob (n+1)) (op D) (Fin.cons s z) = r a (Fin.tail (Fin.cons s z : Seeds (n+1)))
  rw [bob_cons,Fin.tail_cons,← e]; rfl

theorem pooled (M : POVM n A) (r : ListFn (Seeds n) A) :
    (law (n+1)).E (signedTotal (signedRow (measurement M)) (pull r)) =
      (law n).E (signedTotal (signedRow M) r) := by
  apply mean
  intro s z
  simp only [signedTotal, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
    ContinuousMap.abs_apply, ContinuousMap.sub_apply, signedRow,measurement,alice_cons,pull,
    ContinuousMap.coe_mk,Fin.tail_cons]

theorem pairs (h : PairSafe (n+1)) : PairSafe n := by
  intro M N D hm hn
  have e : total (op M) (op N) (op D) = total M N D := by
    rw [total,total,← pair_eq,← pair_eq]
    apply mean
    intro s z
    simp only [ContinuousMap.mul_apply,ContinuousMap.abs_apply,alice_cons,bob_cons]
  rw [← e]
  exact h _ _ _ (positive hm) (positive hn)

theorem local_step (h : AllMeasurementsLocal (n+1)) : AllMeasurementsLocal n := by
  intro X Y A B _ _ _ _ _ _ M D
  have e : experiment (fun x => measurement (M x)) (fun y => measurement (D y)) =
      experiment M D := by
    funext ⟨x,a,y,b⟩
    change born (op ((M x).op a)) (op ((D y).op b)) = born ((M x).op a) ((D y).op b)
    rw [reproduce _ _ (positive ((M x).positive a)).isHermitian,
      reproduce _ _ ((M x).positive a).isHermitian]
    apply mean
    intro s z
    simp only [ContinuousMap.mul_apply,alice_cons,bob_cons]
  rw [← e]
  exact h _ _

end Werner.Merge.Lending.Padding
