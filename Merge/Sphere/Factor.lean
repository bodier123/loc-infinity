module

public import Merge.Sphere
public import Merge.Fresh
public import Werner.Adaptive

@[expose] public section
/-! Split the sphere prior along any choice of fresh sites. A joint Bob
test restricted in either set of variables is still a matrix test on the
other set. No restriction is placed on the matrix. -/
noncomputable section
open Finset
open scoped ComplexOrder ComplexConjugate
namespace Werner.Merge.Sphere
open Fresh
variable {n k m : ℕ} (e : Fin n ≃ Fin k ⊕ Fin m)
local instance : TopologicalSpace Seed := ⊥
local instance : DiscreteTopology Seed := ⟨rfl⟩

theorem mass_join (x : Samples k) (y : Samples m) :
    mass (join e x y) = mass x * mass y := by
  unfold mass
  rw [← Equiv.prod_comp e.symm (fun _ => weight), Fintype.prod_sum_type]

def embed (x : Samples k) : C(Samples m,Samples n) :=
  ⟨join e x,continuous_of_discreteTopology⟩

def independent : Split (law n) (law k) (law m) where
  join := embed e
  avg f := ⟨fun x => (law m).E (f.comp (embed e x)),continuous_of_discreteTopology⟩
  slice _ _ := rfl
  tower f := by
    simp only [law,Six.discrete_apply,ContinuousMap.coe_mk,ContinuousMap.comp_apply]
    rw [sum_join e (T:=Seed)]
    simp only [mass_join,mul_sum,mul_assoc,embed,ContinuousMap.coe_mk]

private theorem tensor_join (G : ∀ l, Site (Samples l) l) (g : Seed → Letter → Letter → ℂ)
    (hg : ∀ l s i j z, G l s i j z = g (z s) i j)
    (i j : Word k) (a b : Word m) (x : Samples k) (y : Samples m) :
    tensor (G n) (join e i a) (join e j b) (join e x y) =
    tensor (G k) i j x * tensor (G m) a b y := by
  simp only [tensor,ContinuousMap.prod_apply,hg]
  rw [← Equiv.prod_comp e.symm (fun s =>
    g (join e x y s) (join e i a s) (join e j b s)), Fintype.prod_sum_type]
  have hl {T : Type} (u : Fin k → T) (v : Fin m → T) (s : Fin k) :
      join e u v (e.symm (.inl s)) = u s := congrFun (congrArg Prod.fst (split_join e u v)) s
  have hr {T : Type} (u : Fin k → T) (v : Fin m → T) (s : Fin m) :
      join e u v (e.symm (.inr s)) = v s := congrFun (congrArg Prod.snd (split_join e u v)) s
  simp only [hl,hr]

private theorem expand_eval (G : ∀ l, Site (Samples l) l) (g : Seed → Letter → Letter → ℂ)
    (hg : ∀ l s i j z, G l s i j z = g (z s) i j)
    (M : Op n) (x : Samples k) (y : Samples m) :
    evalC (G n) M (join e x y) =
    ∑ i, ∑ j, ∑ a, ∑ b, M (join e i a) (join e j b) *
      (tensor (G k) j i x * tensor (G m) b a y) := by
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    sum_join e (T:=Letter),tensor_join e G g hg]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem response_effect (M : Op k) (N : Op m) (hm : M.IsHermitian)
    (x : Samples k) (y : Samples m) :
    response (alice n) (effect e M N) (join e x y) =
      response (alice k) M x * response (alice m) N y := by
  have a : evalC (alice n) (effect e M N) (join e x y) =
      evalC (alice k) M x * evalC (alice m) N y := by
    rw [expand_eval e alice K (by intros; rfl)]
    simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,effect_join]
    simp only [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  simp only [response,reC_eval,a,Complex.mul_re,
    eval_real (alice k) M hm (fun _ _ _ _ => K_star _ _ _) x,zero_mul,sub_zero]

def leftMatrix (D : Op n) (y : Samples m) : Op k :=
  fun i j => ∑ a, ∑ b, D (join e i a) (join e j b) * tensor (bob m) b a y

def rightMatrix (D : Op n) (x : Samples k) : Op m :=
  fun a b => ∑ i, ∑ j, D (join e i a) (join e j b) * tensor (bob k) j i x

theorem left_test (D : Op n) (x : Samples k) (y : Samples m) :
    testMap n D (join e x y) = testMap k (leftMatrix e D y) x := by
  change (evalC (bob n) _ _).re = (evalC (bob k) _ _).re
  rw [expand_eval e bob Q (by intros; rfl)]
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    leftMatrix,sum_mul,← mul_assoc]
  simp only [mul_right_comm (D _ _) (tensor (bob m) _ _ _)]

theorem right_test (D : Op n) (x : Samples k) (y : Samples m) :
    testMap n D (join e x y) = testMap m (rightMatrix e D x) y := by
  change (evalC (bob n) _ _).re = (evalC (bob m) _ _).re
  rw [expand_eval e bob Q (by intros; rfl)]
  simp only [evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    rightMatrix,sum_mul,← mul_assoc]
  have swap {U V : Type} [Fintype U] [Fintype V] (f : U → U → V → V → ℂ) :
      (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    have inner (i) : (∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ j, f i j a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    simp only [inner]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap]

end Werner.Merge.Sphere
