module

public import Solution.Steering.Frame
public import Solution.Steering.Recorded

/-!
# Posteriors of a product measurement on an arbitrary joint state

Even if all other records are used to choose the weight, a register
which was not consulted still gives the statistics of a positive matrix.
-/

@[expose] public noncomputable section
open Finset Matrix
open Function (update update_self update_of_ne)
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_psd slot)
open Probes (eval eval_def)
open Matching (Prob)

variable {I O H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype O] [DecidableEq O] [Nonempty O]

private theorem resample (p f : (I → O) → ℝ) (i : I) (o : O)
    (hf : ∀ u v, (∀ j, j ≠ i → u j = v j) → f u = f v) :
    (∑ u, p u * f u * if u i = o then (1:ℝ) else 0) =
    ∑ u, (f u / Fintype.card O) * p (update u i o) := by
  let e (z : (I → O) × O) := (update z.1 i z.2,z.1 i)
  have he : Function.Involutive e := by
    intro z
    simp [e]
  let g (z : (I → O) × O) := p z.1 * f z.1 * if z.1 i = o then (1:ℝ) else 0
  have eq := Fintype.sum_equiv he.toPerm (fun z => g (e z)) g (fun _ => rfl)
  have ef (u : I → O) (a) : f (update u i a) = f u :=
    hf _ _ (fun _ h => update_of_ne h _ _)
  simp only [Fintype.sum_prod_type,g,e,update_self,ef,mul_ite,mul_one,mul_zero,
    Fintype.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul] at eq
  apply mul_left_cancel₀ (show (Fintype.card O : ℝ) ≠ 0 by positivity)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Eq.trans ?_ (eq.symm.trans ?_)
  · simp only [mul_ite,mul_one,mul_zero]
  · exact sum_congr rfl fun u _ => by field_simp

namespace Frame
variable {P : O → Mat H} (h : Frame P)

def physical {H O : Type} [Fintype H] (P : O → Mat H) (q : O → ℝ) : Prop :=
  ∃ R : Mat H, R.PosSemidef ∧ ∀ o, q o = eval R (P o)

def law {H O I : Type} [Fintype H] [Fintype I] [DecidableEq I]
    (P : O → Mat H) (R : Mat (I → H)) (u : I → O) :=
  eval R (box (P ∘ u))

include h

omit [Nonempty O] [DecidableEq O] in
theorem prob {R : Mat (I → H)} (hr : R.PosSemidef) (ht : R.trace = 1) :
    Prob (law P R) := by
  refine ⟨fun u => eval_pos hr (box_psd (fun i => h.pos (u i))),?_⟩
  unfold law
  rw [← map_sum,h.full.total,eval_def,Matrix.one_mul,ht,Complex.one_re]

theorem conditional {R : Mat (I → H)} (hr : R.PosSemidef) :
    Record.Conditional (law P R) (physical P) := by
  intro i f hf e
  let L : Mat H →ₗ[ℝ] ℝ := ∑ u : I → O, (f u / Fintype.card O) •
    ((eval R).comp (slot (P ∘ u) i))
  obtain ⟨Q,hq,eq⟩ := h.represent L
  have pos (M : Mat H) (hm : M.PosSemidef) : 0 ≤ L M := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    refine sum_nonneg fun u _ => mul_nonneg (div_nonneg (hf u) (by positivity)) (eval_pos hr ?_)
    change (box (update (P ∘ u) i M)).PosSemidef
    refine box_psd fun j => ?_
    by_cases hji : j = i
    · rwa [hji,update_self]
    rw [update_of_ne hji]
    exact h.pos _
  refine ⟨Q,(psd_iff_eval hq).mpr (fun M hm => ?_),fun o => ?_⟩
  · rw [eval_comm,eq _ hm.isHermitian]
    exact pos M hm
  dsimp only
  rw [resample (law P R) f i o e,eq _ (h.pos _).isHermitian]
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,law]
  refine sum_congr rfl fun u _ => ?_
  have hu : P ∘ update u i o = update (P ∘ u) i (P o) := by
    funext j
    by_cases hji : j = i
    · simp [hji]
    simp [update_of_ne hji]
  rw [hu]
  rfl

end Frame
end Werner.Steering
