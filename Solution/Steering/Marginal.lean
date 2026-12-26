module

public import Solution.Steering.Pad
public import Solution.Steering.Tests

/-!
# The marginal of a list of local measurements
-/

@[expose] public noncomputable section
open Finset Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Werner.Steering
open Exclusion (Mat box box_psd box_one copies value)
open Matching (plant plant_apply plant_outside)

variable {I J X A H K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq H] [DecidableEq K] [Fintype H] [Fintype K] [Fintype A] [DecidableEq A]

def listMenu {I X A H : Type} [Fintype I] (M : X → A → Mat H)
    (x : I → X) (a : I → A) := box (fun i => M (x i) (a i))

omit [DecidableEq A] in
theorem Menu.list {M : X → A → Mat H} (hm : Menu M) :
    Menu (listMenu (I:=I) M) := by
  refine ⟨fun _ _ => box_psd fun _ => hm.pos _ _,fun x => ?_⟩
  unfold listMenu
  rw [← box_sum (fun i a => M (x i) a)]
  simp only [hm.total,box_one]

omit [DecidableEq J] [Fintype H] in
theorem list_marginal {M : X → A → Mat H} (hm : Menu M)
    {s : J → I} (hs : Function.Injective s) (x : I → X) (b : J → A) :
    (∑ a : I → A, if a ∘ s = b then listMenu M x a else 0) =
      pad s (listMenu M (x ∘ s) b) := by
  classical
  let t := plant s (fun _ => none) (some ∘ b)
  let V (i : I) (a : A) := if t i = none ∨ t i = some a then M (x i) a else 0
  have ht (j) : t (s j) = some (b j) := plant_apply hs _ _ _
  have e (a : I → A) : (∀ i, t i = none ∨ t i = some (a i)) ↔ a ∘ s = b := by
    constructor
    · intro h
      funext j
      simpa [ht] using (h (s j)).resolve_left (by simp [ht]) |>.symm
    · intro ha i
      by_cases h : ∃ j, s j = i
      · obtain ⟨j,rfl⟩ := h
        exact Or.inr ((ht j).trans (congrArg some (congrFun ha.symm j)))
      exact Or.inl (plant_outside _ _ h)
  have h (a : I → A) :
      (if a ∘ s = b then listMenu M x a else 0) = box (fun i => V i (a i)) := by
    ext u v : 1
    simp only [V,box,listMenu,Matrix.ite_apply,Matrix.zero_apply,Fintype.prod_ite_zero,e]
  simp only [h]
  rw [← box_sum V,listMenu,pad_box hs]
  congr 1
  funext i
  by_cases hi : ∃ j, s j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [plant_apply hs]
    simp [V,ht]
  rw [plant_outside _ _ hi]
  have hi' : t i = none := plant_outside _ _ hi
  simp only [V,hi',true_or,if_true,hm.total]

theorem list_payoff {M : X → A → Mat H} (hm : Menu M)
    {s : J → I} (hs : Function.Injective s) (x : I → X) {T : Mat (H × K)}
    (ht : T.trace = 1) (N : Mat (J → K)) (f : (J → A) → ℝ) :
    (∑ a, (value (copies I T) (listMenu M x a) (pad s N)).re * f (a ∘ s)) =
    ∑ b, (value (copies J T) (listMenu M (x ∘ s) b) N).re * f b := by
  let L := Exclusion.bilinear (copies I T)
  have e (b : J → A) :
      (value (copies J T) (listMenu M (x ∘ s) b) N).re =
      ∑ a : I → A, if a ∘ s = b then (value (copies I T) (listMenu M x a) (pad s N)).re
        else 0 := by
    rw [← value_pad hs ht,← list_marginal hm hs]
    change (L _ (pad s N)).re = _
    simp only [map_sum,LinearMap.sum_apply,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    split
    · rfl
    · simp
  simp only [e,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [ite_mul]

end Werner.Steering
