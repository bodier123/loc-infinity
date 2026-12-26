module

public import Werner.GameCost

@[expose] public section
/-!
Page 5. All comparisons are at the score level. Inputs are a common law
and bounds on the individual terms, with no joint optimizer assumed.
-/
noncomputable section
open Finset
namespace Werner.Swap

variable {Ω X Y A B J : Type} [TopologicalSpace Ω] [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [Fintype J] [Nonempty A] [Nonempty B]

def top (h : A → C(Ω,ℝ)) : C(Ω,ℝ) := univ.sup' univ_nonempty h

def split (w : J → ℝ) (H : J → A → C(Ω,ℝ)) (a : A) : C(Ω,ℝ) :=
  ∑ j, w j • H j a

def conflict (μ : Mean Ω) (w : J → ℝ) (H : J → A → C(Ω,ℝ)) : ℝ :=
  (∑ j, w j * μ.E (top (H j))) - μ.E (top (split w H))

theorem conflict_nonneg (μ : Mean Ω) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (H : J → A → C(Ω,ℝ)) : 0 ≤ conflict μ w H := by
  have he : top (split w H) ≤ ∑ j, w j • top (H j) := by
    apply ContinuousMap.le_def.mpr
    intro z
    rw [top,ContinuousMap.sup'_apply]
    apply sup'_le
    intro a _
    simp only [split,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw _)
    exact (ContinuousMap.le_def.mp (le_sup' (H j) (mem_univ a))) z
  simpa only [conflict,sub_nonneg,map_sum,map_smul,smul_eq_mul] using μ.mono he

theorem page_five (μ : Mean Ω) (w q : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (H : J → A → C(Ω,ℝ)) (δ : ℝ)
    (h : ∀ j, q j ≤ μ.E (top (H j)) + δ) :
    (∑ j, w j*q j) - μ.E (top (split w H)) ≤
      (∑ j, w j)*δ + conflict μ w H := by
  have hs := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hs
  unfold conflict
  linarith only [hs]

/-- An answer-independent part cancels when its two averages agree. The
signed approximation error can have either sign. -/
theorem change_menu {q L q' L' fee err : ℝ}
    (h : q' - L' ≤ fee) (he : (q-q')+(L'-L) ≤ err) : q - L ≤ fee + err := by
  linarith

/-- Questions already include the input probability in g, as in Werner.Bell. -/
theorem game_bound (P g : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    {t ε c : ℝ} (f : X → ℝ)
    (target : (8+t)/9 ≤ score P g + ε)
    (rows : ∀ x, rowScore P g x - μ.E (best R g x) ≤ f x)
    (classical : ClassicalBound g c) : (8+t)/9 - ∑ x, f x ≤ c + ε := by
  have hc : ∑ x, μ.E (best R g x) ≤ c := by
    rw [← map_sum]
    apply le_trans _ (μ.const c).le
    apply μ.mono
    apply ContinuousMap.le_def.mpr
    intro z
    rw [ContinuousMap.sum_apply]
    exact best_le R g c classical z
  have hh := sum_le_sum (s:=univ) (fun x _ => rows x)
  rw [sum_sub_distrib] at hh
  unfold score at target
  linarith only [hh,hc,target]

/-- The raw conflict alone can be large for a chosen decomposition. -/
theorem two_opposed_choices {a b : ℝ} :
    (max a b + max b a) - max (a+b) (b+a) = |a-b| := by
  rw [add_comm b a,max_self,max_comm b a]
  rcases le_total a b with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

end Werner.Swap
