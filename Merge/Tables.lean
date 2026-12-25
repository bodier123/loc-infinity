module

public import Werner.SwapLimit

@[expose] public section
/-! The audit, pp. 11–12. A finite coupling gives two complete Alice
tables against the same Bob table on every draw. The classical gain
offsets the row error from the prefix estimate. No assertion of
optimality of this coupling, nor an existence claim about good tables. -/
noncomputable section
open Finset
namespace Werner.Merge
variable {X Y A B I Ω : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype I] [TopologicalSpace Ω]

structure Coupling (X Y A B I : Type) [Fintype I] where
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  left : I → X → A
  right : I → X → A
  bob : I → Y → B

namespace Coupling
variable (C : Coupling X Y A B I) (g : Behavior X Y A B)
def first (i : I) := score (deterministic (C.left i,C.bob i)) g
def second (i : I) := score (deterministic (C.right i,C.bob i)) g
def spread := ∑ i, C.w i * |C.first g i-C.second g i|
def loss₁ (ref : ℝ) := ref - ∑ i, C.w i * C.first g i
def loss₂ (ref : ℝ) := ref - ∑ i, C.w i * C.second g i
def gain (ref : ℝ) := (C.spread g - C.loss₁ g ref - C.loss₂ g ref)/2

theorem bonus {c : ℝ} (hc : ClassicalBound g c) (ref : ℝ) :
    ref + C.gain g ref ≤ c := by
  have e (i : I) : C.w i * |C.first g i-C.second g i| ≤
      C.w i*(2*c) - C.w i*C.first g i - C.w i*C.second g i := by
    have h₁ : C.first g i ≤ c := hc _
    have h₂ : C.second g i ≤ c := hc _
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (C.nn i)
  have sum := sum_le_sum (s:=univ) fun i _ => e i
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,C.mass] at sum
  unfold gain spread loss₁ loss₂
  linarith only [sum]

/-- Taking the orthogonal Born mean as reference, two tables with
that mean need average absolute separation 2/1629. -/
theorem target {c : ℝ} (hc : ClassicalBound g c)
    (left : ∑ i, C.w i * C.first g i = 8/9)
    (right : ∑ i, C.w i * C.second g i = 8/9)
    (gap : 2/1629 ≤ C.spread g) : 161/181 ≤ c := by
  have e := C.bonus g hc (8/9)
  rw [gain,loss₁,loss₂,left,right] at e
  linarith only [gap,e]

variable [Nonempty A]
/-- The baseline is the expected maximum over a shared hidden record.
The two tables can cover part of the prefix price. -/
theorem with_prefix (P : Behavior X Y A B) (μ : Mean Ω) (R : Bob Ω Y B)
    {t ε c : ℝ} (ht : 0 < t)
    (Q L fee : X → ℝ) (k : X → ℕ) (w : X → ℕ → ℝ)
    (hw : ∀ x i, 0 ≤ w x i) (desc : ∀ x i, w x (i+1) ≤ w x i)
    (rows : ∀ x, Swap.Trials (w x) (k x) (Q x) (L x)
      (1030*t^4) (1440*t^4) (Swap.rate t) 1)
    (err : ∀ x, (rowScore P g x-Q x)+(L x-μ.E (best R g x)) ≤ fee x)
    (price : (8+t)/9 ≤ score P g + ε) (hc : ClassicalBound g c) :
    (8+t)/9 - (2470*t^4*(∑ x, ∑ i ∈ range (k x), w x i) + ∑ x, fee x) +
      C.gain g (∑ x, μ.E (best R g x)) ≤ c + ε := by
  have u := sum_le_sum (s:=univ) fun x _ => Swap.change_menu
    (Swap.overlap_bound ht (hw x) (desc x) le_rfl (rows x)) (err x)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at u
  unfold score at price
  linarith only [u,price,C.bonus g hc (∑ x, μ.E (best R g x))]
end Coupling
end Werner.Merge
