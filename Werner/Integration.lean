module

public import Werner.Reserve
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Integrate the scalar reserve estimate against an arbitrary probability
measure. In an application the density relative to Haar is the normalized
score weight. The moment and concentration assumptions are named below.
-/
@[expose] public noncomputable section
open MeasureTheory
namespace Werner.Orthogonal

def held (s p n : ℝ) := if s < 8-cut then max (p-d) 0 else n
def loss (s p : ℝ) := if s < 8-cut then max (d-p) 0 else 0
def hit (L x : ℝ) : ℝ := if cut < L then (if 1/2 < x then 1 else 0) else 0

structure Geometry (L x S β P N : ℝ) : Prop where
  lo : 0 ≤ x
  hi : x < 1
  largest : 8-S ≤ L
  ray : (1-x)*β = L*(1-2*x)+x*(8-S)
  pp : 0 ≤ P
  nn : 0 ≤ N
  diff : P-N = S/7
  ortho : capLower P S β

theorem Geometry.unified {L x S β P N l : ℝ} (g : Geometry L x S β P N)
    (hl : 22 ≤ l) :
    sigma l * (4 + max (L-4) 0 * (1-2*x) - hit L x) / 7 ≤
      P + l * held S P N := by
  have hS := g.largest
  have hA : (1-x)*β+x*S = 4+(L-4)*(1-2*x) := by linarith only [g.ray]
  by_cases hL : L ≤ 4
  · have hc : L ≤ cut := by unfold cut; linarith
    have hs : ¬ S < 8-cut := by linarith
    rw [held,ite_eq_right hs,hit,ite_eq_right (not_lt.mpr hc),max_eq_right (sub_nonpos.mpr hL)]
    linarith [(sigma_range hl).2, g.diff,g.nn,mul_nonneg (by linarith : 0 ≤ l) g.nn]
  rw [max_eq_left (by linarith : 0 ≤ L-4),← hA]
  by_cases hs : S < 8-cut
  · have hc : cut < L := by linarith
    rw [held,ite_eq_left hs,hit,ite_eq_left hc]
    apply exceptional hl g.lo g.hi hs g.pp g.ortho
    intro hx
    apply le_of_mul_le_mul_left _ (sub_pos.mpr g.hi)
    linarith only [g.ray, mul_nonneg (show 0 ≤ L-(8-S) by linarith)
      (show 0 ≤ 1-2*x by linarith)]
  · rw [held,ite_eq_right hs]
    have h0 : 0 ≤ hit L x := by unfold hit; split_ifs <;> norm_num
    have s0 : 0 ≤ S := by unfold cut at hs; linarith
    have h := regular hl g.lo g.hi.le s0 g.nn g.diff g.ortho
    linarith only [h,mul_nonneg (sigma_range hl).1 h0]

theorem Geometry.loss_identity {L x S β P N : ℝ} (g : Geometry L x S β P N) :
    max (d-S/7) 0 - N = loss S P - held S P N := by
  have hd : 8-cut = 7*d := by norm_num [cut,d]
  unfold held loss
  split
  next h =>
    rw [max_eq_left (by linarith : 0 ≤ d-S/7)]
    rcases le_total P d with hp|hp
    · rw [max_eq_left (by linarith : 0 ≤ d-P),max_eq_right (by linarith : P-d ≤ 0)]
      linarith [g.diff]
    · rw [max_eq_right (by linarith : d-P ≤ 0),max_eq_left (by linarith : 0 ≤ P-d)]
      linarith [g.diff]
  next h => rw [max_eq_right (by linarith : d-S/7 ≤ 0)]

theorem Geometry.loss_cap {L x S β P N : ℝ} (g : Geometry L x S β P N)
    (h : 0 < loss S P) : (L-4/5)/(2*L-4/5-cut) < x := by
  unfold loss at h
  split at h
  next hh =>
    apply cap_location (c:=8-S) (β:=β) (P:=P) (by linarith) g.largest g.hi g.ray
    · simpa using g.ortho
    · rcases lt_max_iff.mp h with h|h <;> linarith
  next => linarith

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

/-- The average over the cap of remaining positive mass plus the weighted
reserve. This uses the two scalar consequences of the degree-two estimate. -/
theorem average_reserve {X S β P N : Z → ℝ} {L l : ℝ} (hl : 22 ≤ l)
    (g : ∀ᵐ z ∂μ, Geometry L (X z) (S z) (β z) (P z) (N z))
    (ix : Integrable X μ) (ip : Integrable P μ)
    (ir : Integrable (fun z => held (S z) (P z) (N z)) μ)
    (it : Integrable (fun z => hit L (X z)) μ)
    (mean : (∫ z, X z ∂μ) ≤ 45/100)
    (tail : (∫ z, hit L (X z) ∂μ) ≤ 19/100) :
    4*sigma l/7 ≤ (∫ z, P z ∂μ) + l*(∫ z, held (S z) (P z) (N z) ∂μ) := by
  have ic := (integrable_const (μ:=μ) (1:ℝ)).sub (ix.const_mul 2)
  have ia := (integrable_const (μ:=μ) (4:ℝ)).add (ic.const_mul (max (L-4) 0))
  have h := integral_mono_ae (((ia.sub it).const_mul (sigma l)).div_const 7)
    (ip.add (ir.const_mul l)) (g.mono fun _ hz => hz.unified hl)
  rw [integral_div,integral_const_mul,integral_sub' ia it,
      integral_add' (integrable_const _) (ic.const_mul _),integral_const_mul,
      integral_sub' (integrable_const _) (ix.const_mul 2),integral_const_mul,
      integral_add' ip (ir.const_mul _),integral_const_mul] at h
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  apply le_trans _ h
  have hb : 4 ≤ 4 + max (L-4) 0 * (1-2*(∫ z, X z ∂μ)) - (∫ z, hit L (X z) ∂μ) := by
    by_cases hc : cut < L
    · have hp : (37:ℝ)/10 ≤ max (L-4) 0 := by
        apply le_trans _ (le_max_left _ _); unfold cut at hc; linarith
      have h1 := mul_le_mul hp (show 1/10 ≤ 1-2*(∫ z, X z ∂μ) by linarith)
        (by norm_num) (le_max_right _ _)
      linarith
    · simp only [hit,ite_eq_right hc,integral_zero,sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (by linarith))
  linarith only [mul_le_mul_of_nonneg_left hb (sigma_range hl).1]

end Werner.Orthogonal
