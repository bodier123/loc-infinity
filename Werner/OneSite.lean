module

public import Werner.Integration
public import Werner.Tail

@[expose] public section
/-!
Normalized positive-mean case of the one-site comparison. This module
connects the cap polynomial and the integrated reserve to Comparison.
Concentration, geometry and the small-cap input are deliberately fields,
not global constants or assertions of existence.
-/
noncomputable section
open MeasureTheory
namespace Werner.Orthogonal

def plus (s : ℝ) := max (s/7-d) 0
def minus (s : ℝ) := max (d-s/7) 0

theorem signs (s : ℝ) : plus s - minus s = s/7-d := by
  unfold plus minus
  rcases le_total (s/7) d with h | h
  · rw [max_eq_right (by linarith : s/7-d ≤ 0),max_eq_left (by linarith : 0 ≤ d-s/7)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ s/7-d),max_eq_right (by linarith : d-s/7 ≤ 0)]
    ring

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)

/-- The measure already includes a normalized absolute score weight. -/
structure Slice where
  L : ℝ
  eta : ℝ
  eta0 : 0 ≤ eta
  X : Z → ℝ
  S : Z → ℝ
  β : Z → ℝ
  P : Z → ℝ
  N : Z → ℝ
  geom : ∀ᵐ z ∂μ, Geometry L (X z) (S z) (β z) (P z) (N z)
  ip : Integrable P μ
  ineg : Integrable N μ
  ix : Integrable X μ
  ihit : Integrable (fun z => hit L (X z)) μ
  ir : Integrable (fun z => held (S z) (P z) (N z)) μ
  iloss : Integrable (fun z => loss (S z) (P z)) μ
  ikp : Integrable (fun z => plus (S z)) μ
  ikn : Integrable (fun z => minus (S z)) μ
  mean : (∫ z, X z ∂μ) ≤ 45/100
  half : (∫ z, hit L (X z) ∂μ) ≤ 19/100
  /-- The large-cap tail after using the radial density bound. -/
  radial : 811/100 ≤ L → (1-tau)*(∫ z, loss (S z) (P z) ∂μ) ≤
    tailCost ((L-cut)/(2*L-4/5-cut))
  jensen : 811/100 ≤ L → jensenOne L ≤ eta
  /-- The remaining small-eigenvalue estimates from p. 15. -/
  small : L < 811/100 → (1-tau)*(∫ z, loss (S z) (P z) ∂μ) ≤ fee+tau*eta

variable {μ} [IsProbabilityMeasure μ]

namespace Slice
variable (s : Slice μ)

def newP := (1-tau)*(∫ z, s.P z ∂μ) + tau*(1+s.eta)
def newN := (1-tau)*(∫ z, s.N z ∂μ) + tau*s.eta
def oldP := (189/181:ℝ)*(∫ z, plus (s.S z) ∂μ)
def oldN := (189/181:ℝ)*(∫ z, minus (s.S z) ∂μ)
def unused := (1-tau)*(∫ z, held (s.S z) (s.P z) (s.N z) ∂μ)

omit [IsProbabilityMeasure μ] in
theorem cap_fee : (1-tau)*(∫ z, loss (s.S z) (s.P z) ∂μ) ≤ fee + tau*s.eta := by
  rcases lt_or_ge s.L (811/100) with h|h
  · exact s.small h
  · have h0 := (s.radial h).trans (tail_bound h)
    linarith [mul_le_mul_of_nonneg_left (s.jensen h) (by norm_num [tau] : 0 ≤ tau),fee_pos]

theorem mass_eq : (s.oldP-s.oldN)/factor = s.newP-s.newN-delta*1 := by
  have h : (∫ z, plus (s.S z) - minus (s.S z) ∂μ) =
      ∫ z, (s.P z - s.N z) - d ∂μ :=
    integral_congr_ae (s.geom.mono fun z g => by
      change plus (s.S z) - minus (s.S z) = s.P z - s.N z - d
      rw [signs, g.diff])
  have hdiff : Integrable (fun z => s.P z - s.N z) μ := s.ip.sub s.ineg
  rw [integral_sub s.ikp s.ikn,integral_sub hdiff (integrable_const d),
    integral_sub s.ip s.ineg] at h
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  unfold newP newN oldP oldN factor delta tau
  unfold d at h
  linarith only [h]

omit [IsProbabilityMeasure μ] in
theorem cap_estimate : s.oldN/factor - s.newN ≤ fee*1-s.unused := by
  have h : (∫ z, minus (s.S z) - s.N z ∂μ) =
      ∫ z, loss (s.S z) (s.P z) - held (s.S z) (s.P z) (s.N z) ∂μ :=
    integral_congr_ae (s.geom.mono fun _ g => g.loss_identity)
  rw [integral_sub s.ikn s.ineg,integral_sub s.iloss s.ir] at h
  have h1 := s.cap_fee
  unfold newN oldN factor unused tau
  unfold tau at h1
  linarith only [h,h1]

theorem reserve_estimate {l : ℕ} (hl : 22 ≤ l) :
    reserve l*1 ≤ s.newP + (l:ℝ)*s.unused := by
  have hl' : (22:ℝ) ≤ l := by exact_mod_cast hl
  have h := average_reserve hl' s.geom s.ix s.ip s.ir s.ihit s.mean s.half
  unfold sigma at h
  unfold newP unused reserve tau
  linarith only [h,s.eta0]

def comparison {l : ℕ} (hl : 22 ≤ l) :
    Comparison l s.newP s.newN s.oldP s.oldN where
  t := 1
  u := 1
  R := s.unused
  upper := le_rfl
  u_nonneg := zero_le_one
  R_nonneg := by
    apply mul_nonneg (by norm_num [tau])
    refine integral_nonneg_of_ae (s.geom.mono fun z g => ?_)
    change 0 ≤ held _ _ _
    unfold held
    split
    · exact le_max_right _ _
    · exact g.nn
  identity := s.mass_eq
  cap := s.cap_estimate
  kept := s.reserve_estimate hl

/-- The estimate for a normalized positive-mean slice at *every* stage. -/
theorem one_step {i : ℕ} (hi : i < 231) :
    s.oldN - rate (i+1)*s.oldP ≤ factor*(s.newN-rate i*s.newP) :=
  move_comparison (transfer_at hi).1 (s.comparison (transfer_at hi).1.large)

end Slice
end Werner.Orthogonal
