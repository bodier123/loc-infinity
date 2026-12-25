module

public import Werner.OneSite

@[expose] public section
/-!
The measurable assembly step. The one-site witness is homogeneous in
the weight. For nonpositive trace its reserve and positive mean can both
be zero. Integration needs just three integrable auxiliary functions,
with no measurability requirement on the proof objects.
-/
noncomputable section
open MeasureTheory
namespace Werner

namespace Comparison
variable {l : ℕ} {P N Kp Kn : ℝ}

/-- Restore both the mean and the unnormalized weight. At scale zero
this also gives the comparison for a null slice. -/
def scale (w : Comparison l P N Kp Kn) (r : ℝ) (hr : 0 ≤ r) :
    Comparison l (r*P) (r*N) (r*Kp) (r*Kn) where
  t := r*w.t
  u := r*w.u
  R := r*w.R
  upper := mul_le_mul_of_nonneg_left w.upper hr
  u_nonneg := mul_nonneg hr w.u_nonneg
  R_nonneg := mul_nonneg hr w.R_nonneg
  identity := by
    rw [← mul_sub, mul_div_assoc, w.identity]
    ring
  cap := by
    rw [mul_div_assoc, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left w.cap hr).trans_eq (by ring)
  kept := by
    calc
      _ = r*(reserve l*w.u) := by ring
      _ ≤ r*(P+(l:ℝ)*w.R) := mul_le_mul_of_nonneg_left w.kept hr
      _ = _ := by ring

/-- If t ≤ 0, the shifted conditional mean is at least P-N. Its
negative part is therefore at most N. P,N are the conditional masses. -/
def nonpos (l : ℕ) {t : ℝ} (ht : t ≤ 0) (hp : 0 ≤ P) (hn : 0 ≤ N)
    (plus : Kp/factor = max (P-N-delta*t) 0)
    (minus : Kn/factor = max (-(P-N-delta*t)) 0) :
    Comparison l P N Kp Kn where
  t := t
  u := 0
  R := 0
  upper := ht
  u_nonneg := le_rfl
  R_nonneg := le_rfl
  identity := by
    rw [sub_div, plus, minus]
    rcases le_total (P-N-delta*t) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  cap := by
    rw [minus,mul_zero,sub_zero,sub_nonpos]
    exact max_le (by linarith [mul_nonpos_of_nonneg_of_nonpos delta_pos.le ht]) hn
  kept := by simpa using hp

end Comparison

/-- At each outside ray the masses are scalars. The input to the
next comparison is their average, as identified by a tower formula. -/
structure Layer {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (l : ℕ) where
  P : Z → ℝ
  N : Z → ℝ
  Kp : Z → ℝ
  Kn : Z → ℝ
  t : Z → ℝ
  u : Z → ℝ
  R : Z → ℝ
  pInt : Integrable P μ
  nInt : Integrable N μ
  kpInt : Integrable Kp μ
  knInt : Integrable Kn μ
  tInt : Integrable t μ
  uInt : Integrable u μ
  rInt : Integrable R μ
  valid : ∀ᵐ z ∂μ, ∃ w : Comparison l (P z) (N z) (Kp z) (Kn z),
    w.t = t z ∧ w.u = u z ∧ w.R = R z

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {l : ℕ}

def Layer.average (s : Layer μ l) :
    Comparison l (∫ z, s.P z ∂μ) (∫ z, s.N z ∂μ)
      (∫ z, s.Kp z ∂μ) (∫ z, s.Kn z ∂μ) where
  t := ∫ z, s.t z ∂μ
  u := ∫ z, s.u z ∂μ
  R := ∫ z, s.R z ∂μ
  upper := by
    apply integral_mono_ae s.tInt s.uInt
    filter_upwards [s.valid] with z hz
    obtain ⟨w,ht,hu,_⟩ := hz
    exact ht ▸ hu ▸ w.upper
  u_nonneg := by
    apply integral_nonneg_of_ae
    filter_upwards [s.valid] with z hz
    obtain ⟨w,_,hu,_⟩ := hz
    exact hu ▸ w.u_nonneg
  R_nonneg := by
    apply integral_nonneg_of_ae
    filter_upwards [s.valid] with z hz
    obtain ⟨w,_,_,hr⟩ := hz
    exact hr ▸ w.R_nonneg
  identity := by
    have h : (∫ z, (s.Kp z-s.Kn z)/factor ∂μ) =
        ∫ z, s.P z-s.N z-delta*s.t z ∂μ := by
      apply integral_congr_ae
      filter_upwards [s.valid] with z hz
      obtain ⟨w,ht,_,_⟩ := hz
      exact ht ▸ w.identity
    have hi : Integrable (fun z => s.P z - s.N z) μ := s.pInt.sub s.nInt
    rw [integral_div,integral_sub s.kpInt s.knInt,
      integral_sub hi (s.tInt.const_mul delta),
      integral_sub s.pInt s.nInt,integral_const_mul] at h
    exact h
  cap := by
    have h := integral_mono_ae ((s.knInt.div_const factor).sub s.nInt)
      ((s.uInt.const_mul fee).sub s.rInt) (by
        filter_upwards [s.valid] with z hz
        obtain ⟨w,_,hu,hr⟩ := hz
        change s.Kn z / factor - s.N z ≤ fee * s.u z - s.R z
        exact hu ▸ hr ▸ w.cap)
    rw [integral_sub' (s.knInt.div_const factor) s.nInt, integral_div,
      integral_sub' (s.uInt.const_mul fee) s.rInt, integral_const_mul] at h
    exact h
  kept := by
    have h := integral_mono_ae (s.uInt.const_mul (reserve l))
      (s.pInt.add (s.rInt.const_mul (l:ℝ))) (by
        filter_upwards [s.valid] with z hz
        obtain ⟨w,_,hu,hr⟩ := hz
        change reserve l * s.u z ≤ s.P z + (l:ℝ) * s.R z
        exact hu ▸ hr ▸ w.kept)
    rw [integral_add' s.pInt (s.rInt.const_mul (l:ℝ)),integral_const_mul,integral_const_mul] at h
    exact h

theorem Layer.extend {n : ℕ} (s : Layer μ (row (n+1)).ell)
    (h : Chain n (∫ z, s.P z ∂μ) (∫ z, s.N z ∂μ)) :
    Chain (n+1) (∫ z, s.Kp z ∂μ) (∫ z, s.Kn z ∂μ) :=
  h.next s.average

end Werner
