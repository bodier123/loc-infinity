module

public import Merge.ProbeWord

/-! Product averages and a measure-preserving quarter turn in a
single input coordinate. -/
@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def quarter : Equiv.Perm SiteSeed :=
  ((Equiv.sumCongr ((Equiv.refl Cut).prodCongr (turn 1)) (Equiv.refl _)).prodCongr
    (Equiv.refl Hex))

theorem quarter_phase (s : SiteSeed) : phase (quarter s) = Complex.I * phase s := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · change phase (.inl (a,turn 1 r),p) = _
    have one : turn 1 r 1 = r 1 + 1 := by
      change (if (1:Letter) = 1 then Equiv.addRight (1:Fin 4) else Equiv.refl _) (r 1) = _
      rw [ite_eq_left rfl]; rfl
    have zero : turn 1 r 0 = r 0 := by
      change (if (0:Letter) = 1 then Equiv.addRight (1:Fin 4) else Equiv.refl _) (r 0) = _
      rw [ite_eq_right (by decide : (0:Letter) ≠ 1)]; rfl
    rw [phase_flat,phase_flat,one,zero,Six.ph_next]; ring
  · change phase (.inr (x,y),p) = _
    rw [phase_zero,mul_zero]

def rotate (i : Fin n) : Equiv.Perm (Seeds n) :=
  Equiv.piCongrRight (β₁:=fun _ : Fin n => SiteSeed) (β₂:=fun _ : Fin n => SiteSeed)
    (fun j => if j=i then quarter else Equiv.refl _)

theorem rotate_formula (i : Fin n) (z : Seeds n) :
    mass (rotate i z) = mass z ∧ G (rotate i z) = G z ∧ Z (rotate i z) = Complex.I * Z z := by
  have e (j : Fin n) : rotate i z j = if j=i then quarter (z j) else z j := by
    change (if j=i then quarter else Equiv.refl _) (z j) = _
    split <;> rfl
  have same (s : SiteSeed) : weight (quarter s) = weight s ∧ gain (quarter s) = gain s := by
    rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩ <;> exact ⟨rfl,rfl⟩
  have ep (j : Fin n) : phase (rotate i z j) =
      (if j=i then Complex.I else 1) * phase (z j) := by
    rw [e]; split <;> simp [quarter_phase]
  refine ⟨prod_congr rfl ?_,prod_congr rfl ?_,?_⟩
  · intro j _; rw [e]; split <;> simp [same]
  · intro j _; rw [e]; split <;> simp [same]
  · simp only [Z,ep,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

theorem combine (i : Fin n) (z : Seeds n) :
    probe z + probe (rotate i z) =
      2*scale n^3 * (a₁*R z + b₁*(Z z^4).re -
        (a₃*G z^2 + b₃*(G z^2 * (Z z^4).re))) := by
  obtain ⟨_,g,p⟩ := rotate_formula i z
  rw [evaluate,evaluate,g,p,Complex.I_mul_im]
  by_cases h : ∀ i, active (z i) ≠ 0
  · obtain ⟨one,unit,u⟩ := live z h
    obtain ⟨e,d⟩ := root_formula _ unit u
    rw [one]
    linear_combination 2*scale n^3*e - 2*scale n^3*G z^2*d
  · obtain ⟨a,b,c⟩ := dead z h
    simp [a,b,c]

theorem product_mean (n : ℕ) (f : SiteSeed → ℂ) :
    (∑ z : Seeds n, (mass z:ℂ) * (∏ i, f (z i))) = avgC f ^ n := by
  simp only [mass,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) s => (weight s:ℂ)*f s)]
  simp [avgC]

theorem mean_R (n : ℕ) :
    (∑ z : Seeds n, mass z * R z) = (160/181:ℝ)^n := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,R,Complex.ofReal_prod]
  rw [product_mean n (fun s => (active s:ℂ)),avg_active]
  push_cast; rfl

theorem mean_G (n : ℕ) :
    (∑ z : Seeds n, mass z * G z^2) = ((160/181:ℝ)*(1623/1600))^n := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,G,Complex.ofReal_prod,
    ← prod_pow]
  rw [product_mean n (fun s => (gain s:ℂ)^2),avg_gain]
  push_cast; rfl

theorem mean_Z (n : ℕ) :
    (∑ z : Seeds n, mass z * (Z z^4).re) = ((160/181:ℝ)*(3/7))^n := by
  have e := product_mean n (fun s => (if false then (gain s:ℂ)^2 else 1)*phase s^4)
  rw [avg_four false] at e
  simp only [Bool.false_eq_true,ite_false,one_mul,prod_pow] at e
  have h := congrArg Complex.re e
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at h
  change (∑ z : Seeds n, mass z * ((∏ i, phase (z i))^4).re) = _
  rw [h,show ((160/181:ℂ)*(3/7))^n = (((160/181:ℝ)*(3/7))^n:ℝ) by push_cast; rfl,
    Complex.ofReal_re]

theorem mean_GZ (n : ℕ) :
    (∑ z : Seeds n, mass z * (G z^2 * (Z z^4).re)) = ((160/181:ℝ)*(3/7))^n := by
  have e := product_mean n (fun s => (if true then (gain s:ℂ)^2 else 1)*phase s^4)
  rw [avg_four true] at e
  simp only [ite_true,prod_mul_distrib,prod_pow,← Complex.ofReal_prod,← Complex.ofReal_pow] at e
  rw [show ((160/181:ℂ)*(3/7))^n = (((160/181:ℝ)*(3/7))^n:ℝ) by push_cast; rfl] at e
  have h := congrArg Complex.re e
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at h
  exact h

end Werner.Merge.Lending.Probe
