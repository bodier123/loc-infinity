module

public import Merge.ProbeTotals

@[expose] public section
/-! A complete dial of twelve phases. Each flat word supplies an
unknown rotation of this dial. Summing all labels removes the rotation. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Wheel
open Six

abbrev Dial := Axis × Fin 4
def tick (d : Dial) : ℂ := third d.1 * ph d.2

theorem unit_tick (d : Dial) : tick d * conj (tick d) = 1 := by
  rw [tick,map_mul,mul_mul_mul_comm,third_unit,ph_unit,mul_one]

theorem zero_ticks : ∑ d, tick d = 0 := by
  simp only [Fintype.sum_prod_type,tick,← mul_sum,← sum_mul,third_sum,zero_mul]

def Stable (u : ℂ) : Prop :=
  ∀ f : ℂ → ℝ, ∑ d, f (tick d * u) = ∑ d, f (tick d)

theorem stable_one : Stable 1 := by intro f; simp

theorem Stable.mul {u v : ℂ} (a : Stable u) (b : Stable v) : Stable (u*v) := by
  intro f
  simp only [← mul_assoc]
  exact (a (fun t => f (t*v))).trans (b f)

theorem Stable.star {u : ℂ} (a : Stable u) (h : u * conj u = 1) : Stable (conj u) := by
  intro f
  have e := a (fun t => f (t * conj u))
  simp only [mul_assoc,h,mul_one] at e
  exact e.symm

theorem stable_ph (i : Fin 4) : Stable (ph i) := by
  have a : Stable Complex.I := by
    intro f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    have e := Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) (fun k => f (tick (j,k)))
    apply Eq.trans _ e
    apply sum_congr rfl
    intro k _
    change f (third j * ph k * Complex.I) = f (third j * ph (k+1))
    rw [ph_next,mul_assoc,mul_comm (ph k)]
  have b : Stable (-1) := by simpa only [Complex.I_mul_I] using a.mul a
  fin_cases i
  · exact stable_one
  · exact a
  · exact b
  · simpa [ph] using b.mul a

private theorem next_third (i : Axis) : third (i+1) = third i * third 1 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> apply Complex.ext <;> simp +decide [third,Axis,Complex.mul_re,Complex.mul_im] <;>
    linarith

theorem stable_third (i : Axis) : Stable (third i) := by
  have a : Stable (third 1) := by
    intro f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    have e := Equiv.sum_comp (Equiv.addRight (1 : Axis)) (fun j => ∑ k, f (tick (j,k)))
    apply Eq.trans _ e
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    change f (third j * ph k * third 1) = f (third (j+1) * ph k)
    rw [next_third,mul_right_comm (third j) (ph k)]
  fin_cases i
  · exact stable_one
  · exact a
  · exact (show third 1 * third 1 = third 2 from (next_third 1).symm) ▸ a.mul a

theorem stable_point (p : Hex) : Stable (point p) := by
  unfold point angle
  split
  · exact stable_third _
  · have h : Stable (-1) := stable_ph 2
    simpa using h.mul (stable_third p.1)

theorem stable_prod {α : Type} [Fintype α] (u : α → ℂ) (h : ∀ i, Stable (u i)) :
    Stable (∏ i, u i) := by
  classical
  suffices ∀ t : Finset α, Stable (∏ i ∈ t, u i) from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using stable_one
  | @insert a t ha ih => rw [prod_insert ha]; exact (h a).mul ih

def radii (f : ℝ → ℝ) := f 0 + 2*f (1/2) + 2*f (√3/2) + f 1

theorem quadrature (f : ℝ → ℝ) :
    ∑ d, f (tick d).re = radii (fun x => f x + f (-x)) := by
  simp +decide [Fintype.sum_prod_type,Axis,Fin.sum_univ_three,Fin.sum_univ_four,tick,third,ph,
    Complex.mul_re,radii,neg_div]
  ring

theorem radii_add (f g : ℝ → ℝ) :
    radii f + radii g = radii (fun x => f x + g x) := by unfold radii; ring

def kernel (g x y : ℝ) := (1 + g*x)*(1 + g*y)*|x-y|
def both (g x y : ℝ) := kernel g x y + kernel g (-x) y +
    (kernel g x (-y) + kernel g (-x) (-y))

private theorem both_le (g : ℝ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    both g x y = 4*y*(1-g^2*x^2) := by
  unfold both kernel
  rw [abs_of_nonpos (show x-y ≤ 0 by linarith),
    abs_of_nonpos (show -x-y ≤ 0 by linarith),abs_of_nonneg (show 0 ≤ x- -y by linarith),
    abs_of_nonneg (show 0 ≤ -x- -y by linarith)]
  ring

private theorem both_ge (g : ℝ) {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    both g x y = 4*x*(1-g^2*y^2) := by
  have e : both g x y = both g y x := by
    unfold both kernel
    rw [abs_sub_comm x y,abs_sub_comm (-x) y,abs_sub_comm x (-y),abs_sub_comm (-x) (-y)]
    ring
  rw [e,both_le g hy h]

def baseline : ℝ := 5/12 + 2*√3/9
def slope : ℝ := (11+5*√3)/72

theorem dial_sum (g : ℝ) :
    ∑ d, ∑ e, kernel g (tick d).re (tick e).re = 144*(baseline - slope*g^2) := by
  have id (x : ℝ) :
      (∑ e, kernel g x (tick e).re) + (∑ e, kernel g (-x) (tick e).re) =
        radii (both g x) := by
    rw [quadrature,quadrature,radii_add]
    congr 1
    ext y
    unfold both
    ring
  rw [quadrature (fun x => ∑ e, kernel g x (tick e).re)]
  simp only [id]
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p := Real.sqrt_nonneg (3:ℝ)
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have b : (1:ℝ)/2 ≤ √3/2 := by nlinarith
  have c : √3/2 ≤ 1 := by nlinarith
  have d := a.trans b
  have e := b.trans c
  have f := d.trans c
  have z : (0:ℝ) ≤ 0 := le_rfl
  simp only [radii,both_le g z z,both_le g z a,both_le g z d,both_le g z f,
    both_ge g z a,both_le g a le_rfl,both_le g a b,both_le g a e,
    both_ge g z d,both_ge g a b,both_le g d le_rfl,both_le g d c,
    both_ge g z f,both_ge g a e,both_ge g d c,both_le g f le_rfl,div_pow,t,baseline,slope]
  ring

theorem edge (n : ℕ) :
    baseline - slope * (1623/1600:ℝ)^n < 0 ↔ 76 ≤ n := by
  have u : √3 < (1733/1000:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have l : (1732/1000:ℝ) < √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have a : 0 < slope := by unfold slope; positivity
  have b : (1:ℝ) ≤ 1623/1600 := by norm_num
  constructor
  · intro h
    by_contra! ne
    have m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (show n ≤ 75 by omega)) a.le
    unfold baseline slope at *
    linarith
  · intro h
    have m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b h) a.le
    unfold baseline slope at *
    linarith

end Werner.Merge.Lending.Wheel
