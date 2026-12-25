module

public import Merge.Sphere.Planes
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Nonnegative affine real functions on the unit sphere have slopes in
the unit ball after normalization. Apply the plane calculation. -/

noncomputable section
open Finset
namespace Werner.Merge.Sphere

def UnitV (p : V ℝ) := p.dot p = 1
def opp (p : V ℝ) : V ℝ := ⟨-p.x,-p.y,-p.z⟩
@[simp] theorem opp_opp (p : V ℝ) : opp (opp p) = p := by simp [opp]
theorem unit_opp {p : V ℝ} (hp : UnitV p) : UnitV (opp p) := by
  simpa [UnitV,opp,V.dot] using hp
theorem dot_opp (x p : V ℝ) : x.dot (opp p) = -x.dot p := by simp [V.dot,opp]; ring

def direction (i : Index) : V ℝ := (node i).scale (1/181)

theorem direction_unit (i : Index) : UnitV (direction i) := by
  have w : ∀ j : Index, (point j).dot (point j) = 32761 := by decide +kernel
  have r : (node i).dot (node i) = 32761 := by
    have e := w i
    simp only [node, V.real, V.dot] at e ⊢
    exact_mod_cast e
  simp only [UnitV, direction, V.dot, V.scale] at r ⊢
  linarith only [r]

def Aff (f : V ℝ → ℝ) :=
  ∃ a : ℝ, ∃ d : V ℝ, ∀ p, UnitV p → f p = a + d.dot p

theorem Aff.opp {f : V ℝ → ℝ} (h : Aff f) : Aff (fun p => f (opp p)) := by
  obtain ⟨a,d,e⟩ := h
  refine ⟨a,Sphere.opp d,fun p hp => ?_⟩
  dsimp only
  rw [e _ (unit_opp hp)]
  simp only [Sphere.opp,V.dot]; ring

private theorem normalize {f : V ℝ → ℝ} (h : Aff f) (p : ∀ v, UnitV v → 0 ≤ f v) :
    ∃ a : ℝ, ∃ d : V ℝ, 0 ≤ a ∧ Ball d ∧ ∀ v, UnitV v → f v = a * (1 + d.dot v) := by
  obtain ⟨a,d,e⟩ := h
  have s : 0 ≤ d.dot d := by unfold V.dot; nlinarith
  rcases s.eq_or_lt with q|q
  · have z : d.x = 0 ∧ d.y = 0 ∧ d.z = 0 := by
      unfold V.dot at q
      refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg d.x,sq_nonneg d.y,sq_nonneg d.z]
    refine ⟨a,d,?_,by unfold Ball; linarith only [q],?_⟩
    · have u := p _ (direction_unit 0)
      simpa [e _ (direction_unit 0),V.dot,z] using u
    intro v hv
    simp [e v hv,V.dot,z]
  let r := Real.sqrt (d.dot d)
  have hr : 0 < r := Real.sqrt_pos.mpr q
  have r2 : r^2 = d.dot d := Real.sq_sqrt s
  have scale (v : V ℝ) (b : ℝ) : (v.scale b).dot (v.scale b) = b^2*v.dot v := by
    simp only [V.scale,V.dot]; ring
  have le : r ≤ a := by
    have u : UnitV (d.scale (-1/r)) := by
      rw [UnitV,scale,← r2]
      field_simp
    have v := p _ u
    have l : d.dot (d.scale (-1/r)) = -r := by
      rw [show d.dot (d.scale (-1/r)) = (-1/r)*(d.dot d) by simp only [V.dot,V.scale]; ring,
        ← r2]
      field_simp; ring
    rw [e _ u,l] at v
    linarith
  have ha := hr.trans_le le
  refine ⟨a,d.scale (1/a),ha.le,?_,?_⟩
  · rw [Ball,scale,← r2, div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity : 0 < a^2),mul_one]
    exact pow_le_pow_left₀ hr.le le 2
  intro v hv
  rw [e v hv]
  simp only [V.dot,V.scale]
  field_simp

def excess : Test → ℝ → ℝ → ℝ
  | .forward, a, s => 5*s - 31*a
  | .reverse, a, s => a - 2*s

def changeCost (t : Test) (f g h : V ℝ → ℝ) (p : V ℝ) :=
  excess t (f p * g p * |h p|) (f (opp p) * g p * |h p| + f p * g (opp p) * |h p|)

theorem comparison (v : Test) {f g h : V ℝ → ℝ} (hf : Aff f) (hg : Aff g) (hh : Aff h)
    (pf : ∀ p, UnitV p → 0 ≤ f p) (pg : ∀ p, UnitV p → 0 ≤ g p) :
    (∑ i, changeCost v f g h (direction i)) ≤ 0 := by
  obtain ⟨a,x,pa,hx,fx⟩ := normalize hf pf
  obtain ⟨b,y,pb,hy,gy⟩ := normalize hg pg
  obtain ⟨t,d,e⟩ := hh
  have p : 0 ≤ a*b/32761 := by positivity
  rw [← neg_nonneg,← sum_neg_distrib]
  apply (mul_nonneg p (plane_bound v hx hy t (d.scale (1/181)))).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have scale (v : V ℝ) : v.dot (direction i) = (v.dot (node i))/181 := by
    simp only [direction,V.dot,V.scale]; ring
  have b' : line t (d.scale (1/181)) i = t+d.dot (node i)/181 := by
    simp only [line,V.scale,V.dot]; ring
  have u := direction_unit i
  rw [changeCost, fx _ u, fx _ (unit_opp u), gy _ u, gy _ (unit_opp u), e _ u,
    b',dot_opp,dot_opp,scale,scale,scale,gap]
  cases v <;> norm_num [Test.a, Test.b, Test.f, excess] <;> ring

end Werner.Merge.Sphere
