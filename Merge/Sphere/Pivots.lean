module

public import Merge.Sphere.Numbers
public import Merge.Quadratic
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! A four-variable certificate for the bilinear inequality on two unit balls.
Schur complementation leaves the same three pivots used for the disk. -/

noncomputable section
namespace Werner.Merge.Sphere

def Ball (v : V ℝ) := v.dot v ≤ 1

private theorem dot_bound (v x : V ℝ) (hx : Ball x) {t : ℝ} (ht : 0 ≤ t)
    (h : v.dot v ≤ t^2) : 0 ≤ t + x.dot v := by
  have e : (x.dot v)^2 + (x.cross v).dot (x.cross v) = (v.dot v) * (x.dot x) := by
    simp only [V.cross,V.dot]; ring
  have nn (u : V ℝ) : 0 ≤ u.dot u := by unfold V.dot; nlinarith
  have j : (x.dot v)^2 ≤ t^2 := by
    linarith only [e, h, nn (x.cross v), mul_le_of_le_one_right (nn v) hx]
  nlinarith only [j,ht]

private theorem piv_nonneg {a b c d e f g h i j : ℝ} (m : piv a b c d e f g h i j)
    (x y z : ℝ) :
    0 ≤ a*x^2 + 2*x*(b*y+c*z+d) + e*y^2 + 2*y*(f*z+g) + h*z^2 + 2*z*i+j := by
  obtain ⟨ha,hp,hq,hr⟩ := m
  have p := Lending.Twelve.form_nn (A:=a*e-b*b) (B:=a*f-b*c) (C:=a*g-b*d)
    (D:=a*h-c*c) (E:=a*i-c*d) (F:=a*j-d*d) y z 1 hp
    (by simpa only [sq] using hq) (by linarith only [hr])
  unfold Lending.Twelve.form at p
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [p, sq_nonneg (a*x+b*y+c*z+d)]

private theorem bilinear {k : ℝ} (d p q r : V ℝ) (c : ℝ) (hc : 0 ≤ c)
    (dd : 0 < c*c-d.dot d) (hk : 0 ≤ k)
    (h : piv (d.x*d.x-p.dot p+k) (d.x*d.y-p.dot q) (d.x*d.z-p.dot r) (c*d.x-p.dot d)
      (d.y*d.y-q.dot q+k) (d.y*d.z-q.dot r) (c*d.y-q.dot d)
      (d.z*d.z-r.dot r+k) (c*d.z-r.dot d) (c*c-d.dot d-k))
    {x y : V ℝ} (hx : Ball x) (hy : Ball y) :
    0 ≤ c + d.dot x + d.dot y + (x.x*p.dot y+x.y*q.dot y+x.z*r.dot y) := by
  have a := dot_bound d x hx hc (by linarith only [dd])
  let v := ((d.add (p.scale x.x)).add (q.scale x.y)).add (r.scale x.z)
  have u : v.dot v ≤ (c+x.dot d)^2 := by
    have w := mul_nonneg hk (sub_nonneg.mpr (show x.dot x ≤ 1 from hx))
    have b := piv_nonneg h x.x x.y x.z
    simp only [v,V.dot,V.add,V.scale] at w b ⊢
    linarith only [b,w]
  have pos := dot_bound v y hy a u
  simp only [v,V.dot,V.add,V.scale] at pos ⊢
  linarith only [pos]

/-- Integer form, with the common scale on the coordinates restored. -/
theorem good_nonneg {t : Test} {s : Stats ℝ} {k : ℝ} (h : good t s k)
    {x y : V ℝ} (hx : Ball x) (hy : Ball y) :
    0 ≤ (t.a:ℝ)*32761*s.w + (t.b:ℝ)*181*(s.u.dot x + s.u.dot y) +
      (t.f:ℝ)*(x.x*s.p.dot y + x.y*s.q.dot y + x.z*s.r.dot y) := by
  obtain ⟨w,m,d,p⟩ := h
  have b := bilinear _ _ _ _ (100*((t.a:ℝ)*32761*s.w)) (mul_nonneg (by norm_num) w.le) d
    (mul_nonneg (mul_nonneg m.le w.le) w.le) p hx hy
  simp only [V.dot,V.scale] at b ⊢
  linarith only [b]

end Werner.Merge.Sphere
