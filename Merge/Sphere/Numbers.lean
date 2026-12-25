import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Fin

/-! Integer arithmetic for the 24 directions in a two-dimensional complex
subspace. All values used for the tests are unnormalized. The common
coordinate denominator is 27. The determinant vanishes on a plane through
three specified vertices. -/

namespace Werner.Merge.Sphere
abbrev Index := Fin 24

structure V (R : Type) where
  x : R
  y : R
  z : R

variable {R : Type}
def V.dot [Add R] [Mul R] (u v : V R) := u.x*v.x + u.y*v.y + u.z*v.z
def V.minus [Sub R] (u v : V R) : V R := ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩
def V.cross [Mul R] [Sub R] (u v : V R) : V R :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

def plane [Add R] [Mul R] [Sub R] (a b c p : V R) : R :=
  ((b.minus a).cross (c.minus a)).dot (p.minus a)

def coord (i : ℕ) (k : ℕ) : ℤ :=
  let t : ℤ := if i / 8 = k then 23 else 10
  if (i / (2^k)) % 2 = 0 then t else -t

def point (i : Index) : V ℤ := ⟨coord i.val 0, coord i.val 1, coord i.val 2⟩

structure Stats (R : Type) where
  w : R
  u : V R
  p : V R
  q : V R
  r : V R

def V.add [Add R] (a b : V R) : V R := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩
def V.scale [Mul R] (k : R) (a : V R) : V R := ⟨k*a.x,k*a.y,k*a.z⟩

def entry [Mul R] (p : V R) (w : R) : Stats R :=
  let d := p.scale w
  ⟨w,d,p.scale d.x,p.scale d.y,p.scale d.z⟩

def Stats.add [Add R] (s t : Stats R) : Stats R :=
  ⟨s.w+t.w,s.u.add t.u,s.p.add t.p,s.q.add t.q,s.r.add t.r⟩

def sample (a b c i : Index) : ℤ :=
  let d := plane (point a) (point b) (point c) (point i)
  if d < 0 then -d else d

def data (a b c : Index) : Stats ℤ :=
  (List.finRange 24).foldr (fun i s => (entry (point i) (sample a b c i)).add s)
    (entry ⟨0,0,0⟩ 0)

/-- Schur complement in the first coordinate, followed by three pivots. -/
def piv [Ring R] [LT R] (a b c d e f g h i j : R) : Prop :=
  let p := a*e-b*b
  let q := a*h-c*c
  let r := a*f-b*c
  let s := a*g-b*d
  let t := a*i-c*d
  let u := a*j-d*d
  0 < a ∧ 0 < p ∧ 0 < p*q-r*r ∧ 0 < (p*q-r*r)*u-(q*s*s-2*r*s*t+p*t*t)

def good [Ring R] [LT R] (s : Stats R) (k : R) : Prop :=
  let w := 13*729*s.w
  let m := k*w*w
  let c := 100*w
  let d := s.u.scale (100*19*27)
  let p := s.p.scale (100*25)
  let q := s.q.scale (100*25)
  let r := s.r.scale (100*25)
  0 < w ∧ 0 < k ∧ 0 < c*c-d.dot d ∧
  piv (d.x*d.x-p.dot p+m) (d.x*d.y-p.dot q) (d.x*d.z-p.dot r) (c*d.x-p.dot d)
    (d.y*d.y-q.dot q+m) (d.y*d.z-q.dot r) (c*d.y-q.dot d)
    (d.z*d.z-r.dot r+m) (c*d.z-r.dot d) (c*c-d.dot d-m)

def passes (s : Stats ℤ) : Prop :=
  good s 5400 ∨ good s 7300 ∨ good s 8500 ∨ good s 9300 ∨ good s 9800 ∨ good s 9997

instance (a b c d e f g h i j : ℤ) : Decidable (piv a b c d e f g h i j) := by
  unfold piv
  infer_instance

instance (s : Stats ℤ) (k : ℤ) : Decidable (good s k) := by
  unfold good
  infer_instance

instance (s : Stats ℤ) : Decidable (passes s) := by unfold passes; infer_instance

end Werner.Merge.Sphere
