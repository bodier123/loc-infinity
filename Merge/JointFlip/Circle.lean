import Merge.JointFlip.Certificates
import Merge.JointFlip.Knots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The vertices (cosine,sine) of the regular dodecagon. The twelve
test directions with a zero at (1,0) are indexed by cotangent of the
half-angle. The value at (1,0) is immaterial because its weight is zero. -/

noncomputable section
open Finset
namespace Werner.Merge.Lending.JointFlip

def cosine (r : ℝ) : Fin 12 → ℝ :=
  ![1, r/2, 1/2, 0, -1/2, -r/2, -1, -r/2, -1/2, 0, 1/2, r/2]

def sine (r : ℝ) : Fin 12 → ℝ :=
  ![0, 1/2, r/2, 1, r/2, 1/2, 0, -(1/2), -(r/2), -1, -(r/2), -(1/2)]

def knot (r : ℝ) : Fin 12 → ℝ :=
  ![0, 2+r, r, 1, r/3, 2-r, 0, -(2-r), -(r/3), -1, -r, -(2+r)]

def weightGap (x y u v c s : ℝ) :=
  19 + 23*((x+u)*c + (y+v)*s) + 27*(x*c+y*s)*(u*c+v*s)

def direction (r x y u v a b : ℝ) :=
  ∑ i, weightGap x y u v (cosine r i) (sine r i) *
    |a*(1-cosine r i) - b*sine r i|

variable {r x y u v : ℝ}

private def rev : Fin 12 → Fin 12 :=
  ![0,11,10,9,8,7,6,5,4,3,2,1]

private def flip : Equiv.Perm (Fin 12) :=
  ⟨rev,rev,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

theorem reflect (r x y u v t : ℝ) : direction r x y u v (-t) 1 =
    direction r x (-y) u (-v) t 1 := by
  have a (i : Fin 12) : cosine r (flip i) = cosine r i := by
    fin_cases i <;> rfl
  have b (i : Fin 12) : sine r (flip i) = -sine r i := by
    fin_cases i
    · change (0:ℝ) = -0; norm_num
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change (0:ℝ) = -0; norm_num
    · exact (neg_neg (1/2 : ℝ)).symm
    · exact (neg_neg (r/2)).symm
    · exact (neg_neg (1 : ℝ)).symm
    · exact (neg_neg (r/2)).symm
    · exact (neg_neg (1/2 : ℝ)).symm
  rw [direction,← Equiv.sum_comp flip (fun i =>
    weightGap x y u v (cosine r i) (sine r i) * |(-t)*(1-cosine r i) - 1*sine r i|),direction]
  apply sum_congr rfl
  intro i _
  simp only [a,b]
  rw [show -t*(1-cosine r i)-1*(-sine r i) = -(t*(1-cosine r i)-1*sine r i) by ring,abs_neg]
  unfold weightGap
  ring

private theorem polar (h : Root r) (i : Fin 12) : 0 ≤ 1-cosine r i ∧
    (1-cosine r i)*knot r i = sine r i := by
  obtain ⟨l,t⟩ := h.bounds
  fin_cases i <;> norm_num [cosine,knot,sine] <;> try constructor
  all_goals linarith only [h.sq,l,t]

/-- If the form is nonnegative for each of the six representative
second zeros, it is nonnegative for any testing line through (1,0). -/
theorem from_knots (h : Root r) (hx : UnitDisk x y) (hu : UnitDisk u v)
    (six : ∀ {x y u v : ℝ}, UnitDisk x y → UnitDisk u v →
      ∀ t ∈ ({2+r,r,1,r/3,2-r,0} : Finset ℝ), 0 ≤ direction r x y u v t 1)
    (a b : ℝ) : 0 ≤ direction r x y u v a b := by
  let w (i : Fin 12) := weightGap x y u v (cosine r i) (sine r i) * (1-cosine r i)
  have eq (p q : ℝ) :
      direction r x y u v p q = ∑ i, w i * |p - q*knot r i| := by
    apply sum_congr rfl
    intro i _
    have e : p*(1-cosine r i) - q*sine r i = (1-cosine r i)*(p-q*knot r i) := by
      rw [← (polar h i).2]; ring
    rw [e,abs_mul,abs_of_nonneg (polar h i).1]
    exact (mul_assoc _ _ _).symm
  rw [eq]
  apply knots_hom _ _ 0 3 (by change (0:ℝ) ≠ 1; norm_num)
  intro j
  suffices 0 ≤ direction r x y u v (knot r j) 1 by simpa only [eq,one_mul] using this
  have p := six hx hu
  have q (t) (ht : t ∈ ({2+r,r,1,r/3,2-r,0} : Finset ℝ)) :
      0 ≤ direction r x y u v (-t) 1 := by
    rw [reflect]
    apply six _ _ t ht
    · simpa [UnitDisk] using hx
    · simpa [UnitDisk] using hu
  fin_cases j
  · exact p 0 (by simp)
  · exact p (2+r) (by simp)
  · exact p r (by simp)
  · exact p 1 (by simp)
  · exact p (r/3) (by simp)
  · exact p (2-r) (by simp)
  · exact p 0 (by simp)
  · exact q (2-r) (by simp)
  · exact q (r/3) (by simp)
  · exact q 1 (by simp)
  · exact q r (by simp)
  · exact q (2+r) (by simp)

end Werner.Merge.Lending.JointFlip
