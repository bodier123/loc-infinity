module

public import Merge.Sphere.Pivots
public import Merge.Sphere.Signs
public import Merge.Sphere.Certificates
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
/-! Transfer the kernel reductions on integers to weighted sums on real
vectors. The factors of 181 keep all computations integral. -/

noncomputable section
open Finset
namespace Werner.Merge.Sphere

def V.real (v : V ℤ) : V ℝ := ⟨v.x,v.y,v.z⟩
def node (i : Index) := (point i).real
def Stats.real (s : Stats ℤ) : Stats ℝ := ⟨s.w,s.u.real,s.p.real,s.q.real,s.r.real⟩

private theorem good_cast {t : Test} {s : Stats ℤ} {m : ℤ} (g : good t s m) : good t s.real (m:ℝ) := by
  simp only [good,piv,V.dot,V.scale,Stats.real,V.real,Int.cast_id] at g ⊢
  exact_mod_cast g

private theorem valid (t : Test) {s : Stats ℤ} (g : passes s) : ∃ k : ℝ, good t s.real k := by
  cases t
  · rcases g.1 with a|a|a|a|a|a <;> exact ⟨_,good_cast a⟩
  · exact ⟨_,good_cast g.2⟩

private theorem sum_data (a b c : Index) (g : Stats ℤ → ℝ)
    (add : ∀ s t, g (s.add t) = g s + g t) (zero : g (entry ⟨0,0,0⟩ 0) = 0) :
    g (data a b c) = ∑ i, g (entry (point i) (sample a b c i)) := by
  rw [← List.toFinset_finRange 48,List.sum_toFinset _ (List.nodup_finRange _)]
  unfold data
  induction List.finRange 48 with
  | nil => simpa
  | cons i l ih => simp only [List.foldr_cons,add,List.map_cons,List.sum_cons,ih]

def face (j k i : Index) : ℝ := plane (node 0) (node j) (node k) (node i)

private theorem cast_sample (j k i : Index) : (sample 0 j k i:ℝ) = |face j k i| := by
  have e : (plane (point 0) (point j) (point k) (point i) : ℤ) = face j k i := by
    simp [face,node,V.real,plane,V.minus,V.cross,V.dot]
  simp only [sample]
  rw [← e]
  split
  next h => rw [Int.cast_neg, abs_of_neg (by exact_mod_cast h)]
  next h => rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]

theorem nonzero_face {j k : Index} (h : 0 < j) (lt : j < k) :
    (nz (face j k)).Nonempty := by
  obtain ⟨m,c⟩ := valid .forward (certificates j k h lt)
  have u : 0 < (Test.forward.a:ℝ)*32761*(data 0 j k).real.w := c.1
  have e := sum_data 0 j k (fun s => s.real.w)
    (by intros; simp [Stats.real, Stats.add]) (by simp [Stats.real,entry])
  change (data 0 j k).real.w = ∑ i, (sample 0 j k i:ℝ) at e
  by_contra a
  have v (i) : face j k i = 0 := by by_contra b; exact a ⟨i,mem_nz.mpr b⟩
  simp only [e,cast_sample,v,abs_zero,sum_const_zero,mul_zero,lt_self_iff_false] at u

def gap (t : Test) (x y : V ℝ) (i : Index) :=
  (t.a:ℝ)*32761 + (t.b:ℝ)*181*(x.dot (node i) + y.dot (node i)) +
    (t.f:ℝ)*(x.dot (node i))*(y.dot (node i))

private def cost (t : Test) (x y : V ℝ) (s : Stats ℤ) :=
  (t.a:ℝ)*32761*s.real.w + (t.b:ℝ)*181*(s.real.u.dot x + s.real.u.dot y) +
    (t.f:ℝ)*(x.x*s.real.p.dot y + x.y*s.real.q.dot y + x.z*s.real.r.dot y)

theorem mesh (t : Test) {j k : Index} (h : 0 < j) (lt : j < k) {x y : V ℝ} (hx : Ball x) (hy : Ball y) :
    0 ≤ ∑ i, gap t x y i * |face j k i| := by
  obtain ⟨m,c⟩ := valid t (certificates j k h lt)
  have p : 0 ≤ cost t x y (data 0 j k) := good_nonneg c hx hy
  rw [sum_data 0 j k (cost t x y) (by
    intros; simp [cost,Stats.real,Stats.add,V.real,V.dot,V.add]; ring)
    (by simp [cost,Stats.real,V.real,V.scale,V.dot,entry])] at p
  apply p.trans_eq
  apply sum_congr rfl
  intro i _
  simp only [gap,cost,Stats.real,V.real,V.dot,V.scale,entry,node,Int.cast_mul,cast_sample]
  ring

end Werner.Merge.Sphere
