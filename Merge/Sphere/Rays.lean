module

public import Merge.Sphere.Amplitudes
public import Merge.PhaseMoments
public import Mathlib.Data.Fintype.Perm

@[expose] public section
/-! The two qubit amplitudes occupy disjoint triples in the eight-letter
alphabet. A common permutation and fourth-root noise act on both rays.
The pure state at the opposite Bloch vector is the positive Alice ray. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Sphere
open Lending

abbrev Perm := Equiv.Perm Letter
abbrev Layout := Perm × Six.Noise
abbrev Seed := Layout × Index

def block (v : V ℝ) (i : Letter) : ℂ :=
  if i.val < 3 then north v else if i.val < 6 then south v else 0

def ray (c : Layout) (v : V ℝ) (i : Letter) := Six.ph (c.2 i) * block v (c.1 i)
def Q₀ (v : V ℝ) := pr (block v)
def K₀ (v : V ℝ) (i k : Letter) := (182 * Q₀ (opp v) i k - Q₀ v i k)/181
def Q (s : Seed) := pr (ray s.1 (direction s.2))
def K (s : Seed) (i k : Letter) :=
  (182 * pr (ray s.1 (opp (direction s.2))) i k - Q s i k)/181

theorem block_unit {v : V ℝ} (h : UnitV v) : ∑ i, Q₀ v i i = 1 := by
  simp +decide [Q₀, pr, block, Letter, Fin.sum_univ_succ,north_sq h,south_sq h]
  ring

theorem block_kernel_unit {v : V ℝ} (h : UnitV v) : ∑ i, K₀ v i i = 1 := by
  simp only [K₀,← sum_div,sum_sub_distrib,← mul_sum,block_unit h,block_unit (unit_opp h)]
  norm_num

theorem ray_unit (c : Layout) {v : V ℝ} (h : UnitV v) : ∑ i, pr (ray c v) i i = 1 := by
  have e (i) : pr (ray c v) i i = Q₀ v (c.1 i) (c.1 i) := by
    rw [pr,ray,map_mul,mul_mul_mul_comm,Six.ph_unit,one_mul]
    rfl
  simp_rw [e]
  rw [Equiv.sum_comp c.1 (fun i => Q₀ v i i),block_unit h]

theorem Q_unit (s : Seed) : ∑ i, Q s i i = 1 := ray_unit _ (direction_unit _)
theorem K_unit (s : Seed) : ∑ i, K s i i = 1 := by
  simp only [K,← sum_div,sum_sub_distrib,← mul_sum,ray_unit _ (unit_opp (direction_unit _)),Q_unit]
  norm_num

theorem K_star (s : Seed) (i k : Letter) : conj (K s i k) = K s k i := by
  simp only [K,Q,pr,map_div₀,map_sub,map_mul,map_ofNat,starRingEnd_self_apply]
  ring

private theorem diag_aff (m : ℂ) (b : ℝ) : Aff (fun v => (m*((1+b*v.z:ℝ):ℂ)/6).re) := by
  refine ⟨m.re/6,⟨0,0,m.re*b/6⟩,?_⟩
  intro v _
  simp [V.dot, Complex.mul_re]; ring

theorem ray_aff (m : ℂ) (c : Layout) (i k : Letter) :
    Aff (fun v => (m * pr (ray c v) i k).re) := by
  let d := m * (Six.ph (c.2 i) * conj (Six.ph (c.2 k)))
  have eq (v) : m * pr (ray c v) i k = d * Q₀ v (c.1 i) (c.1 k) := by
    simp only [d, pr, ray, Q₀, map_mul]; ring
  simp_rw [eq]
  have a : Aff (fun v => (d * (north v * conj (north v))).re) := by
    obtain ⟨x,y,t⟩ := diag_aff d 1
    refine ⟨x,y,fun v hv => ?_⟩
    simp only [north_sq hv]
    simpa [mul_div_assoc] using t v hv
  have b : Aff (fun v => (d * (south v * conj (south v))).re) := by
    obtain ⟨x,y,t⟩ := diag_aff d (-1)
    refine ⟨x,y,fun v hv => ?_⟩
    simp only [south_sq hv]
    simpa [mul_div_assoc,sub_eq_add_neg] using t v hv
  have e : Aff (fun v => (d * (south v * conj (north v))).re) := by
    refine ⟨0,⟨d.re/6,-d.im/6,0⟩,fun v hv => ?_⟩
    simp [mixed hv,crossTerm,V.dot,Complex.mul_re]; ring
  have f : Aff (fun v => (d * (north v * conj (south v))).re) := by
    refine ⟨0,⟨d.re/6,d.im/6,0⟩,fun v hv => ?_⟩
    have u := congrArg (starRingEnd ℂ) (mixed hv)
    simp only [map_mul,starRingEnd_self_apply] at u
    simp only [mul_comm (north v),u]
    simp [crossTerm,V.dot,Complex.mul_re,map_ofNat]; ring
  have z : Aff (fun _ => 0) := ⟨0,⟨0,0,0⟩,by simp [V.dot]⟩
  unfold Q₀ pr block
  by_cases hi : (c.1 i).val < 3 <;> by_cases hj : (c.1 i).val < 6 <;>
    by_cases hk : (c.1 k).val < 3 <;> by_cases hl : (c.1 k).val < 6 <;>
      simp only [hi,hj,hk,hl,if_true,if_false,map_zero,zero_mul,mul_zero,Complex.zero_re] <;>
      assumption

end Werner.Merge.Sphere
