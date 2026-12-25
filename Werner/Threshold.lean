module

public import Werner.Recurrence
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
/-!
A finite version of the layer-cake calculation, valid for signed response
vectors. Ties and negative coefficients are allowed. The minimum kernel
replaces the integral of the square of a threshold sum.
-/
noncomputable section
open Finset
namespace Werner

theorem minPSD {A : Type} (s : Finset A) (p d : A → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * min (d i) (d j) := by
  classical
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨k,hk,hmin⟩ := exists_min_image s d hs
    let f (i j : A) := p i * p j * min (d i - d k) (d j - d k)
    have hshift : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
      have hn (i : A) (hi : i ∈ s.erase k) : 0 ≤ d i - d k :=
        sub_nonneg.mpr (hmin _ (mem_of_mem_erase hi))
      have hh := ih _ (erase_ssubset hk) (fun i => d i - d k) hn
      rw [← sum_erase_add _ _ hk]
      have hz : ∑ j ∈ s, f k j = 0 := by
        apply sum_eq_zero
        intro j hj
        simp [f, min_eq_left (sub_nonneg.mpr (hmin _ hj))]
      rw [hz, add_zero]
      convert hh using 1
      apply sum_congr rfl
      intro i hi
      rw [← sum_erase_add _ (f i) hk]
      simp [f, min_eq_right (hn i hi)]
    have hid : (∑ i ∈ s, ∑ j ∈ s, p i*p j*min (d i) (d j)) =
        (∑ i ∈ s, ∑ j ∈ s, f i j) + (∑ i ∈ s, p i)^2 * d k := by
      rw [sq, sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp [f]
      rcases le_total (d i) (d j) with h | h
      · rw [min_eq_left h, min_eq_left (sub_le_sub_right h _)]; ring
      · rw [min_eq_right h, min_eq_right (sub_le_sub_right h _)]; ring
    rw [hid]
    exact add_nonneg hshift (mul_nonneg (sq_nonneg _) (hd _ hk))

theorem threshold {A : Type} [Fintype A] (p r : A → ℝ) (g : ℝ)
    (hp : ∑ i, p i = 1) (hg : ∀ i, r i ≤ g) :
    (∑ i, ∑ j, p i*p j*|r i-r j|) ≤ 2*(g-∑ i, p i*r i) := by
  let d (i : A) := g-r i
  have h := minPSD univ p d (fun i _ => sub_nonneg.mpr (hg i))
  have identity : (∑ i, ∑ j, p i*p j*|r i-r j|) =
      (∑ i, p i*d i)*(∑ j, p j) + (∑ i, p i)*(∑ j, p j*d j) -
      2*(∑ i, ∑ j, p i*p j*min (d i) (d j)) := by
    rw [sum_mul,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [d]
    rcases le_total (r i) (r j) with h' | h'
    · rw [abs_of_nonpos (sub_nonpos.mpr h'),min_eq_right (sub_le_sub_left h' _)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h'),min_eq_left (sub_le_sub_left h' _)]; ring
  have hs : ∑ i, p i*d i = g-∑ i, p i*r i := by
    simp only [d,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  rw [identity,hs,hp]
  linarith

/-- Continuous tests suffice. No positivity on arbitrary unbounded functions. -/
structure Mean (Ω : Type) [TopologicalSpace Ω] where
  E : C(Ω,ℝ) →ₗ[ℝ] ℝ
  mono : Monotone E
  norm : E 1 = 1

variable {Ω : Type} [TopologicalSpace Ω]
/-- Evaluation at one point, used for scalar converses. -/
def Mean.point (z : Ω) : Mean Ω where
  E := { toFun := fun f => f z, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  mono := fun _ _ h => h z
  norm := rfl

def pos (p : C(Ω,ℝ)) := p ⊔ 0
def neg (p : C(Ω,ℝ)) := (-p) ⊔ 0
def SignBound (μ : Mean Ω) (a : ℝ) (p w : C(Ω,ℝ)) : Prop :=
  μ.E (neg p * w) ≤ a * μ.E (pos p * w)

theorem Mean.nonneg (μ : Mean Ω) (f : C(Ω,ℝ)) (h : ∀ z, 0 ≤ f z) : 0 ≤ μ.E f := by
  simpa using μ.mono (show 0 ≤ f from ContinuousMap.le_def.mpr h)

theorem Mean.const (μ : Mean Ω) (c : ℝ) : μ.E (ContinuousMap.const Ω c) = c := by
  have h : ContinuousMap.const Ω c = c • (1 : C(Ω,ℝ)) := by ext; simp
  rw [h,map_smul,μ.norm,smul_eq_mul,mul_one]

private theorem pairPoint (x y t : ℝ) :
    (max x 0-3*max (-x) 0)*|y*t|+(max y 0-3*max (-y) 0)*|x*t| ≤ 2*(x*y*|t|) := by
  rw [abs_mul, abs_mul]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),max_eq_left hy,
        max_eq_right (neg_nonpos.mpr hy),abs_of_nonneg hx,abs_of_nonneg hy]
    exact le_of_eq (by ring)
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),max_eq_right hy,
        max_eq_left (neg_nonneg.mpr hy),abs_of_nonneg hx,abs_of_nonpos hy]
    exact le_of_eq (by ring)
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),max_eq_left hy,
        max_eq_right (neg_nonpos.mpr hy),abs_of_nonpos hx,abs_of_nonneg hy]
    exact le_of_eq (by ring)
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),max_eq_right hy,
        max_eq_left (neg_nonneg.mpr hy),abs_of_nonpos hx,abs_of_nonpos hy]
    linarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy) (abs_nonneg t)]

theorem pair_nonneg (μ : Mean Ω) (p q t : C(Ω,ℝ)) {a : ℝ} (ha : a ≤ 1/3)
    (hp : SignBound μ a p |q*t|) (hq : SignBound μ a q |p*t|) :
    0 ≤ μ.E (p*q*|t|) := by
  have aux (f h : C(Ω,ℝ)) (hs : SignBound μ a f |h|) :
      0 ≤ μ.E (pos f * |h| - (3:ℝ) • (neg f * |h|)) := by
    rw [map_sub,map_smul,smul_eq_mul]
    have hpos : 0 ≤ μ.E (pos f * |h|) :=
      μ.nonneg _ (fun z => mul_nonneg (le_max_right (f z) 0) (abs_nonneg (h z)))
    unfold SignBound at hs
    linarith [mul_le_mul_of_nonneg_right ha hpos]
  have hm := μ.mono (show
      (pos p * |q*t| - (3:ℝ) • (neg p * |q*t|)) +
      (pos q * |p*t| - (3:ℝ) • (neg q * |p*t|)) ≤
       (2:ℝ) • (p*q*|t|) from by
    apply ContinuousMap.le_def.mpr
    intro z
    have h := pairPoint (p z) (q z) (t z)
    simp only [sub_mul,mul_assoc] at h
    simpa only [pos,neg,ContinuousMap.add_apply,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.abs_apply,ContinuousMap.smul_apply,
      ContinuousMap.sup_apply,ContinuousMap.neg_apply,ContinuousMap.zero_apply,
      smul_eq_mul,mul_assoc] using h)
  rw [map_add,map_smul,smul_eq_mul] at hm
  linarith [aux _ _ hp,aux _ _ hq]

/-- The single-measurement support inequality, tested against any upper bound. -/
theorem support {A : Type} [Fintype A] (μ : Mean Ω) (p r : A → C(Ω,ℝ))
    (g : C(Ω,ℝ)) (hp : ∀ z, ∑ i, p i z = 1) (hg : ∀ i z, r i z ≤ g z)
    (pairs : ∀ i j, 0 ≤ μ.E (p i * p j * |r i-r j|)) :
    μ.E (∑ i, p i*r i) ≤ μ.E g := by
  have hm := μ.mono (show (∑ i, ∑ j, p i*p j*|r i-r j|) ≤
      (2:ℝ) • (g-∑ i, p i*r i) from by
    apply ContinuousMap.le_def.mpr
    intro z
    simpa only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.abs_apply,
      ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul] using
        threshold (fun i => p i z) (fun i => r i z) (g z) (hp z) (fun i => hg i z))
  rw [map_smul,smul_eq_mul,map_sub] at hm
  have hn : 0 ≤ μ.E (∑ i, ∑ j, p i*p j*|r i-r j|) := by
    simp only [map_sum]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => pairs i j
  linarith

end Werner
