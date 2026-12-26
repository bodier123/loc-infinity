module

public import Solution.Exclusion
import Solution.Probes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From spans to measurements

Membership of a projection in the complex span of the allowed positive
matrices suffices. Taking the Hermitian part gives a signed resolution.
A single finite bound works for every question in a laboratory.
-/
@[expose] public noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate
namespace Werner.Exclusion

variable {H K A B : Type} [Fintype H] [Fintype K]

/-- Positive combinations can be collected under one reply. -/
inductive Cone (Q : Mat H) (p : Mat H → Prop) : Mat H → Prop where
  | atom {X} : p X → X.PosSemidef → Q * X * Q = X → Cone Q p X
  | zero : Cone Q p 0
  | add {X Y} : Cone Q p X → Cone Q p Y → Cone Q p (X+Y)
  | smul {X} {r : ℝ} : 0 ≤ r → Cone Q p X → Cone Q p (r • X)

namespace Cone
variable {Q X : Mat H} {p : Mat H → Prop}

theorem psd (h : Cone Q p X) : X.PosSemidef := by
  induction h with
  | atom _ hp _ => exact hp
  | zero => exact PosSemidef.zero
  | add _ _ a b => exact a.add b
  | smul hr _ a => exact a.smul hr

theorem supp (h : Cone Q p X) : Q * X * Q = X := by
  induction h with
  | atom _ _ e => exact e
  | zero => simp
  | add _ _ a b => rw [Matrix.mul_add,Matrix.add_mul,a,b]
  | smul _ _ a => rw [Matrix.mul_smul,Matrix.smul_mul,a]

theorem avoids {R Y : Mat K} {q : Mat K → Prop} {T : Mat (H × K)}
    (h : Cone Q p X) (k : Cone R q Y)
    (zero : ∀ U V, p U → q V → value T U V = 0) : value T X Y = 0 := by
  change bilinear T X Y = 0
  induction h with
  | zero => simp
  | add _ _ a b => rw [map_add,LinearMap.add_apply,a,b,add_zero]
  | smul _ _ a => rw [map_smul,LinearMap.smul_apply,a,smul_zero]
  | atom hx _ _ =>
    induction k with
    | zero => simp
    | add _ _ a b => rw [map_add,a,b,add_zero]
    | smul _ _ a => rw [map_smul,a,smul_zero]
    | atom hy _ _ => exact zero _ _ hx hy

end Cone

def generators (Q : Mat H) (p : B → Mat H → Prop) : Set (Mat H) :=
  {X | ∃ b, p b X ∧ X.PosSemidef ∧ Q * X * Q = X}

def Resolves (Q : Mat H) (p : B → Mat H → Prop) : Prop :=
  Q ∈ Submodule.span ℂ (generators Q p)

variable [Fintype B] {Q : Mat H} {p : B → Mat H → Prop}

def Signed (Q : Mat H) (p : B → Mat H → Prop) (X : Mat H) : Prop :=
  ∃ U V : B → Mat H, (∀ b, Cone Q (p b) (U b)) ∧ (∀ b, Cone Q (p b) (V b)) ∧
    (∑ b, U b) - (∑ b, V b) = X

theorem Signed.zero : Signed Q p 0 :=
  ⟨fun _ => 0,fun _ => 0,fun _ => .zero,fun _ => .zero,by simp⟩

theorem Signed.add {X Y : Mat H} (hx : Signed Q p X) (hy : Signed Q p Y) :
    Signed Q p (X+Y) := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hx
  obtain ⟨U',V',hu',hv',rfl⟩ := hy
  refine ⟨fun b => U b + U' b,fun b => V b + V' b,
    fun b => (hu b).add (hu' b),fun b => (hv b).add (hv' b),?_⟩
  rw [sum_add_distrib,sum_add_distrib]
  abel

theorem Signed.one_term {X : Mat H} (h : X ∈ generators Q p) (c : ℝ) :
    Signed Q p (c • X) := by
  classical
  obtain ⟨b,hb,hp,hq⟩ := h
  let f (d : ℝ) (i : B) := if i=b then d • X else 0
  have hf (d : ℝ) (hd : 0 ≤ d) (i : B) : Cone Q (p i) (f d i) := by
    by_cases e : i = b
    · subst i; simpa [f] using Cone.smul hd (Cone.atom hb hp hq)
    · simpa [f,e] using (Cone.zero : Cone Q (p i) 0)
  rcases le_total 0 c with hc|hc
  · exact ⟨f c,fun _ => 0,hf _ hc,fun _ => .zero,by simp [f]⟩
  · exact ⟨fun _ => 0,f (-c),fun _ => .zero,hf _ (neg_nonneg.mpr hc),by simp [f]⟩

theorem Resolves.signed (h : Resolves Q p) (hq : Q.PosSemidef) : Signed Q p Q := by
  have aux {X : Mat H} (hx : X ∈ Submodule.span ℂ (generators Q p)) :
      ∀ c : ℂ, Signed Q p (c • X + (c • X)ᴴ) := by
    induction hx using Submodule.span_induction with
    | mem X hx =>
      intro c
      have hp : X.IsHermitian := by obtain ⟨_,_,e,_⟩ := hx; exact e.isHermitian
      rw [conjTranspose_smul,hp.eq,← add_smul,Complex.star_def,Complex.add_conj]
      exact Signed.one_term hx (2*c.re)
    | zero => intro c; simpa using (Signed.zero (Q := Q) (p := p))
    | add X Y _ _ ix iy =>
      intro c
      rw [smul_add,conjTranspose_add,add_add_add_comm]
      exact (ix c).add (iy c)
    | smul r X _ ih => intro c; rw [smul_smul]; exact ih _
  have hh := aux h (2:ℂ)⁻¹
  rw [conjTranspose_smul,hq.isHermitian.eq,← add_smul,star_inv₀,star_ofNat,
    show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul] at hh
  exact hh

open scoped MatrixOrder in
theorem bound_scalar [DecidableEq H] {P : Mat H} (hp : P.PosSemidef) :
    ∃ d : ℝ, (d • (1 : Mat H) - P).PosSemidef := by
  obtain ⟨R,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let v (i : H) (j : H) := star (R i j)
  have e : star R * R = ∑ i, Probes.proj (v i) := by
    ext j k : 1
    simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.sum_apply,
      Probes.proj,vecMulVec_apply,v]
  let d (i) := (Probes.damping (v i))⁻¹
  refine ⟨∑ i, d i,?_⟩
  rw [e,sum_smul,← sum_sub_distrib,← Matrix.nonneg_iff_posSemidef]
  refine sum_nonneg fun i _ => ?_
  have hd := Probes.damping_pos (v i)
  have h := (Probes.rest_psd (v i)).smul (inv_pos.mpr hd).le
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hd.ne',one_smul] at h
  exact h.nonneg


open scoped MatrixOrder in
theorem Signed.threshold [DecidableEq H] (h : Signed Q p Q)
    (hq : Q.PosSemidef) (sq : Q * Q = Q) :
    ∃ d : ℝ, ∀ L : ℕ, 0 < L → d ≤ L → ∃ o : Offer H B (L+1),
      o.target = Q ∧ ∀ b X, o.part b X → Cone Q (p b) X := by
  obtain ⟨U,V,hu,hv,res⟩ := h
  let P := ∑ b, V b
  have hp : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (sum_nonneg fun b _ => (hv b).psd.nonneg)
  have supp : Q * P * Q = P := by
    unfold P
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun b _ => (hv b).supp
  obtain ⟨d,hd⟩ := bound_scalar hp
  refine ⟨d,fun L hL hle => ?_⟩
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have diff := hd.mul_mul_conjTranspose_same Q
  rw [hq.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,sq,supp] at diff
  have diff' := (hq.smul (sub_nonneg.mpr hle)).add diff
  rw [sub_smul,sub_add_sub_cancel] at diff'
  let C := (L:ℝ)⁻¹ • P
  let D := Q - C
  have hD : D.PosSemidef := by
    have k := diff'.smul (inv_pos.mpr hl).le
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hl.ne',one_smul] at k
    exact k
  have hi : (∑ b, ((↑(L+1:ℕ)):ℝ)⁻¹ • U b) = C + (↑(L+1:ℕ):ℝ)⁻¹ • D := by
    rw [← Finset.smul_sum,sub_eq_iff_eq_add.mp res,smul_add,Nat.cast_add,Nat.cast_one]
    change _ + _ • P = (L:ℝ)⁻¹ • P + _ • (Q - (L:ℝ)⁻¹ • P)
    rw [smul_sub,smul_smul,add_sub_left_comm,← sub_smul]
    rw [show (L:ℝ)⁻¹ - ((L:ℝ)+1)⁻¹ * (L:ℝ)⁻¹ = ((L:ℝ)+1)⁻¹ by field_simp; ring]
  refine ⟨⟨C,D,hp.smul (inv_pos.mpr hl).le,hD,
    fun b => (L:ℝ)⁻¹ • V b,fun b => (↑(L+1:ℕ):ℝ)⁻¹ • U b,
    fun b => (hv b).psd.smul (inv_pos.mpr hl).le,
    fun b => (hu b).psd.smul (by positivity : 0 ≤ (↑(L+1:ℕ):ℝ)⁻¹),
    Finset.smul_sum.symm,hi⟩,add_sub_cancel _ _,?_⟩
  rintro b X (rfl|rfl)
  · exact Cone.smul (inv_pos.mpr hl).le (hv b)
  · exact Cone.smul (by positivity : 0 ≤ (↑(L+1:ℕ):ℝ)⁻¹) (hu b)

theorem uniform [DecidableEq H] [Finite A] {Q : A → Mat H} {p : A → B → Mat H → Prop}
    (h : ∀ a, Resolves (Q a) (p a))
    (hq : ∀ a, (Q a).PosSemidef) (sq : ∀ a, Q a * Q a = Q a) :
    ∃ r : ℕ, 0 < r ∧ ∃ o : A → Offer H B r, (∀ a, (o a).target = Q a) ∧
      ∀ a b X, (o a).part b X → Cone (Q a) (p a b) X := by
  choose d hd using fun a => ((h a).signed (hq a)).threshold (hq a) (sq a)
  obtain ⟨u,hu⟩ := (Set.finite_range d).bddAbove
  obtain ⟨L,hL⟩ := exists_nat_gt (max 0 u)
  have h0 : 0 < L := by exact_mod_cast (le_max_left 0 u).trans_lt hL
  choose o ho hc using fun a => hd a L h0
    ((hu (Set.mem_range_self a)).trans ((le_max_right 0 u).trans hL.le))
  exact ⟨L+1,Nat.succ_pos _,o,ho,hc⟩

variable [DecidableEq H] [DecidableEq K] [Fintype A] [Nonempty A] [Nonempty B]
  {T : Mat (H × K)} {e : ℝ}

theorem violates_of_spans (ht : T.PosSemidef) (h1 : T.trace = 1)
    {Q : A → Mat K} (hq : ∀ a, (Q a).PosSemidef) (sq : ∀ a, Q a * Q a = Q a)
    (cost : ∀ a, marginal T (1-Q a) ≤ e)
    (he : 0 ≤ e) (hsmall : Fintype.card A * e < 1)
    (U : A → B → Mat H → Prop) (V : A → B → Mat K → Prop)
    (alice : ∀ f : A → B, Resolves 1 (fun a => U a (f a)))
    (bob : ∀ a, Resolves (Q a) (V a))
    (zero : ∀ a b X Y, U a b X → V a b Y → value T X Y = 0) :
    ∃ r n : ℕ, 0 < r ∧ 0 < n ∧ ¬ Tables (copies (Fin r × Fin n) T) := by
  classical
  obtain ⟨r,hr,u,hu,huc⟩ := uniform alice (fun _ => PosSemidef.one) (fun _ => one_mul _)
  obtain ⟨b,hb,v,hv,hvc⟩ := uniform bob hq sq
  have miss (a) : (1-Q a).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1-Q a)
    rw [conjTranspose_sub,conjTranspose_one,(hq a).isHermitian.eq,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,sq,
      sub_self,sub_zero] at h
    exact h
  let t : Test T A B r b e :=
    ⟨u,v,hu,fun a => 1-Q a,miss,fun a => by rw [hv,add_sub_cancel],cost,
      fun f a _ _ hx hy => (huc f a _ hx).avoids (hvc a (f a) _ hy) (zero a (f a))⟩
  obtain ⟨n,hn,no⟩ := Test.violates ht h1 hr hb he hsmall t
  exact ⟨r,n,hr,hn,no⟩

end Werner.Exclusion
