module

public import Werner.Alignment
public import Werner.SeparableLocal
public import Werner.SubsetTensor
public import Merge.State

@[expose] public section
/-! The signed operators of §§2–3. A single experiment is used throughout.
The score comparisons include the inactive reference registers. The Haar
argument in Merge.HaarComparison discharges the symmetric one. -/
noncomputable section
open Finset
open scoped Kronecker
namespace Werner.Alignment
open Werner.Merge

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {n : ℕ}

def scoreMap (f : Behavior X Y A B) : Behavior X Y A B →ₗ[ℝ] ℝ where
  toFun P := score P f
  map_add' _ _ := by simp only [score,rowScore,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c P := by simp only [score,rowScore,Pi.smul_apply,smul_eq_mul,mul_assoc,
    mul_sum,RingHom.id_apply]

theorem ceiling {P f : Behavior X Y A B} {u : ℝ} (h : InLocalHull P)
    (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u) : score P f ≤ u := by
  refine convexHull_min ?_ (convex_halfSpace_le (scoreMap f).isLinear u) h
  rintro _ ⟨t,rfl⟩
  exact hu t

def slack {κ : Type} [Fintype κ] [DecidableEq κ] (M : X → POVM A κ) (D : Y → POVM B κ)
    (f : Behavior X Y A B) (u : ℝ) : PairOp κ →ₗ[ℝ] ℝ where
  toFun T := u*T.trace.re - scoreMap f (readout M D T)
  map_add' T R := by rw [map_add,map_add,Matrix.trace_add,Complex.add_re]; ring
  map_smul' c T := by
    rw [map_smul,map_smul,Matrix.trace_smul]
    simp [Complex.real_smul]
    ring

/-- Q/9 is signed. The trace factor in slack is essential. -/
def scaledFlip : PairMatrix := (1/72 : ℝ) • flipOp
def white : PairMatrix := (1/72 : ℝ) • (1 : PairMatrix)

theorem scaledFlip_trace : scaledFlip.trace = 1/9 := by
  rw [scaledFlip,Matrix.trace_smul,flip_trace,Complex.real_smul]
  norm_num

theorem white_eq : white = (1/8 : ℝ) • scaledFlip + (7/8 : ℝ) • family 0 := by
  unfold white scaledFlip family
  rw [smul_sub,smul_smul,smul_smul,smul_smul]
  norm_num

theorem difference_eq :
    candidate - family 0 = (-9/1448 : ℝ) • scaledFlip + (1/1448 : ℝ) • family 0 := by
  rw [candidate_eq,scaledFlip,family,family,smul_sub,smul_smul,smul_smul,smul_smul]
  module

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mix_eq (L : PairOp (ι → Letter) →ₗ[ℝ] ℝ) (S : Finset ι) :
    mix (fun T => L (patch T scaledFlip (family 0))) S = L (patch S white (family 0)) := by
  conv => rhs; rw [white_eq, patch_expand, map_sum]
  simp only [mix,weight,map_smul,smul_eq_mul]

theorem term_eq (L : PairOp (ι → Letter) →ₗ[ℝ] ℝ) (S : Finset ι) :
    term (fun T => L (patch T scaledFlip (family 0))) S =
      L (patch S (candidate - family 0) (family 0)) := by
  conv => rhs; rw [difference_eq, patch_expand, map_sum]
  simp only [term,map_smul,smul_eq_mul]

theorem change_trace (S : Finset ι) (hs : S.Nonempty) :
    (patch S (candidate - family 0) (family 0)).trace = 0 := by
  obtain ⟨i,hi⟩ := hs
  rw [trace_patch]
  exact prod_eq_zero (mem_univ i) (by rw [if_pos hi,candidate_eq,Matrix.trace_sub,
    family_trace, family_trace, sub_self])

def symBlock (S : Finset ι) :=
  patch S white (family 0) + patch S scaledFlip (family 0)

def criticalBlock (S : Finset ι) :=
  (1 + (1/8 : ℝ)^S.card) • patch S white (family 0) - patch S scaledFlip (family 0)

theorem tests_of_slacks (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (sym : ∀ f u, (∀ t : Table X Y A B, score (deterministic t) f ≤ u) →
      ∀ S : Finset (Fin n), 0 ≤ slack M D f u (symBlock S))
    (crit : ∀ f u, (∀ t : Table X Y A B, score (deterministic t) f ≤ u) →
      ∀ S : Finset (Fin n), S.Nonempty → 0 ≤ slack M D f u (criticalBlock S))
    (f : Behavior X Y A B) (u : ℝ)
    (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u) :
    ∃ b : Finset (Fin n) → ℝ, Tests b ∧
      b ∅ = u-score (readout M D (patch ∅ scaledFlip (family 0))) f ∧
      ∀ S : Finset (Fin n), S.Nonempty → score (readout M D (patch S (candidate - family 0) (family 0))) f =
        -term b S := by
  let L := slack M D f u
  have lo (S : Finset (Fin n)) : 0 ≤ L (patch S white (family 0)) +
      L (patch S scaledFlip (family 0)) := by
    rw [← map_add]
    exact sym f u hu S
  have base : 0 ≤ L (patch ∅ scaledFlip (family 0)) := by
    have e : patch (∅ : Finset (Fin n)) white (family 0) = patch ∅ scaledFlip (family 0) := by
      ext i j : 1
      simp [patch]
    have h := lo ∅
    rw [e] at h
    linarith
  refine ⟨fun S => L (patch S scaledFlip (family 0)), ⟨base,?_,?_⟩, ?_, ?_⟩
  · intro S _
    rw [mix_eq]
    exact neg_le_iff_add_nonneg'.mpr (lo S)
  · intro S hs
    have H : 0 ≤ L (criticalBlock S) := crit f u hu S hs
    rw [mix_eq]
    simpa only [criticalBlock,map_sub,map_smul,smul_eq_mul,sub_nonneg] using H
  · change u * (patch (∅ : Finset (Fin n)) scaledFlip (family 0)).trace.re - _ = _
    simp [trace_patch, family_trace, scoreMap]
  · intro S hs
    rw [term_eq]
    change _ = -(u * (patch S (candidate - family 0) (family 0)).trace.re - _)
    rw [change_trace S hs, Complex.zero_re,mul_zero,zero_sub,neg_neg]
    rfl
end Werner.Alignment
