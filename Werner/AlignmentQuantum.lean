import Werner.Alignment
import Werner.SubsetTensor
import Merge.State

/-! The signed operators of §§2–3. A single experiment is used throughout.
The comparison hypotheses below concern actual normalized quantum states,
independently of the score. They include the inactive reference registers. -/
noncomputable section
open Finset
open scoped Kronecker
namespace Werner.Alignment
open Werner.Merge

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {n : ℕ}

/-- Extend QuantumLib's probabilities linearly to signed inputs. -/
def readout (M : X → WordPOVM n A) (D : Y → WordPOVM n B) :
    PairOp (Word n) →ₗ[ℝ] Behavior X Y A B where
  toFun T := fun ⟨a,b,x,y⟩ => (((M x).effects a ⊗ₖ (D y).effects b) * T).trace.re
  map_add' _ _ := by
    funext ⟨a,b,x,y⟩
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c T := by
    funext ⟨a,b,x,y⟩
    simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

theorem readout_state (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (ρ : MState (Word n × Word n)) :
    readout M D ρ.m = (measured ρ M D).realTable := by
  funext ⟨a,b,x,y⟩
  exact (measured_entry ρ M D a b x y).symm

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

def slack (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (f : Behavior X Y A B) (u : ℝ) : PairOp (Word n) →ₗ[ℝ] ℝ where
  toFun T := u*T.trace.re - scoreMap f (readout M D T)
  map_add' T R := by rw [map_add,map_add,Matrix.trace_add,Complex.add_re]; ring
  map_smul' c T := by
    rw [map_smul,map_smul,Matrix.trace_smul]
    simp [Complex.real_smul]
    ring

/-- Q/9 is signed. The trace factor in slack is essential. -/
def scaledFlip : State := (1/72 : ℝ) • flipOp
def white : State := (1/72 : ℝ) • (1 : State)

theorem scaledFlip_trace : scaledFlip.trace = 1/9 := by
  rw [scaledFlip,Matrix.trace_smul,flip_trace,Complex.real_smul]
  norm_num

theorem white_eq : white = (1/8 : ℝ) • scaledFlip + (7/8 : ℝ) • family 0 := by
  unfold white scaledFlip family
  rw [smul_sub,smul_smul,smul_smul,smul_smul]
  norm_num
  abel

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

/-- Unnormalized positive multiples let the two blocks use the same scale.
A witness must give one QuantumLib-local table for the entire menu. -/
def localRay (M : X → WordPOVM n A) (D : Y → WordPOVM n B) (T : PairOp (Word n)) : Prop :=
  ∃ (ρ : MState (Word n × Word n)) (r : ℝ), 0 ≤ r ∧ T = r • ρ.m ∧
    InLocalHull (measured ρ M D).realTable

theorem localRay.slack_nonneg {M : X → WordPOVM n A} {D : Y → WordPOVM n B}
    {T : PairOp (Word n)} (h : localRay M D T) {f : Behavior X Y A B} {u : ℝ}
    (hu : ∀ t : Table X Y A B, score (deterministic t) f ≤ u) :
    0 ≤ slack M D f u T := by
  obtain ⟨ρ,r,hr,rfl,hl⟩ := h
  rw [map_smul,smul_eq_mul]
  apply mul_nonneg hr
  change 0 ≤ u * ρ.m.trace.re - score (readout M D ρ.m) f
  rw [ρ.tr',Complex.one_re,mul_one,readout_state]
  exact sub_nonneg.mpr (ceiling hl hu)

def symBlock (S : Finset ι) :=
  patch S white (family 0) + patch S scaledFlip (family 0)

def stepBlock (S : Finset ι) (h : ℝ) :=
  (1 + coeffZC h * (1/8 : ℝ)^S.card) • patch S white (family 0) -
    coeffZC h • patch S scaledFlip (family 0)

theorem masked_measurement (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (sym : ∀ S : Finset (Fin n), localRay M D (symBlock S))
    (step : ∀ S : Finset (Fin n), S.Nonempty → ∀ h : ℝ, 0 < h → h < 1 →
      localRay M D (stepBlock S h))
    (m : ℕ) (hm : 1 ≤ m) (hn : n ≤ 50*m)
    (ξ : Finset (Fin n) → ℝ) (hξ : ∀ S, |ξ S| ≤ 2) :
    InLocalHull (readout M D (patch ∅ scaledFlip (family 0)) +
      ∑ S ∈ univ.powerset with m ≤ S.card,
        ξ S • readout M D (patch S (candidate - family 0) (family 0))) := by
  refine masked_local _ (fun S => readout M D (patch S (candidate - family 0) (family 0)))
    univ m hm (by simpa using hn) ?_ ξ hξ
  intro f u hu
  let L := slack M D f u
  have lo (S : Finset (Fin n)) : 0 ≤ L (patch S white (family 0)) +
      L (patch S scaledFlip (family 0)) := by
    rw [← map_add]
    exact (sym S).slack_nonneg hu
  have base : 0 ≤ L (patch ∅ scaledFlip (family 0)) := by
    have e : patch (∅ : Finset (Fin n)) white (family 0) = patch ∅ scaledFlip (family 0) := by
      ext i j : 1
      simp [patch]
    have h := lo ∅
    rw [e] at h
    linarith
  refine ⟨fun S => L (patch S scaledFlip (family 0)), of_steps base ?_ ?_, ?_, ?_⟩
  · intro S _
    rw [mix_eq]
    exact neg_le_iff_add_nonneg'.mpr (lo S)
  · intro S hs h hp hu'
    rw [mix_eq,← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_sub]
    exact (step S hs h hp hu').slack_nonneg hu
  · change u * (patch (∅ : Finset (Fin n)) scaledFlip (family 0)).trace.re - _ = _
    simp [trace_patch, family_trace, scoreMap]
  · intro S _ hS
    have hs := card_pos.mp (hm.trans hS)
    rw [term_eq]
    change _ = -(u * (patch S (candidate - family 0) (family 0)).trace.re - _)
    rw [change_trace S hs, Complex.zero_re,mul_zero,zero_sub,neg_neg]
    rfl
end Werner.Alignment
