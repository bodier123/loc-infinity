module

public import Dichotomy.Matrix
public import Dichotomy.Law

@[expose] public section
/-! The pure Bell endpoint. The original central budget buys identity,
so the limit is one. A half budget restores the half limit in this case. -/
noncomputable section
open Finset Filter Topology
open scoped ComplexOrder
namespace Dichotomy.Edge
open Mat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type}

/-- A normalized ensemble of conditional projectors. For a Bell state use
weight 1/D and a rank-one orthonormal resolution. -/
structure BasisData (ι Ω : Type) [Fintype ι] [DecidableEq ι] where
  w : ι → ℝ
  P : ι → M ι
  τ : Ω → ι → M ι
  existsRow : Nonempty Ω
  wn : ∀ i, 0 ≤ w i
  hp : ∀ i, eff (P i)
  proj : ∀ i, P i * P i = P i
  yn : ∀ r i, (τ r i).PosSemidef
  total : ∑ i, w i * tr (P i) = 1

namespace BasisData
variable (A : BasisData ι Ω)

/-- A matrix Z is in budget b when its *weighted* trace cost on the
projector test is at most b. For the Bell basis this is Tr Z / D. -/
def values (b : ℝ) : Set ℝ :=
  {s | ∃ (r : Ω) (Z : M ι), Z.PosSemidef ∧ (∑ i, A.w i * pay Z (A.P i)) ≤ b ∧
      ∀ F : ι → M ι, (∀ i, eff (F i)) →
        s + (∑ i, A.w i * pay (A.P i) (F i)) ≤
        1 + (∑ i, pay (A.τ r i) (F i)) + (∑ i, A.w i * pay Z (F i))}

def score (b : ℝ) := sSup (A.values b)

theorem cap {b s : ℝ} (h : s ∈ A.values b) : s ≤ 1 := by
  obtain ⟨r,Z,_,_,hh⟩ := h
  have a := hh (fun _ => 0) (fun _ => ⟨Matrix.PosSemidef.zero, by simpa using
    (Matrix.PosSemidef.one : (1:M ι).PosSemidef)⟩)
  simpa [pay,tr] using a

theorem floor_mem {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) : b ∈ A.values b := by
  obtain ⟨r⟩ := A.existsRow
  have sc : ∀ E : M ι, pay (b • (1 : M ι)) E = b * tr E := by
    intro E
    simp [pay,tr,Matrix.smul_mul,Matrix.trace_smul]
  have ps : (b • (1:M ι)).PosSemidef := by
    have h := Matrix.PosSemidef.diagonal (show (0 : ι → ℂ) ≤ fun _ => (b : ℂ) from
      fun _ => Complex.nonneg_iff.mpr ⟨hb,by simp⟩)
    convert h using 1
    ext i j
    by_cases he : i=j <;> simp [he,Matrix.one_apply,Matrix.diagonal_apply]
  refine ⟨r,b • (1 : M ι),ps,?_,?_⟩
  · simp only [sc]
    rw [show (∑ i, A.w i * (b * tr (A.P i))) = b * (∑ i, A.w i * tr (A.P i)) by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,A.total,mul_one]
  intro F hf
  have p : (∑ i, A.w i * pay (A.P i) (F i)) ≤ 1 := by
    rw [← A.total]
    apply sum_le_sum
    intro i _
    have j := pay_le (A.hp i).1 (hf i).2
    rw [show pay (A.P i) 1 = tr (A.P i) by simp [pay]] at j
    exact mul_le_mul_of_nonneg_left j (A.wn i)
  have q : b * (∑ i, A.w i * pay (A.P i) (F i)) ≤ ∑ i, A.w i * pay (b • (1 : M ι)) (F i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have j := pay_le (hf i).1 (A.hp i).2
    unfold pay tr at j
    rw [Matrix.trace_mul_comm,Matrix.mul_one] at j
    rw [sc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j hb) (A.wn i)
  have y : 0 ≤ ∑ i, pay (A.τ r i) (F i) := sum_nonneg fun i _ => pay_pos (A.yn r i) (hf i).1
  linarith only [q,y,mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr p)]

theorem full : A.score 1 = 1 := by
  have h := A.floor_mem zero_le_one le_rfl
  exact le_antisymm (csSup_le ⟨1,h⟩ (fun _ h => A.cap h))
    (le_csSup ⟨1,fun _ h => A.cap h⟩ h)

theorem bounds {b q : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (cheap : ∀ r, (∑ i, pay (A.τ r i) (A.P i)) ≤ q) :
    b ≤ A.score b ∧ A.score b ≤ b + q := by
  have h := A.floor_mem hb hb'
  refine ⟨le_csSup ⟨1,fun _ h => A.cap h⟩ h,csSup_le ⟨b,h⟩ ?_⟩
  rintro s ⟨r,Z,_,hz,hh⟩
  have j := hh A.P A.hp
  have eq (i) : pay (A.P i) (A.P i) = tr (A.P i) := by rw [pay,A.proj]
  simp only [eq,A.total] at j
  linarith [cheap r]
end BasisData

theorem corrected_half {I R : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (A : ∀ n, BasisData (I n) (R n)) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (cheap : ∀ n r, (∑ i, pay ((A n).τ r i) ((A n).P i)) ≤ q^n) :
    Tendsto (fun n => (A n).score (1/2)) atTop (𝓝 (1/2)) := by
  have b (n : ℕ) := (A n).bounds (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (cheap n)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).const_add (1/2)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (b n).1) (Eventually.of_forall fun n => (b n).2)
end Dichotomy.Edge
