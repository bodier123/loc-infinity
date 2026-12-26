module

public import Merge.Masked

@[expose] public section
/-! The Zhang–Chen endpoint as a normalized state. This conclusion is
Bell locality for finite menus. No assumption on the number of settings. -/
noncomputable section
open Finset QIT
open scoped Matrix ComplexOrder
namespace Werner.Alignment
open Werner.Merge

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
theorem exchange_eq :
    exchange ι = pairCoordinates ι tensorPowerSwapMatrixTwo := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [pairCoordinates_apply,flip_entry]
  simp [exchange,and_comm]

omit [Nonempty ι] in
theorem exchange_pos : ((1 : PairOp ι) - exchange ι).PosSemidef := by
  have s : exchange ι * exchange ι = 1 := by
    ext i j : 1
    simp [Matrix.mul_apply,exchange,Matrix.one_apply,mul_ite]
  have t : (exchange ι)ᴴ = exchange ι := by
    ext i j : 1
    have e : j = i.swap ↔ i = j.swap := by
      constructor <;> intro h <;> rw [h,Prod.swap_swap]
    simp [exchange,e]
  have h := Matrix.PosSemidef.smul (Matrix.posSemidef_conjTranspose_mul_self (1-exchange ι))
    (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,t,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,s] at h
  convert h using 1
  module

theorem critical_pos : (critical ι 1).PosSemidef := by
  rw [critical,one_mul,one_smul,add_smul,one_smul,add_comm,add_sub_assoc]
  exact (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity)).add exchange_pos

def endpoint (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : MState (ι × ι) :=
  MState.normalizePSD (critical ι 1) critical_pos (by rw [critical_trace]; positivity)

theorem endpoint_matrix : (endpoint ι).m = ((Fintype.card ι:ℝ)^2)⁻¹ • critical ι 1 := by
  rw [endpoint,MState.normalizePSD_matrix,critical_trace]

theorem endpoint_local {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (M : X → POVM A ι) (D : Y → POVM B ι) :
    QIT.Bell.IsLocal (measured (endpoint ι) M D) := by
  rw [← local_iff,← readout_state]
  apply local_of_tests
  intro f u hu
  have h : 0 ≤ slack M D f u (endpoint ι).m := by
    rw [endpoint_matrix,map_smul,smul_eq_mul]
    exact mul_nonneg (by positivity)
      (critical_slack (haar_shift ι) M D f u hu zero_le_one le_rfl)
  change 0 ≤ u * (endpoint ι).m.trace.re - score (readout M D (endpoint ι).m) f at h
  rw [(endpoint ι).tr',Complex.one_re,mul_one] at h
  exact sub_nonneg.mp h

end Werner.Alignment
