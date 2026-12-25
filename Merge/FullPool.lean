module

public import Merge.WordPhases

@[expose] public section
/-! Exact full sum. No pair or seed is discarded. This calculation uses
one joint POVM with 12 · 8^n outcomes and one allowed score per outcome. -/
noncomputable section
open Finset
namespace Werner.Merge.Lending.Wheel
open Probe (active scale R G)
variable {n : ℕ}

theorem rotated_sum (x y : Word n) (z : Seeds n) (h : ∀ j, active (z j) ≠ 0) :
    (∑ d, ∑ e, kernel (G z) (coordinate x d z) (coordinate y e z)) =
      144*(baseline - slope * G z ^ 2) := by
  have r (v : Word n) : Stable (angleWord v z) :=
    stable_prod _ (fun j => phase_live _ _ (h j))
  have e (d : Dial) : (∑ e, kernel (G z) (coordinate x d z) (coordinate y e z)) =
      ∑ e, kernel (G z) (coordinate x d z) (tick e).re :=
    r y (fun t => kernel (G z) (coordinate x d z) t.re)
  simp only [e]
  exact (r x (fun t => ∑ e, kernel (G z) t.re (tick e).re)).trans (dial_sum _)

theorem count_scale (n : ℕ) : (Fintype.card (Word n) : ℝ) * scale n = 1 := by
  simp [Word,Letter,Fintype.card_fun,scale,div_pow]

theorem live_total (z : Seeds n) (h : ∀ j, active (z j) ≠ 0) :
    signedTotal (signedRow (measure n)) (scores n) z =
      scale n * (baseline - slope * G z ^ 2) := by
  let p (a : Label n) := signedRow (measure n) a z
  let r (a : Label n) := scores n a z
  let s := scale n
  have u (x y : Word n) (d e : Dial) :
      p (x,d) * p (y,e) * |r (x,d) - r (y,e)| =
        (s^3/144) * kernel (G z) (coordinate x d z) (coordinate y e z) := by
    dsimp only [p,r,s]
    rw [row_eq x d z h,row_eq y e z h,score_eq,score_eq,← mul_sub,abs_mul,
      abs_of_nonneg (show 0 ≤ scale n by unfold scale; positivity)]
    unfold kernel
    ring
  have v (x y : Word n) :
      (∑ d, ∑ e, p (x,d)*p (y,e)*|r (x,d)-r (y,e)|) =
        s^3 * (baseline - slope * G z ^ 2) := by
    simp only [u,← mul_sum,rotated_sum x y z h]
    ring
  rw [signedTotal,ContinuousMap.sum_apply]
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.abs_apply,
    ContinuousMap.sub_apply]
  change (∑ a, ∑ b, p a * p b * |r a-r b|) = _
  have inner (a : Label n) : (∑ b, p a * p b * |r a-r b|) =
      ∑ y, ∑ e, p a * p (y,e) * |r a-r (y,e)| := Fintype.sum_prod_type _
  rw [Fintype.sum_prod_type]
  simp only [inner]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  simp only [v,sum_const,card_univ,nsmul_eq_mul]
  change (Fintype.card (Word n):ℝ) * ((Fintype.card (Word n):ℝ) *
    (s^3 * (baseline - slope * G z ^ 2))) = s * (baseline - slope * G z ^ 2)
  calc
    _ = ((Fintype.card (Word n):ℝ) * s)^2 * (s * (baseline - slope * G z ^ 2)) := by ring
    _ = _ := by rw [show (Fintype.card (Word n):ℝ) * s = 1 from count_scale n]; ring

theorem all_seeds (z : Seeds n) :
    signedTotal (signedRow (measure n)) (scores n) z =
      scale n * (baseline * R z - slope * G z ^ 2) := by
  by_cases h : ∀ j, active (z j) ≠ 0
  · rw [live_total z h,(Probe.live z h).1,mul_one]
  · obtain ⟨a,b,_⟩ := Probe.dead z h
    simp only [signedTotal,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
      ContinuousMap.abs_apply,ContinuousMap.sub_apply,no_signal z h,a,b]
    simp

def fullValue (n : ℕ) := (law n).E (signedTotal (signedRow (measure n)) (scores n))

theorem full_formula (n : ℕ) :
    fullValue n = scale n * (160/181:ℝ)^n *
      (baseline - slope * (1623/1600:ℝ)^n) := by
  rw [fullValue,law,Six.discrete_apply]
  have e (z : Seeds n) : mass z * signedTotal (signedRow (measure n)) (scores n) z =
      scale n * (baseline*(mass z * R z) - slope*(mass z * G z ^ 2)) := by
    rw [all_seeds]; ring
  simp only [e,← mul_sum,sum_sub_distrib,Probe.mean_R,Probe.mean_G,mul_pow]
  ring

theorem full_iff (n : ℕ) : fullValue n < 0 ↔ 76 ≤ n := by
  rw [full_formula,← edge]
  have p : 0 < scale n * (160/181:ℝ)^n := by unfold scale; positivity
  constructor
  · intro h; by_contra! e; exact not_lt.mpr (mul_nonneg p.le e) h
  · exact mul_neg_of_pos_of_neg p

end Werner.Merge.Lending.Wheel
