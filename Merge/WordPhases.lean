module

public import Merge.WordMeasure

@[expose] public section
/-! On every flat draw, the signed amplitude is the unsigned amplitude
multiplied by the same real number for every word. A single coordinate
atom makes every score zero. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Wheel
open Probe (active gain G scale)
variable {n : ℕ}

def localPhase (s : SiteSeed) (i : Letter) : ℂ := 8 * Q s (step i) i
def angleWord (x : Word n) (z : Seeds n) : ℂ := ∏ j, localPhase (z j) (x j)

theorem phase_live (s : SiteSeed) (i : Letter) (h : active s ≠ 0) :
    Stable (localPhase s i) := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · let t (j : Letter) := if cut a j then (1:ℂ) else point p
    have b (j : Letter) : Stable (t j) := by
      unfold t; split
      · exact stable_one
      · exact stable_point p
    have u (j : Letter) : t j * conj (t j) = 1 := by
      unfold t; split
      · simp
      · exact Six.angle_unit _ _
    have e : (1+Complex.I)/4 * conj ((1+Complex.I)/4) = 1/8 := by
      rw [map_div₀,map_ofNat,map_add,map_one,Complex.conj_I]
      apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
    have eq : localPhase (.inl (a,r),p) i =
        (Six.ph (r (step i)) * conj (Six.ph (r i))) * (t (step i) * conj (t i)) := by
      change 8 * ((Six.ph (r (step i)) * ((1+Complex.I)/4) * t (step i)) *
        conj (Six.ph (r i) * ((1+Complex.I)/4) * t i)) = _
      rw [map_mul,map_mul]
      linear_combination (8 * Six.ph (r (step i)) * conj (Six.ph (r i)) *
        t (step i) * conj (t i)) * e
    rw [eq]
    exact ((stable_ph _).mul ((stable_ph _).star (Six.ph_unit _))).mul
      ((b _).mul ((b _).star (u _)))
  · exact False.elim (h rfl)

theorem local_bob (s : SiteSeed) (i : Letter) :
    Q s (step i) i = 1/8 * localPhase s i := by unfold localPhase; ring

theorem local_alice (s : SiteSeed) (i : Letter) :
    K s (step i) i = 1/8 * ((gain s:ℂ)*localPhase s i) := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [flat_K,multiplier,if_congr (same_split a i) rfl rfl]
    simp only [localPhase,Q,bobAt,w,gain]
    split <;> push_cast <;> ring
  · rw [diag_K]
    simp [unitEntry,step_ne,gain]

theorem bob_entry (x : Word n) (z : Seeds n) :
    tensor (bob n) (other x) x z = (scale n:ℂ) * angleWord x z := by
  rw [tensor,ContinuousMap.prod_apply]
  change (∏ j, Q (z j) (step (x j)) (x j)) = _
  simp only [local_bob,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,angleWord,scale]
  push_cast; rfl

theorem alice_entry (x : Word n) (z : Seeds n) :
    tensor (alice n) (other x) x z = (scale n:ℂ) * ((G z:ℂ) * angleWord x z) := by
  rw [tensor,ContinuousMap.prod_apply]
  change (∏ j, K (z j) (step (x j)) (x j)) = _
  simp only [local_alice,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,angleWord,scale,
    G,Complex.ofReal_prod]
  push_cast; rfl

theorem no_signal (z : Seeds n) (h : ¬∀ j, active (z j) ≠ 0) (a : Label n) :
    scores n a z = 0 := by
  push Not at h
  obtain ⟨j,hj⟩ := h
  have e (s : SiteSeed) (hs : active s = 0) (i : Letter) : localPhase s i = 0 := by
    rcases s with ⟨⟨c,r⟩|⟨x,y⟩,p⟩
    · simp [active] at hs
    · simp [localPhase,diag_Q,unitEntry,step_ne]
  obtain ⟨x,d⟩ := a
  have v : angleWord x z = 0 := prod_eq_zero (mem_univ j) (e (z j) hj (x j))
  simp [score_eval,bob_entry,v]

def coordinate (x : Word n) (d : Dial) (z : Seeds n) :=
  (tick d * angleWord x z).re

theorem score_eq (x : Word n) (d : Dial) (z : Seeds n) :
    scores n (x,d) z = scale n * coordinate x d z := by
  rw [score_eval,bob_entry,mul_left_comm]
  simp [coordinate,Complex.mul_re]

theorem row_eq (x : Word n) (d : Dial) (z : Seeds n) (h : ∀ j, active (z j) ≠ 0) :
    signedRow (measure n) (x,d) z = scale n / 12 * (1 + G z * coordinate x d z) := by
  have a (v : Word n) : tensor (alice n) v v z = (scale n:ℂ) := by
    rw [tensor,ContinuousMap.prod_apply]
    change (∏ i, K (z i) (v i) (v i)) = _
    simp only [Probe.diag_A _ (h _),prod_const,card_univ,Fintype.card_fin,scale]
    push_cast; rfl
  have b : tensor (alice n) x (other x) z =
      conj ((scale n:ℂ) * ((G z:ℂ) * angleWord x z)) := by
    rw [← alice_entry,tensor,tensor,ContinuousMap.prod_apply,ContinuousMap.prod_apply,map_prod]
    exact prod_congr rfl fun i _ => (K_star _ _ _).symm
  change response (alice n) (piece x (other x) (tick d)) z = _
  rw [piece_eval _ _ _ _ _ _ _ _ (a x) (a _) (alice_entry x z) b,
    mul_left_comm (tick d),mul_left_comm (tick d)]
  simp only [coordinate,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Werner.Merge.Lending.Wheel
