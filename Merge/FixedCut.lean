module

public import Merge.PhaseProbe

@[expose] public section
/-! Conditional responses on a single fixed choice of cut and coordinate
phases. This is only one part of the mixture reproducing W. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Probe
variable {n : ℕ}

def fixed : Scene := .inl (0,fun _ => 0)
abbrev Phases (n : ℕ) := Fin n → Hex
def input (p : Phases n) : Seeds n := fun s => (fixed,p s)
def joint (p : Phases n) := ∏ s, point (p s)
def scale (n : ℕ) := (1/8:ℝ)^n
def amplification (n : ℕ) := (-81/80:ℝ)^n

theorem cut_pos : 0 < sceneWeight fixed := by
  change 0 < (160:ℝ)/(181*7*Fintype.card Six.Noise)
  positivity

theorem q_diag (p : Hex) (i : Letter) : Q (fixed,p) i i = 1/8 :=
  flat_diag _ _ _ (point_unit _) _

theorem k_diag (p : Hex) (i : Letter) : K (fixed,p) i i = 1/8 := by
  rw [fixed,flat_K,multiplier,if_pos rfl,one_mul]
  exact q_diag p i

theorem q_cross (p : Hex) : Q (fixed,p) 1 0 = (1/8)*point p := by
  have t : cut 0 1 = false := by decide
  have u : cut 0 0 = true := by decide
  simp only [Q,bobAt,fixed,w,pr,flat,t,u,Bool.false_eq_true,ite_false,ite_true,mul_one]
  rw [mul_right_comm, map_mul,mul_mul_mul_comm (Six.ph _),Six.ph_unit,one_mul]
  have e : (1+Complex.I)/4 * conj ((1+Complex.I)/4) = 1/8 := by
    rw [map_div₀,map_ofNat,map_add,map_one,Complex.conj_I]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  rw [e]

theorem k_cross (p : Hex) : K (fixed,p) 1 0 = (1/8)*((-81/80)*point p) := by
  rw [fixed,flat_K,multiplier,if_neg (by decide : cut 0 1 ≠ cut 0 0)]
  change (-162/160:ℂ)*Q (fixed,p) 1 0 = _
  rw [q_cross]; ring

theorem block_eval (p : Phases n) (R : Site (Seeds n) n) (a : ℝ)
    (d : ∀ s i, R s i i (input p) = 1/8)
    (x : ∀ s, R s 1 0 (input p) = (1/8)*((a:ℂ)*point (p s)))
    (y : ∀ s, R s 0 1 (input p) = conj (R s 1 0 (input p)))
    (b : ℝ) :
    response R (effect n b) (input p) =
      scale n + b*(scale n * (a^n * (joint p).im)) := by
  have diag (w : Word n) : tensor R w w (input p) = (scale n:ℂ) := by
    simp only [tensor,ContinuousMap.prod_apply,d,prod_const,card_univ,Fintype.card_fin,scale]
    push_cast; rfl
  let c := (scale n:ℂ) * ((a:ℂ)^n * joint p)
  have xx : tensor R (hi n) (lo n) (input p) = c := by
    simp only [tensor,ContinuousMap.prod_apply,hi,lo,x,prod_mul_distrib,prod_const,
      card_univ,Fintype.card_fin,c,scale,joint]
    push_cast; rfl
  have yy : tensor R (lo n) (hi n) (input p) = conj c := by
    rw [← xx]
    simp only [tensor,ContinuousMap.prod_apply,hi,lo,y,map_prod]
  rw [effect_eval R _ _ _ (diag _) (diag _) xx yy,show c =
    (scale n:ℂ)*(((a^n:ℝ):ℂ)*joint p) by simp [c]]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem alice_effect (p : Phases n) (b : ℝ) :
    response (alice n) (effect n b) (input p) =
      scale n + b*(scale n * (amplification n * (joint p).im)) := by
  apply block_eval p (alice n) (-81/80)
  · exact fun s i => k_diag _ _
  · intro s; push_cast; exact k_cross _
  · exact fun s => (K_star _ _ _).symm

theorem bob_effect (p : Phases n) (b : ℝ) :
    response (bob n) (effect n b) (input p) =
      scale n + b*(scale n * (joint p).im) := by
  have e := block_eval p (bob n) 1 (fun s i => q_diag _ _)
    (fun s => by rw [Complex.ofReal_one,one_mul]; exact q_cross _)
    (fun s => (project_herm (raysB n) _ _ _ _).symm) b
  simpa only [one_pow,one_mul] using e

def score (p : Phases n) : ℝ :=
    response (alice n) (effect n 1) (input p) * response (alice n) (effect n (-1)) (input p) *
    |response (bob n) (effect n 1) (input p) - response (bob n) (effect n (-1)) (input p)|

theorem formula (p : Phases n) :
    score p = (scale n)^2 * (1 - (amplification n)^2 * (joint p).im^2) *
      |2 * scale n * (joint p).im| := by
  simp only [score,alice_effect,bob_effect]
  congr 1
  · ring
  · congr 1; ring
end Werner.Merge.Lending.Probe
