module

public import Solution.Matching.Vector
public import Solution.Matching.Rotate
public import Solution.Matching.Obstruction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A one-port sufficient condition for spin nonlocality

The polynomial loss of the sign construction is absorbed at the choice
of the group length. The remaining comparison is strictly one-port.
-/
@[expose] public noncomputable section
open Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder

namespace Werner.Spin.Detector
open Limit
open Werner.Matching (Prob avg_pair)
open Werner.Matching.Game (Decodes ProductBound Score Menu decode Change LengthBound port)

abbrev Setting (k : ℕ) := Seed (Fin k) × Seed (Fin k)
abbrev Reply (k : ℕ) := Answer (Fin k)

def menu (k : ℕ) : Matching.Game.Menu k (Setting k) (Reply k) Lab :=
  fun p => effect (fun _ => 0) p.1 p.2

def scores (k : ℕ) : Score k (Setting k) (Reply k) Limit.Letter :=
  fun p o c => 2 * Limit.test (fun _ => 0) p.1 p.2 o c

theorem decodes (k : ℕ) : Decodes (scores k) (menu k) (letter 0) := by
  refine ⟨fun _ _ => effect_pos _ _ _ _, fun _ => effect_total _ _ _,fun c i j => ?_⟩
  rw [avg_pair]
  simpa only [scores,menu,Limit.word,Function.comp_def,mean_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul] using
    congrArg (fun M : Mat (Reg (Fin k)) => M i j) (signal (fun _ => 0) c)

theorem scores_bound {b : ℝ} (hb : 0 ≤ b) {r k : ℕ} (hr : r ≠ 0)
    (hc : Limit.overhead k r ≤ (b^r)^k)
    (p : Setting k → Reply k → ℝ) (hp : ∀ x, Prob (p x)) :
    (∑ c, decode (scores k) p c ^ 2) ≤ 4*(2*b)^k := by
  have h := doubled_size (I:=Fin k) (fun _ => 0) (p:=fun g h => p (g,h))
    (fun g h => hp (g,h)) hb hr (by simpa only [Fintype.card_fin] using hc)
  simpa only [decode,Setting,avg_pair,scores,Fintype.card_fin] using h

private theorem choose {B v : ℝ} (hb : 0 < B) (h : 2*B^2 < v) :
    ∃ (k r : ℕ) (b : ℝ), 0 < b ∧ r ≠ 0 ∧ Limit.overhead k r ≤ (b^r)^k ∧
      (4*(2*b)^k) * (B^2)^k < v^k := by
  obtain ⟨b,hb1,hb2⟩ := exists_between ((one_lt_div (by positivity : 0 < 2*B^2)).mpr h)
  have hbp : 0 < b := zero_lt_one.trans hb1
  have hmul := (lt_div_iff₀ (by positivity : 0 < 2*B^2)).mp hb2
  have h' : 1 < v / (2*b*B^2) := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨r,hr,he⟩ := Limit.absorb hb1
  obtain ⟨k,hk,hg⟩ := (he.and ((tendsto_pow_atTop_atTop_of_one_lt h').eventually
    (eventually_gt_atTop 4))).exists
  change 4 < (v/(2*b*B^2))^k at hg
  rw [div_pow,lt_div_iff₀ (by positivity),mul_pow (2*b),← mul_assoc] at hg
  exact ⟨k,r,b,hbp,hr,hk,hg⟩

theorem witness_nonlocal {Z C : Type} [Fintype Z] [Nonempty Z] [Fintype C]
    {D : Change Z C Limit.Letter} {U : Z → Mat Lab} {A : C → Mat Lab}
    {ρ : MState Joint} {B v : ℝ} (hb : 0 < B)
    (hU : ∀ z, U z * (U z)ᴴ = 1)
    (hport : ∀ c, (𝔼 z, port U (letter 0) D z c) = A c)
    (hD : LengthBound D B)
    (hv : ∑ c, Exclusion.value ρ.m (A c) (A c) = (v:ℂ))
    (gap : 2*B^2 < v) : ¬ Merge.localPowersOn ρ := by
  obtain ⟨k,r,b,hb',hr,hc,hg⟩ := choose hb gap
  exact ((decodes k).rotate hU hport).nonlocal hv (by positivity)
    (hD.expand (by positivity) (scores_bound hb'.le hr hc)) hg

end Werner.Spin.Detector
