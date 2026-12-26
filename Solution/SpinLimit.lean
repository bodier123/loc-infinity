module

public import Solution.SpinExperiment
public import Solution.SpinBound

/-!
# An asymptotic obstruction for honest product states

For every sufficiently large number of registers there is a finite
measurement menu separating the spin experiment from the closed convex
hull of the honest product responses. The menu, prior and stochastic
responses can all change with the length. This is a steering obstruction.
Bell locality allows the second party to give more general answers.
-/
@[expose] public noncomputable section
open Finset Matrix Filter
open scoped ComplexOrder BigOperators Matrix Kronecker
namespace Werner.Spin.Limit
open Exclusion (box copies)

abbrev Profile (I : Type) :=
  Directions I → Seed I → Seed I → Answer I → Word I → ℝ

variable {I : Type} [Fintype I] [DecidableEq I]

def experiment (t : ℝ) : Profile I := fun d g h o x =>
  ((effect d g h o ⊗ₖ word d x) * copies I (state t)).trace.re

def atom (p : Rule I) (z : Points I) : Profile I :=
  fun d g h o x => p d g h o * monomial z d x

def generators (I : Type) [Fintype I] [DecidableEq I] : Set (Profile I) :=
  {A | ∃ p : Rule I, Stochastic p ∧ ∃ z : Points I, (∀ i, ∑ j, z i j ^ 2 ≤ 1) ∧ A = atom p z}

def honest (I : Type) [Fintype I] [DecidableEq I] :=
  closure (convexHull ℝ (generators I))

/-- Every stochastic strategy paired with any tuple of quantum states
is a generator. Mixtures allow arbitrary correlations across sites. -/
theorem product_generator {p : Rule I} (hp : Stochastic p)
    {Q : I → Mat Lab} (hq : ∀ i, (Q i).PosSemidef) (ht : ∀ i, (Q i).trace = 1) :
    (fun d g h o x => p d g h o * (box Q * word d x).trace.re) ∈ generators I := by
  refine ⟨p,hp,fun i => vec (Q i),fun i => vec_bound (hq i) (ht i),?_⟩
  funext d g h o x
  rw [hidden_trace hq ht]
  rfl

def evaluate (s : ℝ) : Profile I →ₗ[ℝ] ℝ where
  toFun A := 𝔼 d, 𝔼 g, 𝔼 h, ∑ o, ∑ x, level s x * test d g h o x * A d g h o x
  map_add' A B := by
    simp only [Pi.add_apply,mul_add,sum_add_distrib,expect_add_distrib]
  map_smul' a A := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ a,
      ← Finset.mul_sum,← mul_expect]

theorem experiment_value (s t : ℝ) :
    evaluate s (experiment (I := I) t) = (1+3*s*t)^Fintype.card I / 2 := by
  have e : evaluate s (experiment (I := I) t) = 𝔼 d : Directions I, 𝔼 g, 𝔼 h, quantum s t d g h := by
    simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,experiment,spin_trace,quantum]
  rw [e]
  simp only [quantum_avg,Fintype.expect_const]

theorem atom_value (s : ℝ) (p : Rule I) (z : Points I) :
    evaluate s (atom p z) = 𝔼 d, 𝔼 g, 𝔼 h, gain s p z d g h := by
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,atom,gain,payoff,Finset.mul_sum]
  refine expect_congr rfl fun d _ => expect_congr rfl fun g _ => expect_congr rfl fun h _ =>
    sum_congr rfl fun o _ => sum_congr rfl fun x _ => ?_
  ring

theorem honest_bound (s : ℝ) {b : ℝ} (hb : 0 ≤ b) {r : ℕ} (hr : r ≠ 0)
    (hc : overhead (Fintype.card I) r ≤ (b^r)^Fintype.card I)
    {A : Profile I} (hA : A ∈ honest I) :
    (evaluate s A)^2 ≤ (b * (2 * (1+3*s^2/5)))^Fintype.card I := by
  let B := (b * (2 * (1+3*s^2/5)))^Fintype.card I
  let T := {R : Profile I | (evaluate s R)^2 ≤ B}
  have hsub : generators I ⊆ T := by
    rintro _ ⟨p,hp,z,hz,rfl⟩
    change (evaluate s (atom p z))^2 ≤ B
    rw [atom_value]
    exact gain_square s hp hz hb hr hc
  have hconv : Convex ℝ T := by
    have hc' : Convex ℝ {x : ℝ | x^2 ≤ B} := by
      simpa only [Set.mem_univ,true_and] using (even_two.convexOn_pow (𝕜 := ℝ)).convex_le B
    exact hc'.linear_preimage (evaluate s)
  have hcl : IsClosed T := isClosed_le
    ((evaluate (I := I) s).continuous_of_finiteDimensional.pow 2) continuous_const
  exact closure_minimal (convexHull_min hsub hconv) hcl hA

/-- The exclusion holds for **every** sufficiently large number of sites. -/
theorem obstruction {t : ℝ} (ht : 1 < 15*t^2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] [DecidableEq J], N ≤ Fintype.card J →
      experiment t ∉ honest J := by
  obtain ⟨b,hb,hbt⟩ := exists_between (show (1:ℝ) < (1+15*t^2)/2 by linarith)
  have pos : 0 < b := by linarith
  obtain ⟨r,hr,hc⟩ := absorb hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and (beat (t := t) pos (by linarith)))
  refine ⟨N,?_⟩
  intro J _ _ n he
  obtain ⟨h1,h2⟩ := hN (Fintype.card J) n
  have hh := honest_bound (5*t) pos.le hr h1 he
  rw [experiment_value] at hh
  exact h2.not_ge hh

theorem eventually_excluded {t : ℝ} (ht : 1 < 15*t^2) :
    ∀ᶠ n : ℕ in atTop, experiment t ∉ honest (Fin n) := by
  obtain ⟨N,hN⟩ := obstruction ht
  exact eventually_atTop.mpr ⟨N,fun n hn => hN (Fin n) (by simpa using hn)⟩

theorem all_lengths {t : ℝ} (h : ∀ n : ℕ, experiment t ∈ honest (Fin n)) :
    15*t^2 ≤ 1 := by
  by_contra! ht
  obtain ⟨n,hn⟩ := (eventually_excluded ht).exists
  exact hn (h n)

end Werner.Spin.Limit
