module

public import Werner.Quantum
public import Werner.GameCost
public import Werner.ConstantCap

@[expose] public section
/-!
Interfaces for further research. These are propositions to inhabit, not
assertions that the remaining analysis has been mechanized.
-/
noncomputable section
open scoped ComplexOrder
namespace Werner

def AllPowers : Prop := ∀ n, 0 < n → AllMeasurementsLocal n

/-- Frame construction + analytical certificate for every ordered pair. -/
def AnalyticGoal (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : TopologicalSpace Ω) (F : Frame Ω n), WeightedPairs F

theorem exact_through_231 (h : ∀ n, n ≤ 231 → AnalyticGoal n) :
    ∀ n, n ≤ 231 → AllMeasurementsLocal n := by
  intro n hn
  obtain ⟨Ω,inst,F,hF⟩ := h n hn
  exact local_W_of_weighted_pairs F hn hF

def AmplificationBridge (games : Games) : Prop :=
  ∀ b, 0 < b → ¬ AllMeasurementsLocal b → Amplifies games b

theorem all_powers_from_fixed_caps (games : Games) (amp : AmplificationBridge games)
    (cost : ∀ b, 0 < b → AtFixedCap games b) : AllPowers := by
  intro n hn
  obtain ⟨F,sub,up⟩ := cost n hn
  by_contra bad
  exact no_amplification hn (cap:=fun _ => n) (fun N => ⟨N,le_rfl,le_rfl⟩)
    sub up (amp n hn bad)

theorem all_powers_from_growing_cap (games : Games) (amp : AmplificationBridge games)
    {cap : ℕ → ℕ} {F : ℕ → ℝ} (reach : Reaches cap)
    (sub : Sublinear F) (up : Upper games cap F) : AllPowers := by
  intro n hn
  by_contra bad
  exact no_amplification hn (reach n) sub up (amp n hn bad)

/-- A fixed-cap positive exponent, however small, is insufficient evidence
for this asymptotic route. -/
theorem fee_is_positive : ¬ Sublinear (fun n => Real.log C*n) :=
  linear_not_sublinear (Real.log_pos (by norm_num [C]))

/-- The quantum-to-game calculation for arbitrary collective effects.
The physical second moment estimate is an explicit hypothesis. -/
theorem werner_game_cost {Ω X Y A B : Type} [TopologicalSpace Ω] [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {n : ℕ} (F : Frame Ω n)
    (M : X → WordPOVM n A) (D : Y → WordPOVM n B)
    (g : Behavior X Y A B) (pay : Payoff g)
    {c : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ score (experiment M D) g)
    (moment : ∀ x, F.μ.E ((positiveMass (fun a =>
      response (kernel F.v) ((M x).effects a)))^2) ≤ C^n)
    (bound : ClassicalBound g c) :
    score (experiment M D) g ^ 2 ≤ c*C^n := by
  have hp : 0 < C := by norm_num [C]
  exact game_cost _ _ pay F.μ (bobResponse F D)
    (fun x a => response (kernel F.v) ((M x).effects a))
    (fun x a _ _ => signed_identity F _ _ ((M x).pos a).isHermitian)
    (pow_pos hp _) hc hq moment bound

end Werner

namespace Werner

/-- For each desired exponent one needs arbitrarily large good sizes.
Only games with success at least one half need to be controlled. -/
def SparseBound (games : Games) (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∀ q c, games n b q c →
    1/2 ≤ q → Real.exp (-ε*n) ≤ c

/-- Padding in Amplifies lets the upper bound pick the total size. -/
theorem sparse_excludes_amplification {games : Games} {b : ℕ}
    (hb : 0 < b) (bound : SparseBound games b) : ¬ Amplifies games b := by
  rintro ⟨d,hd,T,hT⟩
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨n,hn,hg⟩ := bound (d/(2*b)) (by positivity) ((T+1)*b)
  let t := n/b
  have ht : T+1 ≤ t := (Nat.le_div_iff_mul_le hb).mpr hn
  obtain ⟨q,c,game,hq,hc⟩ := hT t (by omega) n (Nat.div_mul_le_self n b)
  have h := Real.exp_le_exp.mp ((hg q c game hq).trans hc)
  have hn' : n < b*(t+1) := Nat.lt_mul_div_succ n hb
  have hsize : (n:ℝ) < b*(2*(t:ℝ)) := by
    exact_mod_cast hn'.trans_le (Nat.mul_le_mul_left b (show t+1 ≤ 2*t by omega))
  have contra : d/(2*b)*n < d*t := by
    calc
      _ < d/(2*b)*(b*(2*(t:ℝ))) := mul_lt_mul_of_pos_left hsize (by positivity)
      _ = d*t := by field_simp
  linarith

theorem all_powers_from_sparse (games : Games) (amp : AmplificationBridge games)
    (bound : ∀ b, 0 < b → SparseBound games b) : AllPowers := by
  intro b hb
  by_contra bad
  exact sparse_excludes_amplification hb (bound b hb) (amp b hb bad)

end Werner
