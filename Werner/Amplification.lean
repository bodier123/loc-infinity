module

public import Werner.Bell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-!
Asymptotic bookkeeping, with every physical and repetition hypothesis visible.
The unbounded-cap theorem needs only arbitrarily late large caps if a block
experiment can be repeated and the unused systems can be ignored.
-/
noncomputable section
namespace Werner

/-- One-sided little-o bound for a log cost in natural units. -/
def Sublinear (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, F n ≤ ε*n

/-- At size n the requested cap is large infinitely often, not necessarily
monotone. This quantifies over arbitrarily large n for every fixed block. -/
def Reaches (cap : ℕ → ℕ) : Prop :=
  ∀ b N : ℕ, ∃ n ≥ N, b ≤ cap n

/-- n, block size needed, quantum win probability, optimal classical value. -/
abbrev Games := ℕ → ℕ → ℝ → ℝ → Prop

def Upper (games : Games) (cap : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ n b q c, b ≤ cap n → games n b q c → q^2 ≤ c*Real.exp (F n)

/-- Threshold games on t repetitions, at every sufficiently large t.
Padding by unused sites must preserve admissibility. -/
def Amplifies (games : Games) (b : ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ T : ℕ, ∀ t ≥ T, ∀ n ≥ t*b,
    ∃ q c, games n b q c ∧ 1/2 ≤ q ∧ c ≤ Real.exp (-d*t)

/-- A subexponential loss along a cap schedule excludes exponential threshold
amplification for every fixed block reached arbitrarily late. -/
theorem no_amplification {games : Games} {cap : ℕ → ℕ} {F : ℕ → ℝ} {b : ℕ}
    (hb : 0 < b) (access : ∀ N : ℕ, ∃ n ≥ N, b ≤ cap n)
    (sub : Sublinear F) (up : Upper games cap F) : ¬ Amplifies games b := by
  rintro ⟨d,hd,T,hT⟩
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨N,hN⟩ := sub (d/(4*b)) (by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (8/d)
  obtain ⟨n,hn,hncap⟩ := access (max N ((T+J+1)*b))
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
  let t := n/b
  have ht : T+J+1 ≤ t := (Nat.le_div_iff_mul_le hb).mpr hn2
  obtain ⟨q,c,game,hq,hc⟩ := hT t (by omega) n (Nat.div_mul_le_self n b)
  have htR : (J:ℝ) ≤ t := by exact_mod_cast (show J ≤ t by omega)
  have hdT : 8 < d*t := by
    have hlt := (div_lt_iff₀ hd).mp (hJ.trans_le htR)
    linarith
  have hsize : (n:ℝ) ≤ 2*b*t := by
    have hn' : n < b*(t+1) := Nat.lt_mul_div_succ n hb
    have htn : t+1 ≤ 2*t := by omega
    have hle : n ≤ 2*b*t := hn'.le.trans ((Nat.mul_le_mul_left b htn).trans_eq (by ring))
    exact_mod_cast hle
  have hF : F n ≤ d*t/2 := by
    apply (hN n hn1).trans
    calc
      _ ≤ d/(4*b)*(2*b*t) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = d*t/2 := by field_simp; ring
  have hupper : 1/4 ≤ Real.exp (-d*t+F n) := by
    rw [Real.exp_add]
    apply le_trans _ ((up n b q c hncap game).trans
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hupper (Real.exp_pos (d*t-F n)).le
  rw [← Real.exp_add, show -d*t+F n+(d*t-F n) = 0 by ring, Real.exp_zero] at hfinal
  linarith [Real.add_one_le_exp (d*t-F n)]

/-- Conditional locality corollary. The input 'amp' is the physical
amplification implication, not a theorem supplied by the arithmetic module. -/
theorem growing_cap {games : Games} {cap : ℕ → ℕ} {F : ℕ → ℝ}
    {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {P : Behavior X Y A B} {b : ℕ}
    (hb : 0 < b) (reach : Reaches cap) (sub : Sublinear F)
    (up : Upper games cap F) (amp : ¬ InLocalHull P → Amplifies games b) : InLocalHull P := by
  by_contra h
  exact no_amplification hb (reach b) sub up (amp h)

/-- Use the larger cost C^k in place of ((1+C^(k/2))/2)^2.
Quantum memory m counts all qubits sent between steps, not peak space. -/
def C : ℝ := 1+249/10^14
def logCost (m k : ℕ) : ℝ := m*Real.log 4+k*Real.log C

theorem penalty_identity (m k : ℕ) :
    Real.exp (logCost m k) = (4:ℝ)^m*C^k := by
  have hp : 0 < C := by norm_num [C]
  rw [logCost,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 4),Real.exp_log hp]

theorem small_cost (m k : ℕ → ℕ)
    (h : Sublinear (fun n => (m n:ℝ)+k n)) :
    Sublinear (fun n => logCost (m n) (k n)) := by
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/4) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hm : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hk : Real.log C ≤ 4 := by
    have hc := Real.log_le_sub_one_of_pos (by norm_num [C] : 0 < C)
    norm_num [C] at hc ⊢
    linarith
  dsimp only [logCost] at hN ⊢
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (m n)),
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) (k n)),hN n hn]

theorem one_extra : Sublinear (fun _ => 1) := by
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,fun n hn => ?_⟩
  have h' := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  change (1:ℝ) ≤ ε * n
  linarith

/-- Any positive linear charge fails the asymptotic test, however small. -/
theorem linear_not_sublinear {d : ℝ} (hd : 0 < d) :
    ¬ Sublinear (fun n => d*n) := by
  intro h
  obtain ⟨N,hN⟩ := h (d/2) (by positivity)
  have h1 := hN (N+1) (by omega)
  have h2 : (0:ℝ) < ↑(N+1 : ℕ) := by positivity
  linarith [mul_pos hd h2]

/-- Even a single exceptional site per repeated b-site block has constant
positive density. Thus one cannot automatically amplify under o(n) extras. -/
theorem repeated_exception (b : ℕ) (hb : 0 < b) :
    ¬ Sublinear (fun n => (n:ℝ)/b) := by
  have h := linear_not_sublinear (d:=(b:ℝ)⁻¹) (by positivity)
  simpa only [div_eq_inv_mul] using h

end Werner
