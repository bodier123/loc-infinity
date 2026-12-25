module

public import Werner.Transfer

@[expose] public section
/-! At the scheduled lengths, the abstract comparison chain on
nonnegative masses has exactly the strength of its final scalar bound.
The converse below uses freely chosen intermediate masses. It gives
no estimate on the final integrals in WeightedPairs. -/

noncomputable section
namespace Werner

private theorem invert_move {a b Kp Kn : ℝ} {l : ℕ} (m : Move a b l)
    (p : 0 ≤ Kp) (e : Kn ≤ b*Kp) :
    ∃ P, 0 ≤ P ∧ Nonempty (Comparison l P (a*P) Kp Kn) := by
  have bpos := m.nonneg.trans_lt m.inc
  have rpos : 0 < reserve l := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr m.inc.le)
    rw [m.balance]
    exact add_pos (mul_pos bpos delta_pos)
      (mul_pos (by linarith only [m.safe]) fee_pos)
  have eq : b*(reserve l+fee-delta) = a*reserve l+fee := by linarith only [m.balance]
  have d : 0 < reserve l+fee-delta := pos_of_mul_pos_right
    (eq.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg m.nonneg rpos.le) fee_pos) bpos.le
  let u := Kp/factor/(reserve l+fee-delta)
  have nn : 0 ≤ u := div_nonneg (div_nonneg p factor_pos.le) d.le
  have k : (reserve l+fee-delta)*u = Kp/factor := mul_div_cancel₀ _ d.ne'
  have cap : Kn/factor ≤ a*(reserve l*u)+fee*u := by
    have h := div_le_div_of_nonneg_right e factor_pos.le
    rw [mul_div_assoc,← k,← mul_assoc,eq] at h
    linarith only [h]
  let t := (reserve l*u - a*(reserve l*u) - (Kp-Kn)/factor) / delta
  have id : (Kp-Kn)/factor = reserve l*u - a*(reserve l*u) - delta*t := by
    rw [show delta*t = _ from mul_div_cancel₀ _ delta_pos.ne']
    ring
  refine ⟨reserve l*u, mul_nonneg rpos.le nn, ⟨⟨t,u,0,?_,nn,le_rfl,id,?_,?_⟩⟩⟩
  · unfold t
    rw [div_le_iff₀ delta_pos,sub_div]
    linarith only [k,cap]
  · linarith only [cap]
  · simp

theorem Chain.of_bound {n : ℕ} {P N : ℝ} (hn : n ≤ 231)
    (hp : 0 ≤ P) (he : N ≤ rate n*P) (zero : n = 0 → 0 ≤ N) : Chain n P N := by
  induction n generalizing P N with
  | zero =>
    rw [rate_zero,zero_mul] at he
    rw [le_antisymm he (zero rfl)]
    exact .base P hp
  | succ i ih =>
    obtain ⟨Q,hQ,⟨c⟩⟩ := invert_move (transfer_at (i:=i) hn).1 hp he
    exact .next (ih (by omega) hQ le_rfl (fun _ => mul_nonneg (rate_nonneg _) hQ)) c

theorem chain_iff {n : ℕ} (hn : n ≤ 231) {P N : ℝ} (hp : 0 ≤ P) (hnn : 0 ≤ N) :
    Chain n P N ↔ N ≤ rate n*P :=
  ⟨fun h => h.bound hn, fun h => .of_bound hn hp h (fun _ => hnn)⟩

theorem certified_iff {Ω : Type} [TopologicalSpace Ω] (μ : Mean Ω)
    {n : ℕ} (hn : n ≤ 231) (p w : C(Ω,ℝ)) (hw : ∀ z, 0 ≤ w z) :
    Certified μ n p w ↔ SignBound μ (rate n) p w := by
  apply chain_iff hn
  · exact μ.nonneg _ fun z => mul_nonneg (le_max_right _ _) (hw z)
  · exact μ.nonneg _ fun z => mul_nonneg (le_max_right _ _) (hw z)

end Werner
