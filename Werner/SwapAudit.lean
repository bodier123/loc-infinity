module

public import Werner.SwapLimit

@[expose] public section
/-!
What do the abstract stopping and approximation hypotheses require?
Constant data on a singleton attain the scalar bounds. In particular
`ApproxGame` quantifies over real arrays `P`, with no physicality condition.
These converses audit the scope of the interfaces. They do not supply a
bound for a sequence coming from the physical swap game.
-/
noncomputable section
open Finset MeasureTheory
namespace Werner.Swap

variable {n : ℕ} {w : ℕ → ℝ} {Q L u v α b ξ : ℝ}

private theorem total_const (n : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    total n w (fun _ => t) = (∑ i ∈ range n, w i) * t := by
  rw [total,sum_mul]

/-- A constant test which never exits. No centering condition is imposed
on the field `d` in `Record`. -/
theorem trials_of_scalar (t : ℝ)
    (low : Q ≤ (∑ i ∈ range n, w i) * t)
    (high : (∑ i ∈ range n, w i) * t ≤ L + (u+v)*(∑ i ∈ range n, w i)) :
    Trials w n Q L u v α b := by
  let r : Record Unit Unit := ⟨fun _ _ _ => t-u, fun _ _ => v, fun _ _ => 1⟩
  let q : ℕ → ℝ := fun _ => t
  have live (k : ℕ) (a z : Unit) : safe r q u v k a z := by
    intro j _
    simp [acc,q,r,show t-(t-u)-u = 0 by ring]
  have on (k : ℕ) (z : Unit) : active r q u v k z = 1 := by
    simp only [active,if_pos (live _ _ _)]
    simp [r]
  have off (k : ℕ) (a z : Unit) : exitAt r q u v k a z = 0 := by
    simp [exitAt,live]
  let μ := Measure.dirac ()
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  intro δ hδ threshold
  refine ⟨Unit,Unit,inferInstance,inferInstance,μ,inferInstance,r,q,threshold+1,
    by linarith,?_,⟨?_⟩⟩
  · rw [show q = fun _ => t from rfl,total_const]
    exact (sub_le_self _ hδ.le).trans low
  refine { initial := ?_, finite := ?_, stages := ?_, final_score := ?_ }
  · simp only [on,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    norm_num
  · intro k _
    simp_rw [show active r q u v k = fun _ => 1 from funext (on k)]
    exact integrable_const _
  · intro k _
    refine {
      coeff := fun _ _ => 0, gate := fun _ _ => 0, S := fun _ => 0, bad := fun _ => 0
      tower := by simp [off]
      int_drop := by simp
      int_moment := by simp
      int_bad := integrable_const _
      weight := by simp
      sq := by simp [Real.exp_pos, Real.exp_nonneg]
      gate_prob := by simp
      gate_tail := fun _ _ _ => (Real.exp_pos _).le
      flag := fun _ => le_rfl
      mark := by simp [acc,r]
      tail := by simp [Real.exp_pos, Real.exp_nonneg] }
  · intro a z _
    dsimp only [r]
    rw [total_const,total_const]
    linarith only [high]

/-- The price is exact whenever the weights have positive total mass.
At zero mass, the target and the bound also have to straddle zero. -/
theorem trials_iff (rates : Rates α b u v ξ) (hw : ∀ i, 0 ≤ w i)
    (desc : ∀ i, w (i+1) ≤ w i) :
    Trials w n Q L u v α b ↔
      Q - L ≤ (u+v)*(∑ i ∈ range n, w i) ∧
      ((∑ i ∈ range n, w i) = 0 → Q ≤ 0 ∧ 0 ≤ L) := by
  constructor
  · intro h
    refine ⟨price h rates hw desc, fun h0 => ?_⟩
    have tz (q : ℕ → ℝ) : total n w q = 0 := by
      have z := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ range n) => hw i)).mp h0
      exact sum_eq_zero (fun i hi => by rw [z i hi,zero_mul])
    constructor
    · by_contra! hp
      obtain ⟨_,_,_,_,_,_,_,q,_,_,hQ,_⟩ := h (Q/2) (by linarith) 0
      rw [tz] at hQ
      linarith only [hQ,hp]
    · have h' : Trials w n 0 L u v α b := by
        intro δ hδ t
        obtain ⟨A,Ω,fa,mo,μ,pr,r,q,R,hR,_,run⟩ := h δ hδ t
        exact ⟨A,Ω,fa,mo,μ,pr,r,q,R,hR,by rw [tz]; linarith,run⟩
      have p := price h' rates hw desc
      rw [h0,mul_zero] at p
      linarith only [p]
  rintro ⟨h,hz⟩
  by_cases z : (∑ i ∈ range n, w i) = 0
  · obtain ⟨q,l⟩ := hz z
    exact trials_of_scalar 0 (by simpa using q) (by simpa [z] using l)
  exact trials_of_scalar (Q / (∑ i ∈ range n, w i))
    (by rw [mul_div_cancel₀ _ z]) (by rw [mul_div_cancel₀ _ z]; linarith only [h])

private def unitBob : Bob Unit Unit Unit where
  p := fun _ _ => 1
  nonneg := by simp
  norm := by simp

/-- In the current definition even the cost of a game is unconstrained
apart from the scalar floor and nonnegativity of the weight budget. -/
theorem approxGame_iff {d budget fee z : ℝ} (hd : 0 < d) :
    ApproxGame d budget fee z ↔
      0 ≤ budget ∧ (8+1/d)/9 - 2470*(1/d)^4*budget - fee ≤ z := by
  constructor
  · intro h
    refine ⟨?_,h.lower hd⟩
    obtain ⟨Ω,X,Y,A,B,topo,fx,fy,fa,fb,na,nb,P,g,μ,R,ε,c,Q,L,E,n,w,
      hw,_,osc,_⟩ := h
    exact le_trans (sum_nonneg fun x _ => sum_nonneg fun i _ => hw x i) osc
  rintro ⟨hb,hs⟩
  let a := 2470*(1/d)^4*budget
  let P : Behavior Unit Unit Unit Unit := fun _ => 1+a+fee
  let g : Behavior Unit Unit Unit Unit := fun _ => 1
  let ε := (8+1/d)/9 - (1+a+fee)
  refine ⟨Unit,Unit,Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,P,g,Mean.point (),unitBob,ε,1,fun _ => a,
    fun _ => 0,fun _ => fee,fun _ => 1,fun _ _ => budget,
    fun _ _ => hb,fun _ _ => le_rfl,by simp,?_,?_,by simp,?_,?_,?_⟩
  · intro _
    apply trials_of_scalar (2470*(1/d)^4) <;> simp [a] <;> linarith
  · intro x
    have h : 1 ≤ (Mean.point ()).E (best unitBob g x) := by
      have b' := answer_le_best unitBob g x () ()
      change 1 ≤ best unitBob g x ()
      simpa [answerScore,g,unitBob] using b'
    simp only [rowScore,P,g,mul_one,Fintype.sum_unique]
    linarith only [h]
  · simp [score,rowScore,P,g,ε]
  · intro f
    simp [score_det,g]
  · unfold ε a
    linarith only [hs]

theorem approxSequence_iff {w : ℕ → ℝ} {d budget fee : ℝ} (hd : 0 < d) :
    ApproxSequence w d budget fee ↔ 0 ≤ budget ∧
      ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n ≥ N,
        (8+1/d)/9 - 2470*(1/d)^4*budget - fee ≤ w n + η := by
  constructor
  · intro h
    obtain ⟨_,_,a⟩ := h 1 one_pos 0
    refine ⟨((approxGame_iff hd).mp a).1,fun η hη N => ?_⟩
    obtain ⟨n,hn,g⟩ := h η hη N
    exact ⟨n,hn,((approxGame_iff hd).mp g).2⟩
  rintro ⟨b,h⟩ η hη N
  obtain ⟨n,hn,u⟩ := h η hη N
  exact ⟨n,hn,(approxGame_iff hd).mpr ⟨b,u⟩⟩

end Werner.Swap
