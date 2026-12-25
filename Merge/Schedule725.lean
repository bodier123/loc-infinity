module

public import Merge.ErrorSchedule

/-!
Independent scalar replay for the addendum to Correcting Werner probabilities.
The one-ray inequality (7) is NOT proved here. This file checks its schedule.
The verifier uses delta in the slice bounds. It does not enter the error update.
-/
@[expose] public section

namespace WernerAudit725

structure Stage where
  delta : ℕ  -- units 10^-4
  rate : ℕ   -- units 10^-4
  cap : ℕ    -- units 10^-6
  fee : ℕ    -- units 10^-13

/-- i counts completed copies. A new step uses the error after i copies. -/
def row (i : ℕ) : Stage :=
  if i < 476 then ⟨331,256,300,465⟩
  else if i < 523 then ⟨331,257,1000,510⟩
  else if i < 550 then ⟨330,260,2000,510⟩
  else if i < 566 then ⟨330,263,3000,510⟩
  else if i < 585 then ⟨330,268,5000,510⟩
  else if i < 611 then ⟨330,273,10000,510⟩
  else if i < 636 then ⟨330,282,20000,510⟩
  else if i < 660 then ⟨330,298,40000,510⟩
  else if i < 679 then ⟨330,323,75000,510⟩
  else if i < 688 then ⟨325,333,100000,510⟩
  else if i < 700 then ⟨320,355,150000,510⟩
  else if i < 707 then ⟨320,390,200000,510⟩
  else if i < 713 then ⟨300,420,250000,510⟩
  else if i < 717 then ⟨290,448,300000,510⟩
  else if i < 720 then ⟨270,475,350000,510⟩
  else if i < 723 then ⟨270,490,400000,510⟩
  else ⟨265,510,435000,510⟩

open Werner.Merge

def encode (s : Stage) : ErrorSchedule.Step :=
  ⟨10*s.rate,1000*s.cap,s.fee⟩

def rows (i : ℕ) := encode (row i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem scheduleChecked : ErrorSchedule.checkFrom rows 44898 44899 725 0 ⟨0,1⟩ = true :=
  by decide +kernel

noncomputable section

def update (r : Stage) (e : ℝ) :=
  (1 + (r.rate : ℝ)/10000)*e + (r.fee : ℝ)/10000000000000

def error : ℕ → ℝ
  | 0 => 0
  | i+1 => update (row i) (error i)

private theorem match_error (i : ℕ) : ErrorSchedule.error rows i = error i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ErrorSchedule.error,ih,error]
    simp only [ErrorSchedule.update,rows,encode,update,Nat.cast_mul,Nat.cast_ofNat]
    ring

def passes (i : ℕ) : Prop :=
  0 ≤ error i ∧ error i ≤ (row i).cap / (1000000:ℝ) ∧ error (i+1) < 1/2

def endpoint (i : ℕ) : Prop :=
  44898/100000 < error i ∧ error i < 44899/100000 ∧
    18515/100000 < (1 - 2*error i)/(1-error i)

theorem schedule725 : (∀ i < 725, passes i) ∧ endpoint 725 := by
  obtain ⟨h,e⟩ := ErrorSchedule.checked _ _ _ scheduleChecked
  constructor
  · intro i hi
    have p := h i hi
    simp only [ErrorSchedule.passes,match_error,rows,encode,Nat.cast_mul,Nat.cast_ofNat] at p
    exact ⟨p.1,by linarith only [p.2.1],p.2.2⟩
  · simp only [ErrorSchedule.endpoint,match_error,Nat.cast_ofNat] at e
    have margin {x : ℝ} (hx : x < 44899/100000) :
        18515/100000 < (1 - 2*x)/(1 - x) :=
      (lt_div_iff₀ (by linarith only [hx])).mpr (by linarith only [hx])
    exact ⟨e.1, e.2, margin e.2⟩

end
end WernerAudit725
