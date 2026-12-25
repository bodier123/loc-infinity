module

public import Merge.Schedule725

/-!
Exact scalar part of the independent Haar comparison. The rows are also
exported by scripts/check_schedules.py for comparison with the two meshes.
-/
@[expose] public section

namespace Werner.Merge.Haar

structure Stage where
  a : ℕ          -- delta = (4420-a) / 10⁵
  growth : ℕ     -- units of 10⁻⁵
  cap : ℕ        -- units of 10⁻⁹
  threshold : ℕ  -- units of 10⁻⁹, zero disables the extra split

def row (i : ℕ) : Stage :=
  if i < 375 then ⟨650,1838,1000,350⟩
  else if i < 500 then ⟨650,1855,10000,2600⟩
  else if i < 559 then ⟨650,1865,30000,7700⟩
  else if i < 624 then ⟨650,1880,100000,21000⟩
  else if i < 682 then ⟨650,1900,300000,45000⟩
  else if i < 745 then ⟨650,1930,1000000,140000⟩
  else if i < 781 then ⟨650,1960,2000000,280000⟩
  else if i < 827 then ⟨650,2010,5000000,600000⟩
  else if i < 861 then ⟨650,2070,10000000,0⟩
  else if i < 894 then ⟨655,2110,20000000,0⟩
  else if i < 937 then ⟨670,2160,50000000,0⟩
  else if i < 969 then ⟨680,2200,100000000,0⟩
  else if i < 987 then ⟨720,2290,150000000,0⟩
  else if i < 999 then ⟨745,2380,200000000,0⟩
  else if i < 1008 then ⟨780,2510,250000000,0⟩
  else if i < 1015 then ⟨830,2740,300000000,0⟩
  else if i < 1020 then ⟨890,3200,350000000,0⟩
  else if i < 1024 then ⟨895,3800,400000000,0⟩
  else ⟨1350,4300,440000000,0⟩

def rows (i : ℕ) : ErrorSchedule.Step := ⟨(row i).growth, (row i).cap, 202⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22000000 in
theorem scheduleChecked : ErrorSchedule.checkFrom rows 41452 41453 1024 0 ⟨0,1⟩ = true :=
  by decide +kernel

noncomputable section

abbrev error := ErrorSchedule.error rows

theorem schedule1024 : (∀ i < 1024, ErrorSchedule.passes rows i) ∧
    41452/100000 < error 1024 ∧ error 1024 < 41453/100000 := by
  simpa only [ErrorSchedule.endpoint,Nat.cast_ofNat] using
    ErrorSchedule.checked _ _ _ scheduleChecked

theorem errors {n : ℕ} (h : n ≤ 1024) : 0 ≤ error n ∧ error n < 41453/100000 :=
  ⟨(ErrorSchedule.mono rows (Nat.zero_le n)),
    (ErrorSchedule.mono rows h).trans_lt schedule1024.2.2⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 22000000 in
theorem extendedCheck : ErrorSchedule.checkFrom rows 45094 45095 1026 0 ⟨0,1⟩ = true :=
  by decide +kernel

theorem schedule1026 : (∀ i < 1026, ErrorSchedule.passes rows i) ∧
    45094/100000 < error 1026 ∧ error 1026 < 45095/100000 := by
  simpa only [ErrorSchedule.endpoint,Nat.cast_ofNat] using
    ErrorSchedule.checked _ _ _ extendedCheck

theorem extended_errors {n : ℕ} (h : n ≤ 1026) : 0 ≤ error n ∧ error n < 1/2 :=
  ⟨ErrorSchedule.mono rows (Nat.zero_le n),
    ((ErrorSchedule.mono rows h).trans_lt schedule1026.2.2).trans (by norm_num)⟩

set_option maxRecDepth 8192 in
private theorem earlier : ∀ i : Fin 725, 256 ≤ (WernerAudit725.row i).rate ∧
    465 ≤ (WernerAudit725.row i).fee ∧ (row i).growth ≤ 1930 := by decide +kernel

/-- The newer pair bound is strictly stronger at every positive length
covered by the older replay. -/
theorem improves {n : ℕ} (pos : 0 < n) (hn : n ≤ 725) : error n < WernerAudit725.error n := by
  induction n with
  | zero => omega
  | succ i ih =>
    have old : error i ≤ WernerAudit725.error i := by
      by_cases z : i = 0
      · subst i; exact le_rfl
      exact (ih (by omega) (by omega)).le
    obtain ⟨a,b,c⟩ := earlier ⟨i,by omega⟩
    have aa : (256:ℝ) ≤ (WernerAudit725.row i).rate := by exact_mod_cast a
    have bb : (465:ℝ) ≤ (WernerAudit725.row i).fee := by exact_mod_cast b
    have cc : ((row i).growth:ℝ) ≤ 1930 := by exact_mod_cast c
    have h := (errors (n:=i) (by omega)).1
    have q := mul_le_mul cc old h (by norm_num)
    have v := mul_le_mul_of_nonneg_right aa (h.trans old)
    change ErrorSchedule.error rows (i+1) < _
    rw [ErrorSchedule.error,ErrorSchedule.update,WernerAudit725.error,WernerAudit725.update]
    simp only [rows,Nat.cast_ofNat] at *
    linarith only [q,v,bb,old,h]

end
end Werner.Merge.Haar
