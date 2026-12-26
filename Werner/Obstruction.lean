module

public import Werner.Recurrence

@[expose] public section
/-!
The scalar end of the rank-one obstruction on p. 20. The input inequality
is explicit. The geometry that yields it is separate. Neither conclusion is
a statement of nonlocality.
-/
noncomputable section
namespace Werner.Obstruction

def err : ℝ := 450/7 * (26/27-1/15)^2 / (181*27^7)
def mass : ℝ := 136/181
def fixed : ℝ := factor * ((1-tau)*(16/21) + tau)

/-- Necessary inequality from a rank-one test and a negative identity test. -/
def Passes (L : ℝ) (a : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i, i < n → a i*L + err ≤ a (i+1)*(mass+err)

theorem geometric {L : ℝ} (hL : mass+err < L) {a : ℕ → ℝ} {n : ℕ}
    (start : a 0 = 0) (test : Passes L a n) :
    (L/(mass+err))^n * err ≤ (L-(mass+err))*a n+err := by
  have hp : 0 < mass+err := by norm_num [mass,err]
  have hL0 := hp.trans hL
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have hh := ih (fun i hi => test i (by omega))
    have hm := mul_le_mul_of_nonneg_left (test n (by omega)) (sub_nonneg.mpr hL.le)
    rw [pow_succ,mul_right_comm,mul_div_assoc',div_le_iff₀ hp]
    linarith only [hm,mul_le_mul_of_nonneg_right hh hL0.le]

theorem crosses {L : ℝ} (hL : mass+err < L) {a : ℕ → ℝ} {n : ℕ}
    (start : a 0 = 0) (test : Passes L a n)
    (power : (L-mass+2*err)/(3*err) < (L/(mass+err))^n) :
    1/3 < a n := by
  have he : 0 < err := by norm_num [err]
  rw [div_lt_iff₀ (by positivity : 0 < 3*err)] at power
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hL.le)
  linarith only [power,geometric hL start test]

private theorem num_to_real {j a b u v : ℕ} (hb : 0 < b) (hv : 0 < v)
    (h : a*v^j < u^j*b) : (a:ℝ)/b < ((u:ℝ)/v)^j := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_pow,div_lt_div_iff₀ hb' (by positivity)]
  exact_mod_cast h

theorem fixed_319 (a : ℕ → ℝ) (start : a 0 = 0)
    (test : Passes fixed a 319) : 1/3 < a 319 := by
  apply crosses (by norm_num [fixed,mass,err,factor,tau]) start test
  rw [show (fixed-mass+2*err)/(3*err) = 32875645371424651/54640212 by
        norm_num [fixed,mass,err,factor,tau],
      show fixed/(mass+err) = 534592511685013635/501716866368229196 by
        norm_num [fixed,mass,err,factor,tau]]
  exact_mod_cast num_to_real (j:=319) (a:=32875645371424651) (b:=54640212)
    (u:=534592511685013635) (v:=501716866368229196)
    (by decide) (by decide) (by decide +kernel)

theorem universal_1343 (a : ℕ → ℝ) (start : a 0 = 0)
    (test : Passes (16/21) a 1343) : 1/3 < a 1343 := by
  apply crosses (by norm_num [mass,err]) start test
  rw [show (16/21-mass+2*err)/(3*err) = 5648590758902/43923 by norm_num [mass,err],
      show (16/21)/(mass+err) = 408957968824488/403309378109509 by norm_num [mass,err]]
  exact_mod_cast num_to_real (j:=1343) (a:=5648590758902) (b:=43923)
    (u:=408957968824488) (v:=403309378109509) (by decide) (by decide) (by decide +kernel)

end Werner.Obstruction
