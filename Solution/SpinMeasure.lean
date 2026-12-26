module

public import Solution.SpinAxes

/-!
# A finite family of joint POVMs at every length

The outcome records the spectator values, a Walsh mask, and a relative
phase. The mask count is exactly the dimension of the full register.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder ComplexConjugate BigOperators Matrix
namespace Werner.Spin.Limit

def bitMask (u v : Lab) : Bool :=
  ((u.1 == 1) && (v.1 == 1)) != ((u.2 == 1) && (v.2 == 1))

private theorem bit_zero (v w : Lab) (h : v ≠ w) :
    (∑ u, eps (bitMask u v) * eps (bitMask u w)) = 0 := by
  have e : ∀ i j : Lab, i ≠ j →
      (∑ u, (if bitMask u i then (-1:ℤ) else 1) * (if bitMask u j then (-1:ℤ) else 1)) = 0 := by
    decide +kernel
  have q := congrArg (Int.cast (R := ℝ)) (e v w h)
  simpa [eps] using q

variable {I : Type} [Fintype I] [DecidableEq I]

def mask (u : Reg I) (v : Reg I) : Bool :=
  decide ((∏ i, eps (bitMask (u i) (v i))) ≠ 1)

omit [DecidableEq I] in
theorem mask_prod (u v : Reg I) : eps (mask u v) = ∏ i, eps (bitMask (u i) (v i)) := by
  have e : (∏ i, eps (bitMask (u i) (v i))) ^ 2 = 1 := by simp [← prod_pow]
  rcases sq_eq_one_iff.mp e with h | h <;> simp only [mask,h] <;> norm_num [eps]

theorem mask_balanced : Balanced (mask (I := I)) := by
  intro i j
  split
  next h => subst j; simp [← sq]
  next h =>
    obtain ⟨s,hs⟩ := Function.ne_iff.mp h
    simp only [mask_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun k u => eps (bitMask u (i k)) * eps (bitMask u (j k)))]
    exact prod_eq_zero (mem_univ s) (bit_zero _ _ hs)

abbrev Seed (I : Type) := Signs (Reg I)
abbrev Answer (I : Type) := Signs I × Reg I × Phase

theorem reg_card : Fintype.card (Reg I) = 4 ^ Fintype.card I := by
  simp [Reg,Lab,Bit]

theorem sign_card : Fintype.card (Signs I) = 2 ^ Fintype.card I := by
  simp [Signs]

theorem answer_card : Fintype.card (Answer I) = 4 * 8 ^ Fintype.card I := by
  rw [Fintype.card_prod,Fintype.card_prod,sign_card,reg_card,Fintype.card_fin]
  rw [show 8 = 2 * 4 by decide,mul_pow]
  ring

def effect (d : Directions I) (g h : Seed I) (o : Answer I) : Mat (Reg I) :=
  (8 * 4 ^ Fintype.card I : ℝ)⁻¹ •
    (sector d o.1 * ray g h (mask o.2.1) o.2.2 * sector d o.1)

theorem effect_pos (d : Directions I) (g h : Seed I) (o : Answer I) :
    (effect d g h o).PosSemidef := by
  apply PosSemidef.smul _ (by positivity : (0:ℝ) ≤ (8 * 4 ^ Fintype.card I : ℝ)⁻¹)
  simpa only [sector_adj] using
    (ray_pos g h (mask o.2.1) o.2.2).mul_mul_conjTranspose_same (sector d o.1)

theorem effect_total (d : Directions I) (g h : Seed I) : (∑ o, effect d g h o) = 1 := by
  have e := ray_total mask_balanced g h
  rw [reg_card,Nat.cast_pow,Nat.cast_ofNat] at e
  simp only [Answer,Fintype.sum_prod_type,effect,← Finset.smul_sum,← Matrix.sum_mul,
    ← Matrix.mul_sum,e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,sector_idem,sector_total]
  exact inv_smul_smul₀ (by positivity) _

theorem effect_trace (d : Directions I) (g h : Seed I) (o : Answer I) (x : Word I) :
    (effect d g h o * word d x).trace.re =
      (8 * 4 ^ Fintype.card I : ℝ)⁻¹ *
      (ray g h (mask o.2.1) o.2.2 * block d o.1 x).trace.re := by
  rw [effect,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  congr 2
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (sector d o.1),block]
  simp only [Matrix.mul_assoc]


def test (d : Directions I) (g h : Seed I) (o : Answer I) (x : Word I) : ℝ :=
  probe g h (mask o.2.1) o.2.2 (block d o.1 x)

theorem test_trace (d : Directions I) (x : Word I) :
    (𝔼 g, 𝔼 h, ∑ o, test d g h o x * (effect d g h o * word d x).trace.re) =
      4 ^ Fintype.card I / 2 := by
  have e (a : Signs I) (u : Reg I) :
      (𝔼 g, 𝔼 h, ∑ c, test d g h (a,u,c) x * (effect d g h (a,u,c) * word d x).trace.re) =
        (8 * 4 ^ Fintype.card I : ℝ)⁻¹ * (4 * 2 ^ Fintype.card I) := by
    simp only [test,effect_trace,mul_left_comm _ (8 * 4 ^ Fintype.card I : ℝ)⁻¹,
      ← Finset.mul_sum,← mul_expect,probe_ray _ (block_adj d a x),block_pair,if_true]
    congr 2
    simpa using Complex.ofReal_re ((2:ℝ) ^ Fintype.card I)
  simp only [Answer,Fintype.sum_prod_type]
  simp only [expect_sum_comm univ (univ : Finset (Signs I))]
  have k (a : Signs I) :
      (𝔼 g, 𝔼 h, ∑ u : Reg I, ∑ c, test d g h (a,u,c) x *
          (effect d g h (a,u,c) * word d x).trace.re) =
        ∑ _u : Reg I, (8 * 4 ^ Fintype.card I : ℝ)⁻¹ * (4 * 2 ^ Fintype.card I) := by
    simp only [expect_sum_comm univ (univ : Finset (Reg I)),e]
  simp only [k,sum_const,card_univ,reg_card,sign_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring_nf
  rw [mul_comm (Fintype.card I) 2,pow_mul]
  norm_num

end Werner.Spin.Limit
