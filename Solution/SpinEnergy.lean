module

public import Solution.SpinGram

/-!
# Weighted squared spin coefficients of an arbitrary joint effect

If R is a density matrix on n ququarts then
  ∑ x, 2^(order x) * Re(Tr(R Γ_x))^2 ≤ 5^n.
This uses all subsets of the n sites at once.
-/
@[expose] public noncomputable section
open Finset Matrix
open scoped ComplexOrder Matrix
namespace Werner.Spin.Energy
open Exclusion (box box_one box_mul)

def unitary : Letter → Mat Lab
  | none => 1
  | some i => G i

theorem selfadj (x : Letter) : (unitary x)ᴴ = unitary x := by
  cases x <;> simp [unitary,herm]

theorem unitary_sq (x : Letter) : unitary x * unitary x = 1 := by
  cases x <;> simp [unitary,invol]

theorem exchange (x y : Letter) : unitary x * unitary y = edge x y • (unitary y * unitary x) := by
  cases x with
  | none => simp [unitary,edge]
  | some i =>
    cases y with
    | none => simp [unitary,edge]
    | some k =>
      by_cases e : i = k
      · simp [e,unitary,edge]
      · simp [unitary,edge,e,anticomm e]

theorem edge_symm (x y : Letter) : edge x y = edge y x := by
  cases x <;> cases y <;> simp [edge,eq_comm]

variable {I : Type} [Fintype I] [DecidableEq I]

def W (x : Letters I) : Mat (Reg I) := box (unitary ∘ x)

def wt (x : Letters I) := ∏ i, factor (x i)
def parity (x y : Letters I) := ∏ i, edge (x i) (y i)
def order (x : Letters I) := #{i | x i ≠ none}

omit [DecidableEq I] in
theorem wt_eq (x : Letters I) : wt x = 2 ^ order x := by
  have e (u : Letter) : factor u = if u ≠ none then 2 else 1 := by cases u <;> simp [factor]
  simp only [wt,e,← prod_filter,prod_const,order]

omit [DecidableEq I] in
theorem word_selfadj (x : Letters I) : (W x)ᴴ = W x := adj_box _ (fun i => selfadj (x i))

theorem word_sq (x : Letters I) : W x * W x = 1 := by
  simp only [W,box_mul,Function.comp_apply,unitary_sq,box_one]

theorem word_exchange (x y : Letters I) : W x * W y = parity x y • (W y * W x) := by
  rw [W,W,box_mul,box_mul]
  ext i k : 1
  simp only [box,parity,Function.comp_apply,Matrix.smul_apply,smul_eq_mul,← prod_mul_distrib]
  exact prod_congr rfl fun t _ =>
    congrArg (fun M : Mat Lab => M (i t) (k t)) (exchange (x t) (y t))

def cross (R : Mat (Reg I)) := symm (gram R W)

theorem cross_entry (R : Mat (Reg I)) (x y : Letters I) :
    cross R x y = ((R * (W x * W y)).trace + (R * (W y * W x)).trace)/2 := by
  simp only [cross,symm_apply,gram,word_selfadj]

theorem cross_parity (R : Mat (Reg I)) (x y : Letters I) :
    parity x y * cross R x y = cross R x y := by
  have e : parity y x = parity x y := prod_congr rfl fun _ _ => edge_symm _ _
  have a := congrArg (fun T => (R * T).trace) (word_exchange x y)
  have b := congrArg (fun T => (R * T).trace) (word_exchange y x)
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,e] at a b
  rw [cross_entry,mul_div_assoc',mul_add,← a,← b,add_comm]

theorem twist_cross (R : Mat (Reg I)) : times I U ⊙ cross R = times I V ⊙ cross R := by
  ext x y : 1
  have e : times I V x y = parity x y * times I U x y := by
    simp only [times,box,V,prod_mul_distrib,parity]
  rw [hadamard_apply,hadamard_apply,e,mul_comm (parity _ _),mul_assoc,cross_parity]

omit [DecidableEq I] in
theorem times_ray (I : Type) [Fintype I] : times I (ray factor) = ray (@wt I _) := by
  ext x y : 1
  simp only [times,box,ray,wt,prod_mul_distrib,Complex.ofReal_prod]

omit [DecidableEq I] in
theorem times_d (x y : Letters I) :
    times I D x y = if x = y then (5:ℂ)^Fintype.card I * wt x else 0 := by
  by_cases e : x = y
  · subst y
    simp [times,D,box,prod_mul_distrib,wt,Complex.ofReal_prod]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    rw [if_neg e]
    exact prod_eq_zero (mem_univ i) (by simp [D,hi])

theorem test_upper {R : Mat (Reg I)} (e : R.trace = 1) (v : Letters I → ℝ) :
    test (times I D ⊙ cross R) v = 5^Fintype.card I * ∑ x, wt x * v x ^ 2 := by
  have d (x : Letters I) : cross R x x = 1 := by
    rw [cross_entry,word_sq,Matrix.mul_one,e]
    norm_num
  have h : (∑ x, ∑ y, (v x:ℂ) * (times I D ⊙ cross R) x y * v y) =
      ((5^Fintype.card I * ∑ x, wt x * v x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single x]
    · simp only [hadamard_apply,times_d,if_true,d,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      ring
    · intro y _ hxy
      simp [times_d,Ne.symm hxy]
    · simp
  rw [test,h,Complex.ofReal_re]

/-- Weighted degree bound, uniform in the joint density matrix. -/
theorem weighted {R : Mat (Reg I)} (hR : R.PosSemidef) (e : R.trace = 1) :
    (∑ x : Letters I, 2 ^ order x * (R * W x).trace.re ^ 2) ≤ 5^Fintype.card I := by
  let v := avg R W
  have p : (cross R).PosSemidef := symm_pos (gram_pos hR W)
  have q : (cross R - ray v).PosSemidef := symm_lower hR e word_selfadj
  have bound : (∑ x, wt x * v x ^ 2)^2 ≤ 5^Fintype.card I * ∑ x, wt x * v x ^ 2 := by
    rw [← test_square,← test_upper e]
    calc
      _ ≤ test (cross R ⊙ ray wt) v := by
        rw [hadamard_comm]
        exact test_hadamard q (ray_pos _) _
      _ ≤ test (times I U ⊙ cross R) v := by
        rw [hadamard_comm,← times_ray]
        exact test_hadamard (lower I) p _
      _ = test (times I V ⊙ cross R) v := by rw [twist_cross]
      _ ≤ _ := test_hadamard (upper I) p _
  simp only [wt_eq,v,avg] at bound
  by_contra! ha
  apply not_lt_of_ge bound
  rw [sq]
  exact mul_lt_mul_of_pos_right ha (lt_trans (by positivity) ha)

end Werner.Spin.Energy
