module

public import Merge.Rows

@[expose] public section
/-! Finite complex projective design. An ordered pair selects either a
flat vector on eight coordinates or a flat vector on two coordinates.
The two halves of its support each carry half the squared mass. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Werner.Merge.Six

abbrev Shape := Letter × Letter
abbrev Noise := Letter → Fin 4
abbrev Cell := Shape × Noise
abbrev Axis := Fin 3
abbrev Seed := Cell × Axis × Bool

def weight (u : Shape) : ℝ := if u.1 = u.2 then 20/216 else 1/216
def mass (u : Shape) (i : Letter) : ℝ :=
  if u.1 = u.2 then 1/8 else
    ((if i = u.1 then 1 else 0) + (if i = u.2 then 1 else 0))/2

def side (u : Shape) (i : Letter) : Prop :=
  if u.1 = u.2 then i.val < 4 else i = u.1
instance (u : Shape) (i : Letter) : Decidable (side u i) := by unfold side; infer_instance

theorem mass_pos (u : Shape) (i : Letter) : 0 ≤ mass u i := by
  unfold mass
  split_ifs <;> norm_num

theorem mass_sum (u : Shape) : ∑ i, mass u i = 1 := by
  unfold mass
  split_ifs with e
  · norm_num [Letter]
  · rw [← sum_div,sum_add_distrib]
    norm_num

theorem half (u : Shape) : (∑ i, if side u i then mass u i else 0) = 1/2 := by
  by_cases h : u.1 = u.2
  · simp only [side,mass,h,ite_true]
    norm_num [Letter,Fin.sum_univ_succ]
  · simp only [side,mass,h,ite_false]
    rw [sum_ite_eq' _ u.1]
    norm_num [h]

theorem weight_sum : ∑ u, weight u = 1 := by
  have e (u : Shape) : weight u = 1/216 + (if u.1 = u.2 then 19/216 else 0) := by
    unfold weight
    split <;> norm_num
  simp_rw [e]
  rw [sum_add_distrib,Fintype.sum_prod_type (fun u : Shape => if u.1=u.2 then (19/216:ℝ) else 0)]
  norm_num [Letter,Shape]

theorem first_mass (i : Letter) : ∑ u, weight u * mass u i = 1/8 := by
  have e (a b : Letter) : weight (a,b) * mass (a,b) i =
      ((if i=a then 1 else 0) + (if i=b then 1 else 0))/432 +
        (if a=b then 20/1728 - (if i=a then 1/216 else 0) else 0) := by
    simp only [weight,mass]
    by_cases eq : a=b
    · subst b; split_ifs <;> norm_num
    · simp only [eq,ite_false]; ring
  rw [Fintype.sum_prod_type]
  simp only [e,sum_add_distrib,← sum_div,sum_sub_distrib]
  norm_num [Letter,sum_add_distrib,sum_sub_distrib,← sum_div]

theorem second_mass (i j : Letter) :
    ∑ u, weight u * mass u i * mass u j = (1 + (if i=j then 1 else 0))/72 := by
  let E (a b : Letter) : ℝ := if a=b then 1 else 0
  have e (a b : Letter) : weight (a,b) * mass (a,b) i * mass (a,b) j =
      (E i a*E j a + E i a*E j b + E i b*E j a + E i b*E j b)/864 +
        (if a=b then 20/13824 - (E i a*E j a)/216 else 0) := by
    simp only [weight,mass,E]
    by_cases eq : a=b
    · subst b; split_ifs <;> norm_num
    · simp only [eq,ite_false]; ring
  have se (x : Letter) : ∑ a, E x a = 1 := by simp [E]
  have sq : ∑ a, E i a * E j a = if i=j then 1 else 0 := by
    simp [E,ite_mul,eq_comm]
  rw [Fintype.sum_prod_type]
  simp only [e,sum_add_distrib,← sum_div,sum_sub_distrib]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul,se,sq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat,mul_one,one_mul,← sum_div,
    sum_sub_distrib,sum_add_distrib]
  norm_num [Letter,← sum_mul,← mul_sum,sq]
  ring_nf
  rw [← sum_mul,sq]
  split_ifs <;> ring

def ph (k : Fin 4) : ℂ :=
  if k=0 then 1 else if k=1 then Complex.I else if k=2 then -1 else -Complex.I

theorem ph_unit (k : Fin 4) : ph k * conj (ph k) = 1 := by
  unfold ph
  split_ifs <;> simp [Complex.I_mul_I]

theorem ph_next (k : Fin 4) : ph (k+1) = Complex.I * ph k := by
  fin_cases k <;> simp +decide [ph,Complex.I_mul_I]

def third (k : Axis) : ℂ :=
  if k=0 then 1 else if k=1 then ⟨-1/2,√3/2⟩ else ⟨-1/2,-√3/2⟩

theorem third_unit (k : Axis) : third k * conj (third k) = 1 := by
  unfold third
  split_ifs <;> apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem third_sum : ∑ k, third k = 0 := by
  rw [Fin.sum_univ_three]
  apply Complex.ext <;> norm_num [third,Axis,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  ring

def angle (k : Axis) (t : Bool) : ℂ := if t then third k else -third k

theorem angle_unit (k : Axis) (t : Bool) : angle k t * conj (angle k t) = 1 := by
  cases t <;> simp [angle,third_unit]

def amp (c : Cell) (i : Letter) : ℂ := ph (c.2 i) * (√(mass c.1 i) : ℂ)
def ray (z : Seed) (i : Letter) : ℂ :=
  amp z.1 i * (if side z.1.1 i then 1 else angle z.2.1 z.2.2)
def entry (z : Seed) (i j : Letter) : ℂ := ray z i * conj (ray z j)

theorem amp_sq (c : Cell) (i : Letter) : amp c i * conj (amp c i) = mass c.1 i := by
  unfold amp
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,ph_unit,one_mul,← Complex.ofReal_mul,
      ← sq,sq_sqrt (mass_pos _ _)]

theorem diag (z : Seed) (i : Letter) : entry z i i = mass z.1.1 i := by
  unfold entry ray
  rw [map_mul,mul_mul_mul_comm,amp_sq]
  split <;> simp [angle_unit]

theorem unit (z : Seed) : ∑ i, entry z i i = 1 := by
  simp only [diag,← Complex.ofReal_sum,mass_sum,Complex.ofReal_one]

theorem orthogonal (c : Cell) (k : Axis) :
    ∑ i, ray (c,k,true) i * conj (ray (c,k,false) i) = 0 := by
  have e (i : Letter) : ray (c,k,true) i * conj (ray (c,k,false) i) =
      2*(if side c.1 i then (mass c.1 i:ℂ) else 0) - mass c.1 i := by
    simp only [ray,map_mul]
    rw [mul_mul_mul_comm,amp_sq]
    split <;> simp [angle,third_unit]
    ring
  have t := congrArg Complex.ofReal (half c.1)
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero] at t
  simp only [e,sum_sub_distrib,← mul_sum,t,← Complex.ofReal_sum,mass_sum]
  norm_num

theorem opposite (c : Cell) (i j : Letter) (k : Axis) :
    entry (c,k,true) i j + entry (c,k,false) i j =
      entry (c,0,true) i j + entry (c,0,false) i j := by
  simp only [entry,ray,map_mul,angle,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> simp only [map_neg,map_one]
  · ring
  · ring
  · have e (a : Axis) : amp c i * third a * (conj (amp c j) * conj (third a)) =
        amp c i * conj (amp c j) := by rw [mul_mul_mul_comm,third_unit,mul_one]
    simp only [mul_neg,neg_mul,neg_neg,e]

theorem zero_diffs (c : Cell) (i j : Letter) :
    ∑ k, (entry (c,k,true) i j - entry (c,k,false) i j) = 0 := by
  simp only [entry,ray,map_mul,angle,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> simp [map_neg,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,← map_sum,third_sum]
end Werner.Merge.Six
