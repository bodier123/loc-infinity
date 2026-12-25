module

public import Merge.Sphere.Rays

@[expose] public section
/-! Twirling the two indices over all permutations has one diagonal
orbit and one orbit of ordered unequal pairs. -/

noncomputable section
open Finset
namespace Werner.Merge.Sphere

def shuffle (f : Letter → Letter → ℂ) (i j : Letter) := ∑ p : Perm, f (p i) (p j)

private theorem symm (f : Letter → Letter → ℂ) (i j : Letter) (p : Perm) :
    shuffle f (p i) (p j) = shuffle f i j :=
  Equiv.sum_comp (Equiv.mulRight p) (fun q => f (q i) (q j))

theorem shuffle_diag (f : Letter → Letter → ℂ) (i : Letter) :
    shuffle f i i = (Fintype.card Perm : ℂ)*(∑ j, f j j)/8 := by
  have e (j) : shuffle f j j = shuffle f i i := by
    simpa using symm f i i (Equiv.swap i j)
  have u : ∑ j, shuffle f j j = (Fintype.card Perm:ℂ)*(∑ j, f j j) := by
    unfold shuffle
    rw [sum_comm]
    simp only [Equiv.sum_comp _ (fun x => f x x), sum_const,card_univ,nsmul_eq_mul]
  simp only [e,sum_const,card_univ,nsmul_eq_mul] at u
  rw [← u]
  norm_num [Letter]

private theorem send {i j a b : Letter} (h : i ≠ j) (t : a ≠ b) :
    ∃ p : Perm, p i = a ∧ p j = b := by
  let q := Equiv.swap i a
  have ha : q i = a := Equiv.swap_apply_left _ _
  have ne : a ≠ q j := by rw [← ha]; exact q.injective.ne h
  exact ⟨q.trans (Equiv.swap (q j) b),
    by rw [Equiv.trans_apply,ha,Equiv.swap_apply_of_ne_of_ne ne t],
    by simp⟩

theorem shuffle_off (f : Letter → Letter → ℂ) {i j : Letter} (ne : i ≠ j) :
    shuffle f i j = (Fintype.card Perm:ℂ)*((∑ a, ∑ b, f a b) - ∑ a, f a a)/56 := by
  let D := (Fintype.card Perm : ℂ)*(∑ j, f j j)/8
  have t (a b) : shuffle f a b =
      shuffle f i j + (if a=b then D - shuffle f i j else 0) := by
    split
    next h => subst b; rw [shuffle_diag]; unfold D; ring
    next h =>
      obtain ⟨p,rfl,rfl⟩ := send ne h
      rw [symm,add_zero]
  have w : ∑ a, ∑ b, shuffle f a b = (Fintype.card Perm:ℂ)*(∑ a, ∑ b, f a b) := by
    unfold shuffle
    rw [sum_comm (f:=fun a b => ∑ p : Perm, f (p a) (p b))]
    conv_lhs =>
      arg 2
      ext b
      rw [sum_comm]
    rw [sum_comm]
    have each (p : Perm) : (∑ b, ∑ a, f (p a) (p b)) = ∑ a, ∑ b, f a b := by
      rw [sum_comm,← Equiv.sum_comp p (fun a => ∑ b, f a b)]
      exact sum_congr rfl fun a _ => Equiv.sum_comp p (f (p a))
    simp only [each,sum_const,card_univ,nsmul_eq_mul]
  conv_lhs at w =>
    arg 2
    ext a
    arg 2
    ext b
    rw [t a b]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,if_true] at w
  unfold D at w
  norm_num [Letter] at w
  linear_combination w/56

end Werner.Merge.Sphere
