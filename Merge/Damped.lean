import Merge.WordMeasure

/-! Replace the cut-dependent off-diagonal multiplier by its average.
The result still reproduces every linear test on the same Bob prior.
Each two-coordinate compression is positive, even after tensoring. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Werner.Merge.Lending.Damped
variable {n : ℕ}

def L (s : SiteSeed) (i k : Letter) : ℂ :=
  if i = k then K s i k else (-3/20:ℂ) * Q s i k
def field (n : ℕ) : Site (Seeds n) n :=
  fun s i k => ⟨fun z => L (z s) i k, continuous_of_discreteTopology⟩

theorem herm (s i k) : conj (L s i k) = L s k i := by
  by_cases e : i=k
  · subst k; simp [L,K_star]
  simp [L,e,Ne.symm e,Q,pr,mul_comm,map_ofNat]

theorem normalized (s : SiteSeed) : ∑ i, L s i i = 1 := by simpa [L] using K_unit s

theorem match_flat (a r p i k) :
    L (.inl (a,r),p) i k =
      (if i=k then (1:ℂ) else -3/20) * pr (flat a r (point p)) i k := by
  by_cases e : i=k
  · subst k
    simp [L,flat_K,multiplier]
  simp [L,e,Q,bobAt,w]

theorem match_diag (x y p i k) :
    L (.inr (x,y),p) i k = K (.inr (x,y),p) i k := by
  by_cases e : i=k
  · simp [L,e]
  simp [L,e,diag_Q,diag_K,unitEntry]

theorem moment_eq (i k j l : Letter) :
    (∑ s, (weight s:ℂ) * (L s i k * Q s j l)) = W i j k l := by
  rw [← moment,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun c p => (weight (c,p):ℂ) * (K (c,p) i k * Q (c,p) j l))]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [weight,sceneWeight,match_flat,flat_K,Q,bobAt,w,mul_assoc,← mul_sum,
      noise_moment _ _ (point_unit _),← sum_mul,mult_sum,sum_const,card_univ,nsmul_eq_mul]
    norm_num [Cut]
  · apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rw [match_diag]

theorem product_moments (i k j l : Word n) :
    (law n).complex (tensor (field n) i k * tensor (bob n) j l) = Wpow i j k l := by
  rw [law,Six.discrete_complex]
  simp only [tensor,ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  change (∑ z : Seeds n, (mass z:ℂ) * ((∏ s, L (z s) (i s) (k s)) *
     ∏ s, Q (z s) (j s) (l s))) = _
  simp only [mass,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s t => (weight t:ℂ) * (L t (i s) (k s) * Q t (j s) (l s)))]
  simp only [moment_eq,Wpow]

theorem reproduce (M D : Op n) (h : M.IsHermitian) :
    born M D = (law n).E (response (field n) M * response (bob n) D) :=
  reproduce_of_moments _ (fun _ _ _ _ => herm _ _ _) product_moments M D h

theorem diagonal (s : SiteSeed) (i : Letter) : L s i i = (‖L s i i‖:ℂ) := by
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [match_flat,if_pos rfl,one_mul,flat_diag _ _ _ (point_unit _)]
    norm_num
  · rw [match_diag,diag_K]
    simp only [unitEntry,ite_true]; split <;> simp

theorem two_entries (s : SiteSeed) (i k : Letter) :
    ‖L s i k‖^2 ≤ ‖L s i i‖ * ‖L s k k‖ := by
  by_cases e : i=k
  · subst k; rw [sq]
  rcases s with ⟨⟨a,r⟩|⟨x,y⟩,p⟩
  · rw [match_flat,match_flat,match_flat,if_neg e,if_pos rfl,if_pos rfl,one_mul,one_mul]
    simp only [pr,norm_mul,norm_star,Complex.norm_conj,mul_pow]
    have h : ‖(-3/20:ℂ)‖ ^ 2 ≤ 1 := by norm_num
    rw [← sq,← sq]
    exact (mul_le_of_le_one_left (by positivity) h).trans_eq rfl
  · rw [match_diag,diag_K]
    simp only [unitEntry,e,ite_false,ite_self,norm_zero,sq,zero_mul]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem tensor_two (z : Seeds n) (x y : Word n) :
    ‖tensor (field n) x y z‖^2 ≤ ‖tensor (field n) x x z‖ * ‖tensor (field n) y y z‖ := by
  simp only [tensor,ContinuousMap.prod_apply,norm_prod,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => two_entries (z i) _ _)

theorem tensor_diag (z : Seeds n) (x : Word n) :
    tensor (field n) x x z = (‖tensor (field n) x x z‖:ℂ) := by
  simp only [tensor,ContinuousMap.prod_apply,norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl (fun i _ => diagonal (z i) _)

theorem piece_nonnegative (z : Seeds n) (x y : Word n) (u : ℂ) (hu : u * conj u = 1) :
    0 ≤ response (field n) (Wheel.piece x y u) z := by
  have k : tensor (field n) x y z = conj (tensor (field n) y x z) := by
    simp only [tensor,ContinuousMap.prod_apply,map_prod]
    exact prod_congr rfl (fun i _ => (herm _ _ _).symm)
  rw [Wheel.piece_eval _ _ _ _ _ _ _ _ (tensor_diag z x) (tensor_diag z y) rfl k]
  have su : ‖u‖ = 1 := by
    have a := congrArg norm hu
    rw [norm_mul,Complex.norm_conj,norm_one] at a
    nlinarith [norm_nonneg u]
  have b := (abs_le.mp (Complex.abs_re_le_norm (u * tensor (field n) y x z))).1
  rw [norm_mul,su,one_mul] at b
  apply div_nonneg _ (by norm_num)
  have t : ‖tensor (field n) y x z‖ ≤
      (‖tensor (field n) x x z‖+‖tensor (field n) y y z‖)/2 := by
    nlinarith only [tensor_two z y x,norm_nonneg (tensor (field n) x x z),
      norm_nonneg (tensor (field n) y y z),
      sq_nonneg (‖tensor (field n) x x z‖-‖tensor (field n) y y z‖)]
  linarith only [t,b]

end Werner.Merge.Lending.Damped
