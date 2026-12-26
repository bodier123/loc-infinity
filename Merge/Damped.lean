module

public import Merge.Lending

@[expose] public section
/-! Replace the cut-dependent off-diagonal multiplier by its average.
The result still reproduces every linear test on the same Bob prior.
Positivity on partially specified matrices is proved in Completion. -/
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
  exact iid_moment weight L Q moment_eq i k j l

theorem reproduce (M D : Op n) (h : M.IsHermitian) :
    born M D = (law n).E (response (field n) M * response (bob n) D) :=
  reproduce_of_moments (law n) (field n) (bob n) (fun _ _ _ _ => herm _ _ _) product_moments M D h

end Werner.Merge.Lending.Damped
