module

public import Solution.Law
public import Merge.Moments

/-!
# Multilinear tests from collective measurements

Positivity is only required at tuples of rays. The linear slice identity
holds with arbitrary matrices in every other register.
-/
@[expose] public noncomputable section
open Finset Function
open scoped ComplexConjugate ComplexOrder
namespace Werner.Triad
open Werner.Merge Werner.Alignment

variable {n : ℕ}

def test (M : Op n) (u : Fin n → Single) : ℝ :=
  (∑ i, ∑ j, M i j * ∏ s, u s (j s) (i s)).re

private theorem update_prod (u : Fin n → Single) (s : Fin n) (r : Single)
    (i j : Word n) :
    (∏ k, update u s r k (j k) (i k)) =
      r (j s) (i s) * ∏ k ∈ univ.erase s, u k (j k) (i k) := by
  rw [← mul_prod_erase _ _ (mem_univ s),update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]

theorem slices (M : Op n) : Slices (test M) := by
  intro s u
  refine ⟨{ toFun := fun r => test M (update u s r)
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro r q
    simp only [test,update_prod,Matrix.add_apply,add_mul,mul_add,sum_add_distrib,Complex.add_re]
  · intro c r
    simp only [test,update_prod,Matrix.smul_apply,Complex.real_smul,RingHom.id_apply,smul_eq_mul,
      mul_assoc]
    simp_rw [mul_left_comm (M _ _) (c:ℂ)]
    simp only [← mul_sum]
    simp [Complex.mul_re]

theorem positive {M : Op n} (h : M.PosSemidef) : PositiveOn IsRay (test M) := by
  intro u hu
  choose v hv using hu
  let w : Word n → ℂ := fun i => ∏ s, v s (i s)
  have hw := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg w)).1
  have he : (∑ i, ∑ j, M i j * ∏ s, u s (j s) (i s)) = star w ⬝ᵥ M.mulVec w := by
    simp only [hv,ray,Matrix.vecMulVec_apply,Pi.star_apply,dotProduct,Matrix.mulVec,mul_sum,
      prod_mul_distrib,w,star_prod]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [test,he]
  exact hw

section
variable {Ω : Type} [Fintype Ω] [TopologicalSpace Ω] [DiscreteTopology Ω]
    (d : Draw Ω Single IsRay)

abbrev Sample (Ω : Type) (n : ℕ) := Fin n → Ω

def site (n : ℕ) (H : Ω → Single) : Site (Sample Ω n) n :=
  fun s i j => ⟨fun z => H (z s) i j,continuous_of_discreteTopology⟩

omit [Fintype Ω] in
theorem response_eq (H : Ω → Single) (M : Op n) (z : Sample Ω n) :
    response (site n H) M z = test M (H ∘ z) := by
  simp only [response,reC_eval,evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    tensor,ContinuousMap.prod_apply]
  rfl

def lawMean (n : ℕ) : Mean (Sample Ω n) :=
  Six.discrete (weight d.w) (weight_nn d.nonneg) (weight_sum d.total n)

theorem mult_test {M N : Op n} (D : Op n) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (e : ℕ → ℝ) (he : 0 ≤ e 0) (last : e n ≤ 1)
    {c : ℝ} (cmp : ∀ k < n, d.Compare (e k) (e (k+1)) c) (hc : 0 ≤ c) :
    0 ≤ (lawMean d n).E
      (response (site n d.K) M * response (site n d.K) N * |response (site n d.Q) D|) := by
  change 0 ≤ ∑ z, weight d.w z * ((response (site n d.K) M z *
    response (site n d.K) N z) * |response (site n d.Q) D z|)
  simp_rw [response_eq]
  exact d.pairs (slices M) (slices N) (slices D) (positive hM) (positive hN)
    ⟨ray (0:Vec),0,rfl⟩ e he last cmp hc

theorem moments {t : ℝ} (h : Actual d t) (i k j l : Word n) :
    (lawMean d n).complex (tensor (site n d.K) i k * tensor (site n d.Q) j l) =
      ∏ s, family t (i s,j s) (k s,l s) := by
  rw [lawMean,Six.discrete_complex]
  simp only [ContinuousMap.mul_apply,tensor,ContinuousMap.prod_apply,site,weight,
    Complex.ofReal_prod,← prod_mul_distrib]
  change (∑ z : Sample Ω n, ∏ s, (d.w (z s) : ℂ) *
    (d.K (z s) (i s) (k s) * d.Q (z s) (j s) (l s))) = _
  rw [← Fintype.prod_sum (fun s z => (d.w z:ℂ) *
    (d.K z (i s) (k s) * d.Q z (j s) (l s)))]
  simp only [h.exactMean]

end
end Werner.Triad
