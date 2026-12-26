module

public import Merge.PhaseBase

@[expose] public section
/-! Freeze all coordinates but one. Arbitrary joint effects on the full
word space give affine functions of that single phase. -/
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Werner.Merge.Lending
variable {n : ℕ}

def pureVal (M : Op n) (v : Fin n → Vec) : ℝ :=
  (∑ i, ∑ j, M i j * ∏ s, pr (v s) (j s) (i s)).re

theorem pure_nn (M : Op n) (hM : M.PosSemidef) (v : Fin n → Vec) :
    0 ≤ pureVal M v := by
  let r : Rays Unit n := fun s i => ContinuousMap.const _ (v s i)
  have e := bob_nonnegative r M hM ()
  simp only [response,reC_eval,evalC,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,tensor,ContinuousMap.prod_apply] at e
  exact e

def Line (v : ℂ → Vec) : Prop := ∀ i, ∃ a b : ℂ, ∀ z, v z i = a + z*b

theorem line_flat (a r) : Line (flat a r) := by
  intro i
  unfold flat
  split
  · exact ⟨_,0,fun z => by rw [mul_zero,add_zero]⟩
  · exact ⟨0,_,fun z => by rw [zero_add,mul_comm]⟩

theorem line_neg {v : ℂ → Vec} (h : Line v) : Line (fun z => v (-z)) := by
  intro i
  obtain ⟨a,b,e⟩ := h i
  exact ⟨a,-b,fun z => by dsimp only; rw [e]; ring⟩

theorem line_u (c : Scene) : Line (u c) := by
  rcases c with ⟨a,r⟩|⟨x,y⟩
  · exact line_neg (line_flat a r)
  · exact fun i => ⟨unitEntry i x,0,fun _ => by simp [u]⟩

theorem line_w (c : Scene) : Line (w c) := by
  rcases c with ⟨a,r⟩|⟨x,y⟩
  · exact line_flat a r
  · exact fun i => ⟨unitEntry i y,0,fun _ => by simp [w]⟩

theorem wave_entry {v : ℂ → Vec} (h : Line v) (i j : Letter) (m : ℂ) :
    Wave (fun z => (m * pr (v z) i j).re) := by
  obtain ⟨a,b,u1⟩ := h i
  obtain ⟨c,d,u2⟩ := h j
  refine ⟨(m*(a*conj c + b*conj d)).re, m*b*conj c + conj (m*a*conj d),?_⟩
  intro z hz
  have sq : z*conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  have eq : m*pr (v z) i j =
      m*(a*conj c+b*conj d) + (z*(m*b*conj c) + conj (z*conj (m*a*conj d))) := by
    rw [pr,u1,u2,map_add,map_mul,map_mul,starRingEnd_self_apply]
    linear_combination (m*b*conj d)*sq
  dsimp only
  rw [eq,mul_add z,Complex.add_re,Complex.add_re,Complex.add_re,Complex.conj_re]

theorem wave_sum {ι : Type} [Fintype ι] (f : ι → ℂ → ℝ) (h : ∀ i, Wave (f i)) :
    Wave (fun z => ∑ i, f i z) := by
  unfold Wave at h
  choose a b e using h
  refine ⟨∑ i, a i,∑ i, b i,fun z hz => ?_⟩
  simp only [e _ z hz,sum_add_distrib,mul_sum,Complex.re_sum]

theorem pure_wave (M : Op n) (v : Fin n → Vec) (s : Fin n)
    {L : ℂ → Vec} (hl : Line L) :
    Wave (fun z => pureVal M (Function.update v s (L z))) := by
  simp only [pureVal,Complex.re_sum]
  apply wave_sum
  intro i
  apply wave_sum
  intro j
  let m := M i j * ∏ k ∈ univ.erase s, pr (v k) (j k) (i k)
  have eq (z : ℂ) : M i j * (∏ k, pr (Function.update v s (L z) k) (j k) (i k)) =
      m * pr (L z) (j s) (i s) := by
    rw [← prod_erase_mul _ _ (mem_univ s),Function.update_self,← mul_assoc]
    unfold m
    congr 2
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  simp_rw [eq]
  exact wave_entry hl _ _ _

abbrev Seeds (n : ℕ) := Fin n → SiteSeed
def selectRay (f : Mask n) (z : Seeds n) (s : Fin n) : Vec := rayAt (z s) (f s)
def selectBob (z : Seeds n) (s : Fin n) : Vec := bobAt (z s)
def X (M : Op n) (f : Mask n) (z : Seeds n) := pureVal M (selectRay f z)
def H (D : Op n) (z : Seeds n) := pureVal D (selectBob z)

theorem chosen (f : Mask n) (z : Seeds n) (s : Fin n) (c : Scene) (p : Hex) :
    selectRay f (Function.update z s (c,p)) =
      Function.update (selectRay f z) s (u c (if f s then -point p else point p)) := by
  funext j
  by_cases e : j=s
  · subst j; simp [selectRay,rayAt]
  · simp [selectRay,Function.update_of_ne e]

theorem changed (f : Mask n) (z : Seeds n) (s : Fin n) (hf : f s = true)
    (c : Scene) (p : Hex) :
    selectRay (toggle s f) (Function.update z s (c,p)) =
      Function.update (selectRay f z) s (u c (point p)) := by
  funext j
  by_cases e : j=s
  · subst j; simp [selectRay,rayAt,at_toggle,hf]
  · simp [selectRay,Function.update_of_ne e,away_toggle e]

theorem observed (z : Seeds n) (s : Fin n) (c : Scene) (p : Hex) :
    selectBob (Function.update z s (c,p)) =
      Function.update (selectBob z) s (w c (point p)) := by
  funext j
  by_cases e : j=s
  · subst j; simp [selectBob,bobAt]
  · simp [selectBob,Function.update_of_ne e]

def integrand (M N D : Op n) (f g : Mask n) (z : Seeds n) :=
  X M f z * X N g z * |H D z|

theorem slice_loan (M N D : Op n) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (f g : Mask n) (z : Seeds n) (s : Fin n) (hf : f s = true) (c : Scene) :
    (∑ p, integrand M N D f g (Function.update z s (c,p))) ≤
    15 * ∑ p, integrand M N D (toggle s f) g (Function.update z s (c,p)) := by
  let V (q : ℂ) := u c (if g s then -q else q)
  have lv : Line V := by
    unfold V
    cases g s
    · exact line_u c
    · exact line_neg (line_u c)
  have t := phase_loan _ _ _ (pure_wave M (selectRay f z) s (line_u c))
    (pure_wave N (selectRay g z) s lv) (pure_wave D (selectBob z) s (line_w c))
    (fun _ _ => pure_nn _ hm _) (fun _ _ => pure_nn _ hn _)
  simp only [integrand,X,H,changed f z s hf,chosen,observed,hf,ite_true]
  exact t
end Werner.Merge.Lending
