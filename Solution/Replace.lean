module

public import Solution.Three
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacement at an arbitrary site

The fresh-site inequality takes *arbitrary* linear forms, because the sites
already treated have signed kernels. Its right side instead fixes three rays
before invoking the induction hypothesis on the other sites.
-/
@[expose] public noncomputable section
open Finset Function
namespace Werner.Triad

variable {Ω V : Type} [Fintype Ω]

structure Draw (Ω V : Type) [Fintype Ω] (ray : V → Prop) where
  w : Ω → ℝ
  nonneg : ∀ z, 0 ≤ w z
  total : ∑ z, w z = 1
  K : Ω → V
  Q : Ω → V
  P : Ω → Bool → V
  pure : ∀ z, ray (Q z)
  alt : ∀ z j, ray (P z j)

def debt (b x y h : ℝ) := fee b (x*y) * |h|

def alternatives (a : ℝ) (x y : Bool → ℝ) (h : ℝ) :=
  (∑ i, ∑ j, debt a (x i) (y j) h)/4

def weight (w : Ω → ℝ) {n : ℕ} (z : Fin n → Ω) := ∏ i, w (z i)

variable {n : ℕ}

omit [Fintype Ω] in
theorem weight_nn {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (z : Fin n → Ω) :
    0 ≤ weight w z := prod_nonneg fun i _ => hw (z i)

theorem weight_sum {w : Ω → ℝ} (hw : ∑ z, w z = 1) (n : ℕ) :
    ∑ z : Fin n → Ω, weight w z = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Ω) => w s)]
  simp [hw]

private def exchange (i : Fin n) : Equiv.Perm ((Fin n → Ω) × Ω) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv p := by simp [update_idem]
  right_inv p := by simp [update_idem]

omit [Fintype Ω] in
private theorem exchange_weight (w : Ω → ℝ) (i : Fin n) (z : Fin n → Ω) (s : Ω) :
    weight w (update z i s) * w (z i) = weight w z * w s := by
  have eq : (fun j => w (update z i s j)) = update (fun j => w (z j)) i (w s) := by
    funext j
    by_cases e : j = i <;> simp [e]
  unfold weight
  rw [eq,prod_update_of_mem (mem_univ _)]
  conv => rhs; rw [← update_eq_self i (fun j => w (z j))]
  rw [prod_update_of_mem (mem_univ _)]
  ring

theorem fresh_sum {w : Ω → ℝ} (hw : ∑ z, w z = 1) (i : Fin n) (f : (Fin n → Ω) → ℝ) :
    ∑ z, weight w z * f z =
      ∑ z, weight w z * ∑ s, w s * f (update z i s) := by
  let g (p : (Fin n → Ω) × Ω) := weight w p.1 * w p.2 * f p.1
  have h := Equiv.sum_comp (exchange (Ω:=Ω) i) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [g,exchange,Equiv.coe_fn_mk,exchange_weight] at h
  simp only [mul_sum,← mul_assoc]
  rw [h]
  apply sum_congr rfl
  intro z _
  rw [← sum_mul,← mul_sum,hw,mul_one]

variable [AddCommMonoid V] [Module ℝ V] {ray : V → Prop}

/-- No sign requirement on a slice with other sites fixed. -/
def Slices (f : (Fin n → V) → ℝ) : Prop :=
  ∀ (i : Fin n) (v : Fin n → V), ∃ l : V →ₗ[ℝ] ℝ, ∀ r, f (update v i r) = l r

def PositiveOn (ray : V → Prop) (f : (Fin n → V) → ℝ) : Prop :=
  ∀ v, (∀ i, ray (v i)) → 0 ≤ f v

def useSites (k : Ω → V) (s : Finset (Fin n)) (v : Fin n → V) (z : Fin n → Ω) :=
  fun i => if i ∈ s then k (z i) else v i

omit [Fintype Ω] [AddCommMonoid V] [Module ℝ V] in
private theorem switch_on (k : Ω → V) (s : Finset (Fin n)) (v : Fin n → V)
    (z : Fin n → Ω) (i : Fin n) (r : Ω) :
    useSites k (insert i s) v (update z i r) =
      update (useSites k s v z) i (k r) := by
  funext j
  by_cases e : j = i <;> simp [useSites,e]

omit [Fintype Ω] [AddCommMonoid V] [Module ℝ V] in
private theorem switch_off (k : Ω → V) {s : Finset (Fin n)} (v : Fin n → V)
    (z : Fin n → Ω) {i : Fin n} (hi : i ∉ s) (r : V) :
    useSites k s (update v i r) z = update (useSites k s v z) i r := by
  funext j
  by_cases e : j = i <;> simp [useSites,e,hi]

omit [AddCommMonoid V] [Module ℝ V] in
private theorem pure_update {v : Fin n → V} (hv : ∀ j, ray (v j)) (i : Fin n) {r}
    (hr : ray r) : ∀ j, ray (update v i r j) := by
  intro j
  by_cases e : j = i <;> simp [e,hr,hv]

namespace Draw

variable (d : Draw Ω V ray)

def Compare (a b c : ℝ) : Prop :=
  ∀ l f h : V →ₗ[ℝ] ℝ,
    (∑ z, d.w z * debt b (l (d.K z)) (f (d.K z)) (h (d.Q z))) ≤
    c * ∑ z, d.w z * alternatives a (l ∘ d.P z) (f ∘ d.P z) (h (d.Q z))

def cost (x y h : (Fin n → V) → ℝ) (s : Finset (Fin n)) (a : ℝ)
    (u v r : Fin n → V) (z : Fin n → Ω) :=
  debt a (x (useSites d.K s u z)) (y (useSites d.K s v z)) (h (useSites d.Q s r z))

def Safe (x y h : (Fin n → V) → ℝ) (s : Finset (Fin n)) (a : ℝ) : Prop :=
  ∀ u v r, (∀ j, ray (u j)) → (∀ j, ray (v j)) → (∀ j, ray (r j)) →
    ∑ z, weight d.w z * d.cost x y h s a u v r z ≤ 0

variable {x y h : (Fin n → V) → ℝ} {s : Finset (Fin n)} {i : Fin n} {a b c : ℝ}

omit [AddCommMonoid V] [Module ℝ V] in
theorem initial (hx : PositiveOn ray x) (hy : PositiveOn ray y) (ha : 0 ≤ a) :
    d.Safe x y h ∅ a := by
  intro u v r hu hv _
  apply sum_nonpos
  intro z _
  apply mul_nonpos_of_nonneg_of_nonpos (weight_nn d.nonneg _)
  unfold cost useSites debt fee
  simp only [notMem_empty,if_false]
  have hxy := mul_nonneg (hx u hu) (hy v hv)
  rw [abs_of_nonneg hxy]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [mul_nonneg ha hxy]) (abs_nonneg _)

private theorem replace_at (hx : Slices x) (hy : Slices y) (hh : Slices h)
    (cmp : d.Compare a b c) (hi : i ∉ s) (u v r : Fin n → V) (z : Fin n → Ω) :
    (∑ q, d.w q * d.cost x y h (insert i s) b u v r (update z i q)) ≤
    c * ∑ q, d.w q * ((∑ k, ∑ j, d.cost x y h s a
      (update u i (d.P q k)) (update v i (d.P q j)) (update r i (d.Q q)) z)/4) := by
  obtain ⟨l,hl⟩ := hx i (useSites d.K s u z)
  obtain ⟨f,hf⟩ := hy i (useSites d.K s v z)
  obtain ⟨g,hg⟩ := hh i (useSites d.Q s r z)
  simp only [cost,switch_on,switch_off _ _ _ hi,hl,hf,hg]
  exact cmp l f g

theorem next (hx : Slices x) (hy : Slices y) (hh : Slices h)
    (cmp : d.Compare a b c) (hc : 0 ≤ c) (hi : i ∉ s) (prev : d.Safe x y h s a) :
    d.Safe x y h (insert i s) b := by
  intro u v r hu hv hr
  rw [fresh_sum d.total i]
  apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (d.replace_at hx hy hh cmp hi u v r z) (weight_nn d.nonneg _)).trans
  simp only [mul_left_comm (weight d.w _) c,← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos hc
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro q _
  simp only [mul_left_comm (weight d.w _) (d.w q), ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (d.nonneg q)
  simp only [← mul_div_assoc, mul_sum]
  have pull (f : (Fin n → Ω) → ℝ) : ∑ z, f z / 4 = (∑ z, f z)/4 := by
    simp only [div_eq_mul_inv,sum_mul]
  rw [pull]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  rw [sum_comm]
  apply sum_nonpos
  intro k _
  rw [sum_comm]
  apply sum_nonpos
  intro j _
  exact prev _ _ _ (pure_update hu i (d.alt q k)) (pure_update hv i (d.alt q j))
    (pure_update hr i (d.pure q))

theorem propagate (hx : Slices x) (hy : Slices y) (hh : Slices h)
    (px : PositiveOn ray x) (py : PositiveOn ray y)
    (e : ℕ → ℝ) (he : 0 ≤ e 0)
    (cmp : ∀ k < n, d.Compare (e k) (e (k+1)) c) (hc : 0 ≤ c) :
    ∀ s : Finset (Fin n), d.Safe x y h s (e s.card) := by
  intro s
  induction s using Finset.induction_on with
  | empty => rw [card_empty]; exact d.initial px py he
  | @insert i s hi ih =>
    have bound : s.card < n :=
      (card_lt_univ_of_notMem hi).trans_eq (Fintype.card_fin _)
    rw [card_insert_of_notMem hi]
    exact d.next hx hy hh (cmp _ bound) hc hi ih

theorem pairs (hx : Slices x) (hy : Slices y) (hh : Slices h)
    (px : PositiveOn ray x) (py : PositiveOn ray y) (init : ∃ r, ray r)
    (e : ℕ → ℝ) (he : 0 ≤ e 0) (last : e n ≤ 1)
    (cmp : ∀ k < n, d.Compare (e k) (e (k+1)) c) (hc : 0 ≤ c) :
    0 ≤ ∑ z : Fin n → Ω, weight d.w z *
      (x (d.K ∘ z) * y (d.K ∘ z) * |h (d.Q ∘ z)|) := by
  obtain ⟨r,hr⟩ := init
  have p := d.propagate hx hy hh px py e he cmp hc univ
    (fun _ => r) (fun _ => r) (fun _ => r) (fun _ => hr) (fun _ => hr) (fun _ => hr)
  unfold cost useSites at p
  simp only [mem_univ,if_true,card_univ,Fintype.card_fin,← Function.comp_def] at p
  rw [← neg_nonpos,← sum_neg_distrib]
  apply le_trans _ p
  apply sum_le_sum
  intro z _
  rw [← mul_neg,← neg_mul]
  apply mul_le_mul_of_nonneg_left _ (weight_nn d.nonneg z)
  unfold debt fee
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [mul_nonneg (sub_nonneg.mpr last) (abs_nonneg (x (d.K ∘ z) * y (d.K ∘ z)))]

end Draw
end Werner.Triad
