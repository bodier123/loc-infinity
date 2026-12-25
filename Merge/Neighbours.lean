module

public import Merge.Grouped

@[expose] public section
/-! A second way to pay for the factors that meet one block. The analytic
spectral estimate and the bound on each negative event are paper inputs.
Here we check the scalar loss, the union bound and two concrete budgets. -/
noncomputable section
open Finset
namespace Werner.Merge.Neighbours

theorem replacement_cost {B B' V T H : ℝ} (ht : 0 ≤ T) (small : H ≤ T/10^9)
    (mass : V ≤ (41/5)*T+21000001*H)
    (lower : (208*T-27*(9/20)*V)/181 ≤ B)
    (upper : B' ≤ (25/27)*B + (416/4887)*(T+2*H)) :
    B' ≤ (107/100)*B := by
  linarith only [ht,small,mass,lower,upper]

/-- Worst price per site, attained in the budget by a size-two factor
whose two partners belong to distinct size-two factors. -/
def perSite : ℝ := 1336070647585219/50000000000000000000000000

theorem perSite_eq : perSite = Haar.error 2 * (107/100)^4 / 2 := by
  norm_num [perSite,Haar.error,ErrorSchedule.error,ErrorSchedule.update,Haar.rows,Haar.row]

theorem pair_cap : 4*9355792691*perSite < 1 ∧ 1 ≤ 4*9355792692*perSite := by
  norm_num [perSite]

/-- A block of size one or two touches at most twice its own number of sites. -/
theorem price {k d : ℕ} (hk : 1 ≤ k) (cap : k ≤ 2) (touch : d ≤ 2*k) :
    Haar.error k * (107/100)^d ≤ (k:ℝ)*perSite := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 107/100) touch)
    (Haar.extended_errors (by omega)).1)
  have c : k = 1 ∨ k = 2 := by omega
  rcases c with rfl|rfl <;>
    norm_num [perSite,Haar.error,ErrorSchedule.error,ErrorSchedule.update,Haar.rows,Haar.row]

variable {I Ω : Type} [Fintype I] [DecidableEq I] [TopologicalSpace Ω]

/-- I indexes the factors of *both* products. The site count below is
therefore twice the number of copies. -/
def Controlled (μ : Mean Ω) (p : I → C(Ω,ℝ)) (w : C(Ω,ℝ)) (m : ℕ) : Prop :=
  ∃ k d : I → ℕ, (∑ i, k i) ≤ 2*m ∧
    ∀ i, 1 ≤ k i ∧ k i ≤ 2 ∧ d i ≤ 2*k i ∧
      μ.E (neg (p i) * (pos (rest p i)*w)) ≤
        Haar.error (k i) * (107/100)^d i * μ.E (|(∏ j, p j)| * w)

theorem union {μ : Mean Ω} {p : I → C(Ω,ℝ)} {w : C(Ω,ℝ)} (hw : ∀ z, 0 ≤ w z)
    {m : ℕ} (h : Controlled μ p w m) {q : ℝ} (budget : 2*(m:ℝ)*perSite ≤ q)
    (hq : q < 1) : SignBound μ (q/(1-q)) (∏ i, p i) w := by
  obtain ⟨k,d,fit,cert⟩ := h
  let B := μ.E (|(∏ j, p j)| * w)
  have nn : 0 ≤ B := μ.nonneg _ fun z => mul_nonneg (abs_nonneg _) (hw z)
  have f : (∑ i, (k i:ℝ)) ≤ 2*(m:ℝ) := by exact_mod_cast fit
  have r : μ.E (neg (∏ i, p i)*w) ≤ q*B := by
    calc
      _ ≤ μ.E (∑ i, neg (p i)*(pos (rest p i)*w)) := by
        apply μ.mono
        apply ContinuousMap.le_def.mpr
        intro z
        simpa only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,sum_mul,mul_assoc] using
          mul_le_mul_of_nonneg_right (negative_cover p z) (hw z)
      _ ≤ ∑ i, (k i:ℝ)*perSite*B := by
        rw [map_sum]
        apply sum_le_sum
        intro i _
        obtain ⟨a,b,c,r⟩ := cert i
        exact r.trans (mul_le_mul_of_nonneg_right (price a b c) nn)
      _ ≤ _ := by
        rw [← sum_mul,← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right f (by norm_num [perSite] : (0:ℝ) ≤ perSite)).trans budget) nn
  have decomp : B = μ.E (pos (∏ i, p i)*w) + μ.E (neg (∏ i, p i)*w) := by
    unfold B
    rw [split_abs,add_mul,map_add]
  rw [decomp] at r
  rw [SignBound,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hq)]
  linarith only [r]

theorem at_cap (μ : Mean Ω) (p : I → C(Ω,ℝ)) (w : C(Ω,ℝ)) (hw : ∀ z, 0 ≤ w z)
    (h : Controlled μ p w 9355792691) :
    (1-4*9355792691*perSite)*μ.E (|(∏ i, p i)| * w) ≤ μ.E ((∏ i, p i)*w) := by
  have a := (opposite_iff μ (∏ i, p i) w (by norm_num [perSite] :
    2*(9355792691:ℝ)*perSite < 1)).mpr (union hw h (by norm_num) (by norm_num [perSite]))
  convert a using 3
  norm_num [perSite]

theorem nine_billion (μ : Mean Ω) (p : I → C(Ω,ℝ)) (w : C(Ω,ℝ)) (hw : ∀ z, 0 ≤ w z)
    (h : Controlled μ p w 9000000000) :
    (1-2*(241/500:ℝ))*μ.E (|(∏ i, p i)| * w) ≤ μ.E ((∏ i, p i)*w) :=
  (opposite_iff _ _ _ (by norm_num : (241/500:ℝ) < 1)).mpr
    (union hw h (by norm_num [perSite]) (by norm_num))

theorem mixed {n : ℕ} (hn : n ≤ 1026) (μ : Mean Ω) (Z : C(Ω,ℝ)) (p : I → C(Ω,ℝ))
    (w : C(Ω,ℝ)) (hw : ∀ z, 0 ≤ w z)
    (hz : (1-2*Haar.error n)*μ.E (|Z| * (pos (∏ i, p i)*w)) ≤ μ.E (Z*(pos (∏ i, p i)*w)))
    (h : Controlled μ p (pos Z*w) 2800000000) :
    (1-2*(499/999:ℝ))*μ.E (|Z*(∏ i, p i)| * w) ≤ μ.E (Z*(∏ i, p i)*w) :=
  Grouped.with_block hn μ Z (∏ i, p i) w hw hz (s:=(3/20)/(1-3/20))
    (by norm_num) (by norm_num) (by norm_num)
    (union (fun z => mul_nonneg (le_max_right _ _) (hw z)) h (by norm_num [perSite]) (by norm_num))

end Werner.Merge.Neighbours
