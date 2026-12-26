module

public import Solution.Coverage

/-!
# Four updates after the questions have been fixed

The invariant P below will say that a matrix element is nonzero.
We first prepare the available choices for every possible history.
After getting the word we can handle any pair of answer strings,
even one chosen as a function of that word.
-/
@[expose] public noncomputable section
open Finset Function
namespace Werner.Exclusion
variable {A I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq Y] {r : ℕ} {q : Y → ℝ} {θ : ℝ}
  {t : Tilt q r θ} {w : Fin (length I Y Z) → I → Y}

def Twice (p : Y → Z → A → Prop) (y : I → Y) (F : Finset I) (a b : I → Z) (u : I → A) :=
  (∃ i, i ∉ F ∧ p (y i) (a i) (u i)) ∧ (∃ j, j ∉ F ∧ p (y j) (b j) (u j))

theorem four (hw : t.Covers (Z:=Z) w)
    (p : Y → Z → A → Prop) (P : (I → A) → (I → A) → Prop)
    (start : ∃ u v, P u v)
    (left : ∀ u v, P u v → ∀ i : I, ∃ S : Room Y r, ∀ y ∈ S.val, ∀ z,
      ∃ a, p y z a ∧ P (update u i a) v)
    (right : ∀ u v, P u v → ∀ i : I, ∃ S : Room Y r, ∀ y ∈ S.val, ∀ z,
      ∃ a, p y z a ∧ P u (update v i a)) :
    ∃ j, ∀ F : Finset I, t.charge (w j) F < 1 → ∀ a b : I → Z, ∃ u v,
      P u v ∧ Twice p (w j) F a b u ∧ Twice p (w j) F a b v := by
  classical
  obtain ⟨u,v,h⟩ := start
  let State := {x : (I → A) × (I → A) // P x.1 x.2}
  let init : State := ⟨(u,v),h⟩
  choose S hs using fun (x : State) i => left _ _ x.property i
  choose R hr using fun (x : State) i => right _ _ x.property i
  have goL (x : State) (i : I) (y : Y) (z : Z) :
      ∃ x' : State, y ∈ (S x i).val → p y z (x'.val.1 i) ∧
        (∀ k, k ≠ i → x'.val.1 k = x.val.1 k) ∧ x'.val.2 = x.val.2 := by
    by_cases hy : y ∈ (S x i).val
    · obtain ⟨a,hp,ha⟩ := hs x i y hy z
      exact ⟨⟨(update x.val.1 i a,x.val.2),ha⟩,fun _ =>
        ⟨by simpa using hp,fun _ ne => update_of_ne ne _ _,rfl⟩⟩
    · exact ⟨x,fun h' => (hy h').elim⟩
  have goR (x : State) (i : I) (y : Y) (z : Z) :
      ∃ x' : State, y ∈ (R x i).val → p y z (x'.val.2 i) ∧
        (∀ k, k ≠ i → x'.val.2 k = x.val.2 k) ∧ x'.val.1 = x.val.1 := by
    by_cases hy : y ∈ (R x i).val
    · obtain ⟨a,hp,ha⟩ := hr x i y hy z
      exact ⟨⟨(x.val.1,update x.val.2 i a),ha⟩,fun _ =>
        ⟨by simpa using hp,fun _ ne => update_of_ne ne _ _,rfl⟩⟩
    · exact ⟨x,fun h' => (hy h').elim⟩
  choose L hL using goL
  choose D hD using goR
  let choices : System I Y Z r := fun
    | (none,_,_) => S init
    | (some (i,y,z),none,_) => S (L init i y z)
    | (some (i,y,z),some (k,y',z'),none) => R (L (L init i y z) k y' z')
    | (some (i,y,z),some (k,y',z'),some (s,y'',z'')) =>
      R (D (L (L init i y z) k y' z') s y'' z'')
  obtain ⟨j,hj⟩ := hw choices
  refine ⟨j,fun F hf a b => ?_⟩
  obtain ⟨i,_,hi,si⟩ := hj (none,none,none) F hf ∅ (by simp)
  let x := L init i (w j i) (a i)
  have pa : p (w j i) (a i) (x.val.1 i) := (hL init i (w j i) (a i) si).1
  let ei := some (i,w j i,a i)
  obtain ⟨k,hk',hk,sk⟩ := hj (ei,none,none) F hf {i} (by simp)
  have ik : i ≠ k := Ne.symm (mt mem_singleton.mpr hk')
  let x' := L x k (w j k) (b k)
  have full : Twice p (w j) F a b x'.val.1 := by
    obtain ⟨pb,prev,_⟩ := hL x k (w j k) (b k) sk
    exact ⟨⟨i,hi,(prev i ik).symm ▸ pa⟩,⟨k,hk,pb⟩⟩
  let ek := some (k,w j k,b k)
  obtain ⟨s,_,hs',ss⟩ := hj (ei,ek,none) F hf ∅ (by simp)
  let x'' := D x' s (w j s) (a s)
  obtain ⟨ps,_,es'⟩ := hD x' s (w j s) (a s) ss
  let es := some (s,w j s,a s)
  obtain ⟨l,hl',hl,sl⟩ := hj (ei,ek,es) F hf {s} (by simp)
  have sl' : s ≠ l := Ne.symm (mt mem_singleton.mpr hl')
  let x''' := D x'' l (w j l) (b l)
  obtain ⟨pl,prev,el⟩ := hD x'' l (w j l) (b l) sl
  refine ⟨x'''.val.1,x'''.val.2,x'''.property,?_,⟨s,hs',?_⟩,l,hl,pl⟩
  · exact (el.trans es').symm ▸ full
  · exact (prev s sl').symm ▸ ps

end Werner.Exclusion
