module

public import Merge.Sphere.Mesh

/-! A sign change followed by a coordinate permutation moves any vertex to 0
in the index set and preserves all dot products. -/

@[expose] public noncomputable section
namespace Werner.Merge.Sphere

def move {R : Type} [Neg R] (i : Index) (u : V R) : V R :=
  let x := if i.val % 2 = 0 then u.x else -u.x
  let y := if (i.val/2) % 2 = 0 then u.y else -u.y
  let z := if (i.val/4) % 2 = 0 then u.z else -u.z
  let j := i.val / 8
  if j = 0 then ⟨x,y,z⟩ else if j = 1 then ⟨x,z,y⟩ else if j = 2 then ⟨y,x,z⟩
  else if j = 3 then ⟨z,x,y⟩ else if j = 4 then ⟨y,z,x⟩ else ⟨z,y,x⟩

theorem move_dot (i : Index) (u v : V ℝ) : (move i u).dot (move i v) = u.dot v := by
  simp only [move, V.dot]
  split_ifs <;> simp <;> ring

theorem move_ball {x : V ℝ} (h : Ball x) (i : Index) : Ball (move i x) := by
  unfold Ball; rw [move_dot]; exact h

private def code (u : V ℤ) : Index :=
  let k : ℕ :=
    if u.x.natAbs = 45 then (if u.y.natAbs = 80 then 0 else 1)
    else if u.x.natAbs = 80 then (if u.y.natAbs = 45 then 2 else 3)
    else (if u.y.natAbs = 45 then 4 else 5)
  let j := 8*k + (if u.x < 0 then 1 else 0) + (if u.y < 0 then 2 else 0) +
    (if u.z < 0 then 4 else 0)
  ⟨j%48, Nat.mod_lt _ (by decide)⟩

private def shift (i j : Index) := code (move i (point j))

set_option maxHeartbeats 2000000 in
private theorem shift_ok : ∀ i j : Index,
    (point (shift i j)).x = (move i (point j)).x ∧
    (point (shift i j)).y = (move i (point j)).y ∧
    (point (shift i j)).z = (move i (point j)).z := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem shift_bij : ∀ i k : Index, ∃ j, shift i j = k := by decide +kernel

@[no_expose] def perm (i : Index) : Equiv.Perm Index := Equiv.ofBijective (shift i)
  (Finite.surjective_iff_bijective.mp (shift_bij i))

theorem perm_self (i : Index) : perm i i = 0 := by
  change shift i i = 0
  revert i; decide +kernel

theorem perm_node (i j : Index) : node (perm i j) = move i (node j) := by
  change (point (shift i j)).real = _
  simp only [node, V.real, (shift_ok i j).1, (shift_ok i j).2.1, (shift_ok i j).2.2, move]
  split_ifs <;> simp

end Werner.Merge.Sphere
