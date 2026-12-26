import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

/- A finite trace of a dependency walk. Edges point from users to dependencies.
The order of pushes and repetitions in the pending list do not matter. -/
namespace Judge
variable {V : Type} {d : V → V → Prop} {s : Set V} {todo out roots : List V}

def Reach (d : V → V → Prop) (roots : List V) (v : V) : Prop :=
  ∃ r ∈ roots, Relation.ReflTransGen d r v

/-- Seen set, pending stack (top first), and the vertices inspected from now on.
The local conditions on a push are precisely coverage and absence of extras. -/
inductive Walk (d : V → V → Prop) : Set V → List V → List V → Prop
  | stop (s : Set V) : Walk d s [] []
  | skip {s : Set V} {x : V} {todo out : List V} (seen : x ∈ s) (tail : Walk d s todo out) :
      Walk d s (x :: todo) out
  | visit {s : Set V} {x : V} {todo out push : List V} (fresh : x ∉ s)
      (covers : ∀ y, d x y → y ∈ s ∨ y ∈ push)
      (only : ∀ y ∈ push, d x y)
      (tail : Walk d (insert x s) (push ++ todo) out) :
      Walk d s (x :: todo) (x :: out)

private theorem Walk.invariant (w : Walk d s todo out) :
    (∀ x ∈ todo, x ∈ s ∨ x ∈ out) ∧
    (∀ x ∈ out, ∀ y, d x y → y ∈ s ∨ y ∈ out) := by
  induction w with
  | stop => simp
  | skip seen _ ih =>
    refine ⟨?_,ih.2⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact Or.inl seen
    · exact ih.1 v h
  | @visit s x todo out push _ covers _ _ ih =>
    have move (z) (hz : z ∈ insert x s ∨ z ∈ out) : z ∈ s ∨ z ∈ x :: out := by
      rcases hz with h | h
      · change z = x ∨ z ∈ s at h
        rcases h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact move z (ih.1 z (List.mem_append.mpr (.inr h)))
    · intro z hz y hy
      rcases List.mem_cons.mp hz with rfl | h
      · rcases covers y hy with hs | hp
        · exact Or.inl hs
        · exact move y (ih.1 y (List.mem_append.mpr (.inl hp)))
      · exact move y (ih.2 z h y hy)

private theorem Walk.from_roots (w : Walk d s todo out)
    (start : ∀ x ∈ todo, Reach d roots x) : ∀ x ∈ out, Reach d roots x := by
  induction w with
  | stop => simp
  | skip _ _ ih => exact ih fun x hx => start x (List.mem_cons_of_mem _ hx)
  | @visit s x todo out push _ _ only _ ih =>
    have hx := start x List.mem_cons_self
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact hx
    · refine ih ?_ v h
      intro y hy
      rcases List.mem_append.mp hy with hpush | hold
      · obtain ⟨r,hr,path⟩ := hx
        exact ⟨r,hr,path.tail (only y hpush)⟩
      · exact start y (List.mem_cons_of_mem _ hold)

theorem Walk.mem_iff (w : Walk d ∅ roots out) (x : V) : x ∈ out ↔ Reach d roots x := by
  constructor
  · exact w.from_roots (fun r hr => ⟨r,hr,.refl⟩) x
  · rintro ⟨r,hr,path⟩
    induction path with
    | refl => exact (w.invariant.1 r hr).resolve_left (by simp)
    | tail _ edge ih => exact (w.invariant.2 _ ih _ edge).resolve_left (by simp)

theorem Walk.check_iff (w : Walk d ∅ roots out) (ok : V → Prop) :
    (∀ x ∈ out, ok x) ↔ ∀ x, Reach d roots x → ok x := by
  simp only [w.mem_iff]

end Judge
