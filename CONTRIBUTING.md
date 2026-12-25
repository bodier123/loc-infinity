# Working on a proof

Start with [Goal.lean](Goal.lean). The target is `localPowers candidate`. The open hypothesis in `via_pooling` is one way to get there.

## Two questions worth a branch

1. Can we prove `Pooled 6`? The [abstract counterexample](Merge/PhaseLimit.lean) already obeys all the one-bit bounds. A proof using the masks needs another property of the [actual measurement table](Merge/PhasePool.lean).
2. Which third scores work in [the three-outcome example](Merge/ThirdOutcome.lean)? Keep the measurement fixed. Replace the midpoint by a general convex combination of the first two scores. Check the endpoints as well as the midpoint.

A negative pair rules out a pairwise argument. A negative sum would rule out this sufficient condition. A Bell violation requires a separate witness. Keep those conclusions distinct.

## Review

Use one issue and one branch per claim. Give the exact statement and the next proof step that would use it. A counterexample is useful if it closes a route. Leave scratch calculations on the branch.

- Put new proofs beside their dependencies. Import them through the corresponding library root so `Goal` reaches them.
- Express an open estimate as a proposition or a named hypothesis. Put all measurement restrictions in the theorem type. Keep `sorry` and new axioms off main.
- For a change to the main result, update the type checks in [Audit.lean](Audit.lean) and the [LaTeX note](paper/main.tex). Use `\lean{Lending.through_five}` for declarations relative to `Werner.Merge`.
- Keep the exact inputs and a rerunnable check for a computational claim. Label numerical evidence separately.

## Checks

Run `lake exe cache get` after cloning. The toolchain and mathlib revision are pinned. Use `lake build Merge.ThirdOutcome` to rebuild one module.

| Command | Scope |
| --- | --- |
| `make check` | Lean build, import and axiom audit, theorem types, LaTeX references, rational checks and regeneration of the tail polynomial |
| `make test` | Fast arithmetic checks without Lean |
| `make full` | Also run the numerical controls and both interval meshes. Requires NumPy and SciPy |
| `make paper` | Compile with Tectonic into the ignored `build/` directory |

The [231](Werner/Targets.lean) and [725](Merge/Finite.lean) calculations cover conditional routes. The missing estimates are part of their hypotheses. The [majority argument](Merge/Current.lean) is another way to attack the all-copy question.
