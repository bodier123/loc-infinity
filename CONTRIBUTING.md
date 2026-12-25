# Working on a proof

Start with [Goal.lean](Goal.lean). The target is `localPowers candidate`.
By `from_thirty_iff` it remains to prove `AllMeasurementsLocal n` for
$n \ge 30$. By `cofinal_iff` it suffices to handle an unbounded set of lengths.

## What changed

* `Pooled 6` follows from [the joint flip estimate](Merge/JointFlip.lean),
  which covers all lengths through 14. [The binary test](Merge/Angular.lean)
  refutes the hypothesis of `via_pooling`.
* For the old three-outcome probe, [every affine third score](Merge/AffineThird.lean)
  works in expectation. Only the fixed midpoint works pointwise on every
  positive-mass atom at every length.
* [A different representation](Merge/Sphere.lean) gives locality through 29.
  The two scheduled routes still require physical estimates. Read the
  [audit](AUDIT.md) before using them.

## Questions worth a branch

1. Can one go beyond the [distance-class estimate](Merge/Sphere/Budget.lean)
   by using constraints on adjacent pairs of sites?
2. Can the explicit [positive row](Merge/Angular/Positive.lean) be
   generalized to families of joint POVMs? A construction for one binary
   measurement does not address an arbitrary Bell experiment.
3. What are the first failures of `PairSafe` and `Pooled` for the original
   law? See `failure_windows`. Either answer concerns a sufficient criterion.
   A Bell violation requires a separate witness.

## Review

Use one issue and one branch per claim. Give the exact statement and the next proof step that would use it. A counterexample is useful if it closes a route. Leave scratch calculations on the branch.

- Put new proofs beside their dependencies. Import them through the corresponding library root so `Goal` reaches them.
- Express an open estimate as a proposition or a named hypothesis. Put all measurement restrictions in the theorem type. Keep `sorry` and new axioms off main.
- For a change to the main result, update the type checks in [Audit.lean](Audit.lean) and the [LaTeX note](paper/main.tex). Use `\lean{Lending.through_twenty_nine}` for declarations relative to `Werner.Merge`.
- Keep the exact inputs and a rerunnable check for a computational claim. Label numerical evidence separately.

## Checks

Run `lake exe cache get` after cloning. The toolchain and mathlib revision are pinned. Use `lake build Merge.ThirdOutcome` to rebuild one module.

| Command | Scope |
| --- | --- |
| `make check` | Lean build, import and axiom audit, theorem types, LaTeX references, rational checks and regeneration of the tail polynomial |
| `make test` | Fast arithmetic checks without Lean |
| `make full` | Also run the numerical controls and both interval meshes. Requires NumPy and SciPy |
| `make replay` | Optional kernel replay of the safe project declarations over external imports. Needs extra time and memory |
| `make paper` | Compile with pdfLaTeX or Tectonic into the ignored `build/` directory |

The [231](Werner/Targets.lean) and [725](Merge/Finite.lean) calculations cover conditional routes. The missing estimates are part of their hypotheses. The [majority argument](Merge/Current.lean) is another way to attack the all-copy question.
