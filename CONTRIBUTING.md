# Working on a proof

Start with [Goal.lean](Goal.lean). The target is `localPowers candidate`. The hypothesis of `via_pooling` is refuted by `pooling_route_fails`. The 15-copy result and the 76-copy obstruction concern the same signed prior.

The [Haar argument](paper/haar.tex) uses a different signed representation and extends actual Bell locality through 1,024 copies. This is a mathematical proof with a finite certificate. See [REVIEW.md](REVIEW.md) for the scope of the audit.

## Further questions

1. What is the first failure of `Pooled` for this prior? The [full-row bound](Merge/RowCharges.lean) gives a lower bound of 16. The [full counterexample](Merge/FullPool.lean) gives an upper bound of 76.
2. Can the [positive replacement](Merge/WheelRow.lean) be extended to unrestricted POVMs using a response that depends on the entire POVM? A uniform proof of the linear score ceiling would suffice.
3. Which arguments can use the freedom of ordinary Bell strategies to depend on the full local setting?

The earlier six-copy and convex third-score questions are answered in [the finite proof](paper/main.tex). A negative pair rules out a pairwise argument. A negative sum rules out this sufficient condition. A Bell violation requires a separate witness.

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
| `make full` | Also run the numerical controls, earlier interval checks and both meshes of the Haar certificate. Requires NumPy and SciPy |
| `python3 -B checks/haar/verify.py` | Replay the 1,024-copy comparison with standard-library Python. Add `--audit` for the second mesh |
| `make paper` | Compile all notes with Tectonic or pdfLaTeX into `build/` |

The [231](Werner/Targets.lean) and [725](Merge/Finite.lean) calculations cover conditional routes. The missing estimates are part of their hypotheses. The [majority argument](Merge/Current.lean) is another way to attack the all-copy question.
