# Working on the all-copy question

Start with [Goal.lean](Goal.lean) and the [referee report](AUDIT.md). The target is `localPowers candidate`. Its Lean reduction `from_thirty_one_iff` starts at 31. The [paper proof](paper/haar.tex) covers the next 996 lengths. Any cofinal set of lengths suffices by `cofinal_iff`.

## Questions worth pursuing

1. **Open.** Can the physical Haar comparison be formalized? The [estimate](Merge/Haar.lean) requires one frame for all measurements at a length. The [row schedule](Merge/HaarSchedule.lean) alone cannot supply it. The [weighted proof](paper/weighted.tex) also has analytic inputs.
2. **Open.** Can one use responses that depend on the entire local measurement, or prove a score ceiling directly at unbounded lengths? The [support condition](Merge/Completion.lean) and [fresh-block protocol](Merge/Fresh.lean) give two precise all-length classes. An unrestricted quantum memory across blocks is a different problem.
3. **Open.** What are the first failures of the original `PairSafe` and `Pooled`? Any sharp value needs both a witness and a lower range. See [the windows](Goal.lean). The six-copy case and [constant affine third scores](Merge/AffineThird.lean) have been resolved in Lean.
4. **Open.** Is there a Bell functional with a rigorously certified violation by this state? Specify every setting, effect and output and prove the classical bound against whole-setting strategies. A counterexample to [pooling](Merge/FullPool.lean) closes that particular route.

## Evidence and review

Use one branch per claim. Give the exact statement, its hypotheses and the step that uses it. Record failed approaches with a counterexample or the precise gap.

* Label results **Lean**, **paper** or **open**. State whether the claim concerns the state, a particular law, or a conditional estimate. Report numerical tests separately.
* Put proofs beside their dependencies. Import them through the library roots so that `Goal` reaches them. Expose missing estimates as propositions or hypotheses. Keep `sorry` and new axioms off main.
* For a change in scope add an explicit type check in [Audit.lean](Audit.lean). In [the formal proof guide](paper/main.tex), use e.g. `\lean{Lending.through_thirty}` for names relative to `Werner.Merge`. Reference resolution only checks names.
* For a computational bound give exact inputs, directed-rounding arguments and a reproducible checker. Test limiting cases. Keep the pinned original checker and its hash intact when extending a schedule. Commit TeX sources only, leaving generated files under `build/`.

## Checks

Use the [Lean 4.37.1 toolchain](lean-toolchain) with the [pinned mathlib 4.37.1 revision](lake-manifest.json). Run `lake exe cache get Goal` to fetch just the dependencies of the default target. A build from source also works. Use `lake build Merge.Sphere` to build one import tree.

Start new library files with `module`. Use `public import` for dependencies that downstream files need and `import` for proof-only dependencies. Mark exported declarations `public`. Follow the surrounding files for `@[expose]` when other modules need to unfold a definition. The audit and replay scripts load the full environment so their checks also reach private proofs.

| Command | Scope |
| --- | --- |
| `make test` | Standard-library Python, exact regressions and byte comparison of the generated tail polynomial |
| `make audit` | Build, imports, transitive axioms, named references, theorem types and comparison of compiled schedules against scripts and printed data |
| `make check` | `audit` and `test` |
| `make replay` | Kernel replay over direct external imports, with excluded unsafe and partial declarations counted |
| `make meshes` | Both partitions of the 721, 725 and 1,026 calculations |
| `make full` | `check`, `meshes` and remaining legacy and numerical checks including NumPy and SciPy controls |
| `make paper` | All five notes using pdfLaTeX or Tectonic, with reference checks |

CI runs `make check`, `make replay` and `make meshes`. Run `make full` and `make paper` locally for the complete review. Passing the two meshes checks the same analytic reduction twice. The human proof obligations are described in [AUDIT.md](AUDIT.md).
