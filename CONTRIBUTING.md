# Working on the all-copy question

Start with [Goal.lean](Goal.lean) and the [referee report](AUDIT.md). The target is `localPowers wernerState`. Its Lean reduction `from_120_iff` starts at 120. The [paper proof](paper/haar.tex) covers the next 907 lengths. Any cofinal set of lengths suffices by `cofinal_iff`.

## Questions worth pursuing

1. **Open.** Can the 1,026-copy Haar estimate be formalized? The [estimate](Merge/Haar.lean) requires one frame for all measurements at a length. The [row schedule](Merge/HaarSchedule.lean) alone cannot supply it. The [weighted proof](paper/weighted.tex) also has analytic inputs.
2. **Open.** Can one use responses that depend on the entire local measurement, or prove a score ceiling directly at unbounded lengths? The [support condition](Merge/Completion.lean) and [fresh-block protocol](Merge/Fresh.lean) give two precise all-length classes. An unrestricted quantum memory across blocks is a different problem.
3. **Open.** What are the first failures of the original `PairSafe` and `Pooled`? Any sharp value needs both a witness and a lower range. See [the windows](Goal.lean). The six-copy case and [constant affine third scores](Merge/AffineThird.lean) have been resolved in Lean.
4. **Open.** Is there a Bell functional with a rigorously certified violation by this state? Specify every setting, effect and output and prove the classical bound against whole-setting strategies. A counterexample to [pooling](Merge/FullPool.lean) closes that particular route.

## All-copy test

**Only the trusted Comparator run can certify a submission.** The [five statements](checks/judge/Challenge.lean) use the pinned [state definitions](Merge/State.lean) and their [finite-dimensional extension](Merge/AllN/Dimensions.lean). The holes in that isolated file are Comparator questions. Nothing in `Goal` imports it.

Use `make alln` for regressions. For a local precheck, import the proposed theorem through `Goal` and run `make alln CERT=MyBranch.result GATE=scale`. Omitting `GATE` reports its strongest recognized type.

| Gate | Local precheck | What it proves |
| --- | --- | --- |
| `scale` | `Scaling s` | $n s(n)$ is unbounded. The state can still approach separability. |
| `werner` | `SomeWerner s` | $\limsup s(n)>0$. One fixed entangled Werner state works forever. |
| `w` | `FixedW s` or `localPowers wernerState` | $\limsup s(n)\ge 1$. W itself works forever. The schedule may approach one from below. |
| `n12` | `¬ LocEqSep8` | A refutation in dimension 8, with any state. |
| `any` | `¬ LocEqSep` | A counterexample in some finite dimensions. Alice and Bob can have different dimensions. |

The first three predicates live in [`Werner.AllN`](Merge/AllN/Test.lean). Each includes a proof of [safety](Merge/AllN/Safety.lean) for every positive length and every finite menu of joint POVMs. Strength is the Werner angle divided by the angle at $t=1/181$, so W has strength one. The checker also accepts the existential form, e.g. `∃ s, Scaling s`. For local testing, a proof for W satisfies every gate. A proof for a fixed entangled Werner state also satisfies `scale`, `n12` and `any`. A direct refutation alone makes no Werner claim.

* **Working in $t$?** Use `scaling_iff.mpr`. For every real $C$, exhibit a length and a physical local parameter with $nt\ge C$. This avoids choosing a schedule or doing trigonometry.
* **Working with another state?** Use `Werner.Merge.refute_any` with proofs of `localPowersOn ρ` and entanglement. For the 8-by-8 instance use `refute_of_state`.
* **Extending a cutoff?** [`finite_record`](Merge/AllN/Test.lean) proves that the speed inequalities allow any consistent finite record to continue with constant total strength. [`inverse_certified`](Merge/AllN/Baseline.lean) proves locality at $t=50/(181n)$ for every positive length. Lean proves this very schedule fails `scale`.

[The precheck](checks/AllN.lean) requires a closed theorem and audits its transitive axioms. Lean verifies the implications between gates in `Gate.sound`. A conditional reduction, a rate calculation alone or an unrecognized theorem shape fails. Wrap an equivalent result in one of the types above. Failure says only that this submission lacks the requested certificate.

The named local test also recognizes the physical `scale` and `werner` conclusions of [`scaling_iff_states`](Merge/AllN/Criteria.lean) and [`someWerner_iff`](Merge/AllN/Test.lean). Local test success and independent verification are separate results.

### Independent Comparator check

[Read the soundness proof](paper/judge.tex) or run `make judge-proof`. Lean checks the five actual question types, both dependency walks and the conditional verdict. Four gates imply a fixed entangled counterexample. Only `scale` stops at a rate. The last page states the assumptions on the runner, exports and kernels.

The [Comparator workflow](.github/workflows/comparator.yml) reports separately from the repository build. Its [trusted snapshot](checks/judge/project.tree) contains the reviewed combined library, including the 119-copy proof and the all-copy criteria. Put any additional lemmas under `Solution/`.

1. Start `Solution.lean` with `import Goal` and `open Werner Werner.Merge`. Copy the selected statement under its exact name, e.g. `AllCopies.n12`. Commit it at the root of a branch. Put helpers in `Solution/*.lean` or subdirectories and import them, e.g. `import Solution.Bounds`. No helper needs to land on main first.
2. Once the workflow is on the default branch, run [Comparator](https://github.com/bodier123/loc-infinity/actions/workflows/comparator.yml) from Actions with the gate and the full submission commit SHA. It reads regular Lean sources under `Solution/` and `Solution.lean` from that commit. The [launcher](checks/judge/verify.sh) reconstructs the pinned tree, checks the challenge hash, checks the Landlock write boundary and verifies that systemd blocks Unix, IPv4 and IPv6 stream and datagram sockets before running Comparator with both Lean and Nanoda. Both kernels must accept. Only the selected theorem is compared.
3. Check the exit status of **Verify the requested theorem**. The PR controls test a two-file, 9-by-17 conditional theorem and reject both an unfinished N12 proof and a proof of a substituted statement. A green controls job, a skipped step, a missing sandbox or a local precheck certifies no research claim.

The trusted inputs include the statement and its imports, verifier, pinned dependencies, kernels and runner. Review changes to them separately. [The snapshot](checks/judge/project.tree) records the Git objects for just the Lean sources and build inputs. To refresh after review, run `git ls-tree HEAD -- {Dichotomy,Merge,Werner}{,.lean} Goal.lean lakefile.toml lake-manifest.json lean-toolchain > checks/judge/project.tree` in Bash. The standalone Comparator matches this branch's Lean 4.33 toolchain. See [Lean's validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Evidence and review

Use one branch per claim. Give the exact statement, its hypotheses and the step that uses it. Record failed approaches with a counterexample or the precise gap.

* Label results **Lean**, **paper** or **open**. State whether the claim concerns the state, a particular law, or a conditional estimate. Report numerical tests separately.
* Put proofs beside their dependencies. Import them through the library roots so that `Goal` reaches them. Expose missing estimates as propositions or hypotheses. Keep `sorry` and new axioms out of all proofs. The standalone Comparator questions are excluded from the library.
* For a change in scope add an explicit type check in [Audit.lean](Audit.lean). Use `\lean{...}` in the proof guides. Names are relative to `Werner.Merge` in [main](paper/main.tex) and [pairs](paper/pairs.tex), and to `Werner.Alignment` in [Alignment](paper/Alignment.tex). Fully qualified `Werner.` names work in all three. Resolution checks names only.
* For a computational bound give exact inputs, directed-rounding arguments and a reproducible checker. Test limiting cases. Keep the pinned original checker and its hash intact when extending a schedule. Commit TeX sources only, leaving generated files under `build/`.

## Checks

Use [Lean 4.33.0](lean-toolchain) and the Mathlib, Physlib and QuantumLib revisions in [lake-manifest.json](lake-manifest.json). Run `lake exe cache get` if available. A build from source also works. Use `lake build Merge.Sphere` to build one import tree.

Start each library file with `module`. Use `public import` for public dependencies and `import` for proof-only dependencies. Mark exported declarations `public` and follow the surrounding files for `@[expose]` where clients unfold a definition. The replay driver loads the private parts of the project modules to check their proof bodies.

| Command | Scope |
| --- | --- |
| `make test` | Standard-library Python, exact regressions and byte comparison of the generated tail polynomial |
| `make audit` | Build, imports, transitive axioms, named references, theorem types and comparison of compiled schedules against scripts and printed data |
| `make judge-proof` | Check the judge theorem and its axioms against the actual challenge types |
| `make check` | `audit`, `test`, `alln` and `judge-proof` |
| `make replay` | Replay over external imports, checking repeated declarations, restored types and universe parameters, counting unsafe or partial exclusions |
| `make meshes` | Both partitions of the 721, 725 and 1,026 calculations |
| `make full` | `check`, `meshes` and remaining legacy and numerical checks including NumPy and SciPy controls |
| `make paper` | All notes using pdfLaTeX or Tectonic, with reference checks |

CI runs `make check`, `make replay` and `make meshes`. Run `make full` and `make paper` locally for the complete review. Passing the two meshes checks the same analytic reduction twice. The human proof obligations are described in [AUDIT.md](AUDIT.md).
