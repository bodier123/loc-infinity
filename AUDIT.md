# Referee report on the Werner-state argument

**Open.** For $W=(23I-3F)/1448$, every finite Bell experiment with arbitrary joint POVMs is local through **119 copies in Lean** and **1,026 copies on paper**. The state is entangled. No argument here establishes locality at every length or exhibits a Bell violation.

## All-copy and spin branch review

The base for this review was [main after #7 and #8](https://github.com/bodier123/loc-infinity/tree/b74a426d5f036de969a073e69fd979979aae15fc). There were three published research branches and no open pull requests. None changed the [five questions](checks/judge/Challenge.lean), their [pinned dependencies](checks/judge/project.tree) or the [Comparator workflow](.github/workflows/comparator.yml).

| Reviewed head | Disposition |
| --- | --- |
| [`research/all-copy-locality`](https://github.com/bodier123/loc-infinity/tree/a2087f701ad650ffd95620cfac595dcdd1b4ea29) | All 21 Lean files are identical in the spin branch. The spin branch carries that history once, including the signed-response obstruction and the proof of `scale`. |
| [`research/scale-precheck`](https://github.com/bodier123/loc-infinity/tree/8f2e27f451b99cd57ede203a58138e5335237bb7) | The only additional change is a temporary Makefile target. Its check now runs in [the standard all-copy client](checks/AllN.lean). The separate recipe rewrote a copy of that client and left a second Lake configuration behind. |
| [`research/spin-tilt`](https://github.com/bodier123/loc-infinity/tree/bdb7ba03af56bbf4878a86c0751e8577671a39a4) | Includes the first branch, [one-sided exclusion](EXCLUSION.md), the spin proofs, exact checks, numerical searches and the [research log](RESEARCH.md). The local `research/one-sided-exclusion` patch is already present as [`ec92942`](https://github.com/bodier123/loc-infinity/commit/ec9294228ed8cd9ceb3e844999d482f80c08d109). |

**Lean and Comparator.** [`AllCopies.scale`](Solution.lean) passed the [trusted run](https://github.com/bodier123/loc-infinity/actions/runs/51882542479/job/160405081595) at `a2087f7`. For each fixed $C\ge0$, [`Triad.eventually_local`](Solution/Bell.lean) gives unrestricted locality at $t=C/n$ for every sufficiently large $n$. The starting length depends on $C$. The other four gates and N12 remain open.

**Different conclusions for the same table.** [Lean](Solution/SpinSeparation.lean) proves that for $1/\sqrt{15}<t\le1/3$ the finite sign experiments are Bell local at every length, while their moments eventually exclude every mixture of honest product responses. A Bell strategy can answer a setting without measuring a hidden quantum state. The [paper bound](LIMIT.md) on the latter approach improves on [GHZ](HONEST.md) using different measurements. Neither obstruction reaches the fixed candidate $t=21/100$.

**Exact checks and numerical diagnostics.** The [rational replay](scripts/spin_replay.py) verifies 184 components for Pauli stabilizer bases through four registers at $1/3$. The [continuous-sphere argument](HONEST.md#certificate-at-one-third-for-the-whole-stabilizer-scan) is on paper. The apparent $0.326$ crossing outside that family was a sampling artifact. [Fresh signs and a held-out retest](HONEST.md#search-outside-stabilizer-bases) removed it. No general four-register conclusion follows from either result.

**Build coverage.** [#9](https://github.com/bodier123/loc-infinity/pull/9) extends `make build` to every `Solution` module, even helpers outside the root import graph. [Audit.lean](Audit.lean) checks reachability and transitive axioms. [Replay.lean](checks/Replay.lean) reads the private proof bodies, including the research independent of `scale`. The [earlier verification counts](#verification-on-the-reviewed-heads) below describe the pre-research trees.

## Pull request review

**Correction required in the inputs.** A claim labeled open in four branches has a [counterexample](#the-all-order-counterexample). The corrected [paper](paper/Alignment.tex) and [Lean proof](Merge/MaskLimit.lean) retain the order cutoff.

The starting point was [main at 6a458c6](https://github.com/bodier123/loc-infinity/tree/6a458c650b7f5c238568d090f62152c78b454c47), with 30 copies in Lean and the corrected 1,026-copy paper bound. The five inputs share that history. Each row records the contribution beyond its own base.

| Reviewed head | What survives review | Boundary |
| --- | --- | --- |
| [#2](https://github.com/bodier123/loc-infinity/pull/2) · [f0bced7](https://github.com/bodier123/loc-infinity/tree/f0bced7f0647112e211aca0c7348e787fbf9218c) | **Lean** subset inequalities and a conditional transfer to the local polytope. **Paper** phase comparison, amplification, two controls and the polynomial price formula. | Physical menus need the two comparisons proved in #3. The price involves an unknown endpoint. |
| [#3](https://github.com/bodier123/loc-infinity/pull/3) · [c97a59a](https://github.com/bodier123/loc-infinity/tree/c97a59a1c72c9856a12a9d9d0e3a4ddea7a4d380) | **Lean** closes those hypotheses, giving locality through 50, a shared high-order law around the reference, the conditional 2% step bound, and the fixed-sector result. | One critical pair with separable spectators suffices. The proof never assumes that arbitrary tensor products of local states stay local. |
| [#4](https://github.com/bodier123/loc-infinity/pull/4) · [48688e3](https://github.com/bodier123/loc-infinity/tree/48688e320d3ceae6a48fa317d0773cd075447eb6) | **Lean** 4.37.1 port of the 30-copy tree. All 961 source-level public theorems from main resolved with matching normalized printed types in a separate client. | This comparison covers the stand-alone port. The QuantumLib port changes the interface. |
| [#5](https://github.com/bodier123/loc-infinity/pull/5) · [0dfb36f](https://github.com/bodier123/loc-infinity/tree/0dfb36fa9d8e917925b88ef62561b14a0bc5bf6f) | **Lean** arbitrary joint POVMs through 119, a uniform relative gap, and one starting law at $W$ before choosing high-order signs. | The two-site recurrence loses its positive lower bound at 120. This leaves the physical question undecided there by that method. |
| [#6](https://github.com/bodier123/loc-infinity/pull/6) · [abdc348](https://github.com/bodier123/loc-infinity/tree/abdc348e8d6f601377999c6ba897eb16116c32fc) | **Lean** exact all-copy criteria for strength schedules, dilution and closure, an inverse-length example, a scalar obstruction and a reduction for unequal dimensions. | The [criteria](#what-would-settle-the-all-copy-problem) are proved. No solution is supplied. Comparator reports separately. |

### The all-order counterexample

**Wrong in the submitted text.** [The last sentence of §3 in #2](https://github.com/bodier123/loc-infinity/blob/f0bced7f0647112e211aca0c7348e787fbf9218c/paper/Alignment.tex#L230-L241), carried into #3, #5 and #6, describes including the lower orders in (6) as open. The unrestricted extension is false. The high-order theorem in [Shared](Merge/Shared.lean) keeps the hypotheses $m\ge1$ and $n\le50m$.

**Lean.** [MaskLimit](Merge/MaskLimit.lean) uses the coordinate POVM in both labs with one setting each. Let $E$ be the event that both labs return the all-zero word. On one site it has reference probability $1/72$ and actual probability $5/362$. The change relative to the reference is $-1/181$. Now include every nonempty subset $S$ and choose $\xi_S=-(-1)^{|S|}$. Relative to the reference event probability, the signed array has entry

$$
\frac{P_\xi(E)}{P_0(E)}
=1-\sum_{j=1}^n\binom nj 181^{-j}
=2-(182/181)^n .
$$

* From **74** copies the ratio is below $1/2$. A pointwise lower bound $q(t)\ge p(t)/2$ on complete tables would survive summing over $E$. This fails even for one sign pattern. Doubling the signs already gives a negative entry at 74.
* From **126** copies the unit-sign expression itself is negative. The [independent calculation](scripts/check_alignment.py) sums the rational terms directly, including the two preceding lengths.
* The physical experiment on $W$ uses **all positive signs**. Its event ratio is $(180/181)^n$. This counterexample rules out the proposed extension and leaves the locality bounds intact. These two thresholds refer to this event and choice of signs only.

### How the proofs fit together

* **Lean.** [Compatibility](Merge/Compatibility.lean) proves the equivalence of the full all-powers statement with the original matrix statement, in both directions for every density matrix. This checks the order of tensor indices, the $(x,a,y,b)$ convention, zero effects, the single hull over complete tables and the product-state hull in the conjecture. It also equates Physlib and QuantumLib measurement probabilities and separability definitions. [The 119-copy theorem](Merge/Pairs/Locality.lean) gives the actual weights for raw effects. The law may depend on the menus and length, and must work for every setting and outcome within them.
* **Lean.** [The paired comparison](#paired-comparison) transfers the [alignment](#alignment) estimate from the reference to $W$ through 119. It preserves the order of quantifiers for the common law. The 30-copy construction supplies a one-sided response for [fresh blocks](Merge/Sphere/Fresh.lean). Larger unrestricted Bell bounds alone do not justify using larger blocks in that protocol.
* **Lean.** The proof of (9) uses the fixed-sector result at $t=2/47$. [The general bound](Merge/SectorGain.lean) now works for **any** fixed coordinate partition into sectors of size at most six, with the same partition on each site. The $6+2$ statement is a corollary. Nonnegative aggregate orders and the lower order cutoff are still required for the gain bound. **Paper.** The adaptive projection argument is in [§§11–12](paper/Alignment.tex).
* **Paper.** In [§10](paper/Alignment.tex) the limiting classical ceiling for $p(z)$ on $W_{z/181}$ equals $\max_{[-181,z_*]}p$. The proof treats fabricated answer strings and detects both ends of the line. **Open.** It does not determine $z_*$. The original question is exactly $z_*\ge1$.

### What would settle the all-copy problem?

**Lean.** [Dilution](Merge/AllN/Dilution.lean) discards copies by tensoring the effects with identities. To weaken a parameter, expand the tensor power of a convex mixture site by site. In each term use the given joint model on the retained sites and absorb the separable zero-parameter state on the others. This justifies both monotonicities without tensoring two arbitrary local models.

**Lean.** [Safety](Merge/AllN/Safety.lean) uses the angle $\theta(t)=\arctan(\sqrt{63}\,t/(8+t))$ and strength $s=\theta(t)/\theta(1/181)$. On $0\le t\le1$ the angle is strictly increasing and $t/4\le\theta(t)\le t$. For any **fixed** length and finite menus the Born table depends continuously on $t$ and the local polytope is closed. Intersect over menus and use compactness of the physical interval. For any schedule certified at every positive length, approach its limsup on a subsequence and discard down to each fixed length before taking limits. This gives a single strength at all lengths. The local weights may depend on the menus.

| Status | Condition | Conclusion |
| --- | --- | --- |
| Lean | $n s(n)$ unbounded on a certified schedule | Equivalent, over schedules, to arbitrarily large $nt$ with a physical local model at length $n$. As a scalar rate, unbounded total strength allows a zero limsup. |
| Lean | $\limsup s(n)>0$ on a certified schedule | Equivalent, over schedules, to all-power locality for some fixed entangled Werner state in this family. This would refute `LocEqSep8`. |
| Lean | $\limsup s(n)\ge1$ on a certified schedule | Equivalent, over schedules, to all-power locality of $W$ itself. A schedule can approach one from below. |
| Open | Produce a certificate with positive limsup, or directly prove $\neg\mathrm{LocEqSep8}$ | A direct refutation can use any state in the dimension-eight conjecture. |

**Lean, combining #5 and #6.** [`cofinal_below_iff`](Merge/AllN/Criteria.lean) avoids schedules entirely. It suffices that for each fixed $0<t<1/181$ and each $m\ge120$ some $n\ge m$ works at that $t$. The successful lengths may depend on $t$. Use #5 through 119, discard to $m$ above that, then use closedness at $1/181$. Conversely, locality of $W$ implies this criterion by dilution. **Open.** There is no proof here of the required cofinal sets.

**Lean, two negative controls.** The [scalar continuation](Merge/AllN/Rate.lean) can follow any finite record satisfying the stated speed inequalities and a nonnegative last value by keeping $n s(n)$ constant thereafter. It makes no physical assertion about this continuation. The [physical control](Merge/AllN/Baseline.lean) really does prove locality for all positive $n$ at $t=50/(181n)$ by summing the absolute subset bounds. The product $nt$ stays constant. This particular certificate fails even the scaling test.

**Lean, finite dimensions.** [Dimensions](Merge/AllN/Dimensions.lean) allows different finite local spaces. On the original pair, `localPowersOn` reduces to `localPowers` by definition. A counterexample in dimension eight refutes the universal equivalence. A counterexample in some other pair of dimensions need not involve $W$. The $9\times17$ example assumes all-power locality and entanglement. It supplies neither hypothesis.

**Lean, direction of failure.** [Counterexample](Merge/AllN/Counterexample.lean) proves that every tensor power of a separable state is separable across the labs. Consequently the two direct refutations are equivalent to existence of one entangled state local at every length in the corresponding dimensions. The proof of existence is classical.

**Judge soundness.** The [proof](paper/judge.tex) separates the five exact mathematical statements from the conditional guarantee of a run. `make judge-proof` reads the compiled [challenge](checks/judge/Challenge.lean) types using `type_of%`. Its [audit client](checks/judge/Soundness.lean) checks the resulting theorems for extra axioms. The challenge placeholders stay outside `Goal`. [Traversal](checks/judge/Traversal.lean) proves that each completed walk inspects precisely the reachable names. Lean proves the verdict for this model. The correspondence to the pinned source is argued in the note. Faithful execution, isolation, interpretation of the exports and soundness of at least one accepting kernel remain assumptions.

**Separate checks.** [Comparator](.github/workflows/comparator.yml) runs the proof audit against the [pinned project](checks/judge/project.tree) before staging the submission. It requires both kernels to accept. The regression suite, the local precheck and the PR controls never certify a research result. Only a successful default-branch submission run for the selected gate counts.

**Verifier environment.** The hosted runner reported Landlock ABI 8. Its default rules do not cover pathname Unix sockets or UDP. The [launcher](checks/judge/verify.sh) keeps the separate Unix socket restriction and extends it to IPv4 and IPv6. A probe must fail to create both stream and datagram sockets in all three families under the same systemd properties used for Comparator. Dependency fetching happens outside that guarded command.

### Failed inferences and version choice

**Lean.** The original pooling premise fails by 76 while unrestricted locality still holds there. At 105 a negative scalar example passes both older block tests and violates the new two-site comparison. At 120 a lower bound becomes negative. None of these is a counterexample to locality. [Section 6](#6-dead-ends-and-remaining-premises) records the other unsuccessful routes. The [rounding error](#a-reproducible-rounding-counterexample) in the original submission was repaired before these five PRs.

**Paper.** Classical values cannot in general be multiplied across repetitions. The [exact check](scripts/check_alignment.py) includes a deterministic two-round CHSH strategy with success $10/16>9/16$. The proof samples coordinates after complete replies and bounds the conditioning cost. The 1,026-copy Haar estimate remains a separate analytic obligation despite the formal proof of the one-direction Haar inequality in #3.

**Build.** The combined tree uses the pinned Lean 4.33.0, Mathlib, Physlib and QuantumLib revisions from #3. Trying the pinned QuantumLib source on 4.37.1 failed in `QuantumLib/Core/ForMathlib/Matrix.lean`. Further incompatibilities included `DensityOp.ofMat` and `MState.ext`. The exact 4.37.1 tree is retained at the commit linked above. This tree uses its Gram factorization lemma, public module conventions, stricter declaration audit and replay comparisons together with #3's single pass over private project files. There is one dependency manifest and one proof tree.

### Verification on the reviewed heads

The numbers below count distinct theorem names in the second kernel pass. Each replay starts from external imports. The last column counts names resolved in the papers by that revision's audit. It does not measure how much of the surrounding argument is formalized.

| Tree | Lean | Modules | Safe declarations | Theorems | Unsafe or partial excluded | Paper references |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| #2 | 4.20.0 | 158 | 3,957 | 2,710 | 1,330 | 89 |
| #3 | 4.33.0 | 182 | 4,548 | 3,175 | 6 | 89 |
| #4 | 4.37.1 | 157 | 4,135 | 2,836 | 7 | 89 |
| #5 | 4.33.0 | 188 | 4,721 | 3,313 | 7 | 105 |
| #6 | 4.33.0 | 188 | 4,684 | 3,261 | 6 | 89 |
| Combined | 4.33.0 | 197 | 4,887 | 3,423 | 7 | 122 |

In #2, 133 of the excluded entries were compiler-generated unsafe axioms. The other replays excluded no unsafe axioms. The only transitive axioms in the audited results were `propext`, `Classical.choice` and `Quot.sound`. In #3 the audit counted 3,186 entries, including 11 duplicate generated theorems. In #6 the audit counted 3,272 entries, including 11 duplicates. The reconciled replay checked 15 duplicate entries for equality and compared the restored types and universe parameters. On disposable fixtures the checks rejected a new axiom, admitted proofs in a private theorem and a definition, and conflicting definitions under the same name.

Each proof tree passed the local Lean build, the axiom audit and kernel replay. The combined tree passed `make full`, including both meshes of the 721, 725 and 1,026 calculations. The seven TeX notes built with no unresolved references. Regeneration reproduced `Werner/Tail.lean` byte for byte. A separate client checked the raw joint Born table. A comparison of printed types preserved all 3,138 distinct public names from #5. Of 3,137 from #6, 3,134 matched, including every new all-copy declaration. The three changes in [Goal](Goal.lean) strengthen prior results. `pair_failure_with_locality` now goes to 119 instead of 30, `from_120_iff` replaces `from_fifty_one_iff`, and `violation_iff` raises the first possible failure from 51 to 120. A separate Lean client derived all three old statements from this tree. The kernel checked the proof bodies separately.

The [all-copy checker](checks/AllN.lean) rejected the 119-copy theorem and the inverse-length locality theorem when submitted as proofs for W at every length. It also rejected a conditional proof, an admitted proof, an unsafe declaration, an extra axiom and the equivalence theorems themselves. The [submission loader](checks/judge/stage.py) staged nested modules from an exact Git commit in isolation. It rejected a missing entry file, abbreviated revision, non-commit object, conflicting destination, symbolic link and compiled input. This tested source selection only. No unconditional all-copy solution was submitted in that review. The later [accepted rate result](#all-copy-and-spin-branch-review) allows the state to vary.

For the **stand-alone #4 port**, the additional `lake check --paranoid` run reported acceptance by Lean paranoid, lean4lean, nanoda, con-leche, con-ron and the default Lean kernel. The independent checkers have different export and axiom handling. These results apply only to that port.

## 1. Original submissions

These are the three trees from the earlier review in [PR #1](https://github.com/bodier123/loc-infinity/pull/1). The remaining numbered sections document that review, including its original toolchain and arithmetic defect. The later [paired comparison](#paired-comparison) and [alignment](#alignment) sections give the new proof details.

| Snapshot | Results before reconciliation |
| --- | --- |
| [main · a8e863e](https://github.com/bodier123/loc-infinity/tree/a8e863e9651e3a4d0b1f39a62526702e6a4583b1) | **Lean** entanglement, Bell locality through 5, a failed pair at 27 and a third outcome covering that pair. Conditional schedules, games and reductions. |
| [audit/pooled-and-locality · 9ff9910](https://github.com/bodier123/loc-infinity/tree/9ff991047022771da4ac326236f7bc89f43b5322) | **Lean** through 29 via a second law, pairs through 14 on the original law, affine third scores, a binary pooled failure from 4,911,135 with a positive simulation, padding, premise audits and a finite-frame obstruction. |
| [codex/werner-pooling-and-haar · d0e9a01](https://github.com/bodier123/loc-infinity/tree/d0e9a01e119764de40ac3f0be4b39ad5d4b97ed2) | **Lean** pairs through 14, pooling through 15, exact crossing at 76 for a recorded joint measurement, positive replacement. **Paper** Haar through 1,024, product counterexample at 28,000, finite iid growth rate and correlated obstruction. |

The final ZIP reproduces the audit branch and the checkpoint ZIP reproduces the Haar branch. The final archive's checksums passed, its bundle pointed to `9ff9910`, and applying its patch to the baseline yielded that same Git tree. Both nested Lean overlays passed their own verifiers against the unchanged baseline, checking 96 hashes including `Goal.lean`. The checkpoint sources matched `d0e9a01`. The text extracted from the rebuilt notes matched the separate nine-page audit PDF and all four checkpoint PDFs. The receipts and duplicate exports document the provenance of those same results.

<details>
<summary>Input fingerprints (SHA-256)</summary>

| File | Digest |
| --- | --- |
| LocInfinity-audit.pdf | `8d94d0f8d50dc6ab9b43a7910e7a6504aca1016710cbf39fa0059cba28e6c2b7` |
| LocInfinity-FINAL.zip | `a2bf7c8b936a863d386004385d90a71730b2b33b34804e16c6890a9e7dc9261c` |
| loc-infinity-checkpoint-2.zip | `9ccaa788f2904d7c826758fc6ab24c24aaa6527eb1a30c96c9abd49b0ed6f2a7` |

</details>

The review followed the definitions, proof terms, TeX arguments and executable checks. The outside archives cited in the old reports, including the v3 NPT 550-minor calculation and the original sparse-game package, were not supplied as independent inputs. Their results do not enter the conclusions here. The external references in [the guide](paper/main.tex) provide context. In particular a theorem implying a many-copy violation from distillability cannot be reversed to deduce locality from undistillability.

## 2. Exactly what is being decided

**Lean.** [State](Merge/State.lean) gives density and $\operatorname{Tr}(FW)=-1/181$. Products of density matrices have nonnegative swap expectation, so the state is outside their convex hull. [Quantum](Werner/Quantum.lean) and [Bell](Werner/Bell.lean) use the Born table of complete POVMs and the convex hull of deterministic response tables. Each side receives its whole question and returns one answer. Arbitrary finite settings and outcomes are allowed, including joint measurements across copies. There is no filtering, discarded outcome or communication in this test.

**Lean.** [Padding](Merge/Padding.lean) proves the downward implications by tensoring with an identity. [Goal](Goal.lean) then gives `cofinal_iff` and `violation_iff`. Any unbounded sequence of local lengths suffices. If a violation exists there is a first bad length and every subsequent length is bad.

The original [definition](https://github.com/bodier123/loc-infinity/blob/a8e863e9651e3a4d0b1f39a62526702e6a4583b1/Goal.lean#L20-L77) survives. Its fixed signed response $p_i$ is linear in the effect, and $r_i$ is a linear test of Bob's hidden product projector. The logical direction is

$$
\mathrm{PairSafe}(n)\ \Longrightarrow\ \mathrm{Pooled}(n)\
\Longrightarrow\ \text{one positive row per Alice POVM on that prior}\
\Longrightarrow\ \mathrm{AllMeasurementsLocal}(n).
$$

For the middle implication integrate the signed mass $s$ above each score cut. The contribution of the entire ordered sum per unit gap is $2s(1-s)\le 2(1-s)$, even for signed $s$. The resulting score bound for **every** list gives a simultaneous row by [separation](Merge/Rows.lean). The [matching argument](Merge/Matching.lean) turns any score list into one Bob POVM by centering its Hermitian parts and scaling around the uniform POVM. This preserves the sign of the sum. A negative sum still gives no lower bound exceeding the classical value of a Bell game.

Keep the priors separate.

| Law | Alice kernel and purpose |
| --- | --- |
| [Lending](Merge/PhaseLaw.lean) | Flat phases with mass $160/181$ and coordinate draws with mass $21/181$. On flat draws a signed combination of two rays gives the phase test. All original `PairSafe` and `Pooled` claims refer here. |
| [Sphere](Merge/Sphere.lean) | $(182P(-v)-P(v))/181$ on an embedded qubit, Bob using $P(v)$. A different finite proof of the same Born table. |
| [Six](Merge/Design.lean) and [Haar](paper/haar.tex) | $(26I-27Q)/181$ on a discrete two-design or independent Haar rays. They have the same required design moments. Absolute-value estimates need more than those moments. |

## 3. Where the finite proofs meet

### Bounds on the original law

**Lean.** Both submissions exploit the same two changes at a site. This tree uses one [joint count](Merge/JointCharges.lean), the [twelve-point proof](Merge/TwelvePool.lean) and a [shared quadratic test](Merge/Quadratic.lean). A quarter turn permutes the independent fourth-root noise, interleaving two hexagons. Charging both changes at once gives $322N_-\le23nP_+$, enough through 14. The key extra step for 15 is a refund that becomes nonnegative **after summing all outcomes of a normalized POVM** ([RowWave](Merge/RowWave.lean), [RowCharges](Merge/RowCharges.lean)). Using that refund on an isolated pair would change the proof. [The independent check](scripts/check_angular.py) retains the other branch's 66 Schur tests and checks both sets of prices directly.

**Lean.** The two-word probe has three distinct thresholds. Conditioning on one cut and noise choice first produces a negative pair at 12. The [full-prior pair](Merge/PairBarrier.lean) is negative exactly from 27 for this example. The [complete three-outcome sum](Merge/AffineThird.lean) has nonnegative mean for every constant real $t$ in $r_*=(1-t)r_++t r_-$. Its mean is minimal exactly on $[0,1]$. A half-turn removes the odd part in the mean. Both extreme signs occur on positive-mass atoms, so only $t=1/2$ works pointwise at all lengths. The two pointwise intervals at each length, including the exterior case, are in [§7](paper/main.tex). This resolves the old third-score question.

### Three genuine failures of pooling

* **Lean · 76.** Pair each word with its low-bit mate and record twelve possible phases. [FullPool](Merge/FullPool.lean) includes all cross terms. After removing $8^{-n}(160/181)^n$, the expectation is $5/12+2\sqrt3/9-\frac{11+5\sqrt3}{72}(1623/1600)^n$. It is positive at 75 and strictly negative from 76. The threshold is exact for this family.
* **Paper · 28,000.** [The product note §§1–3](paper/pooling.tex) uses one fixed eight-outcome projective measurement repeated independently, with scores from a product POVM. It bounds the integral of the squared threshold mass by a complex moment, with the needed lower bound certified by rational enclosures for logarithms and phases. [The checker](scripts/check_pooling.py) verifies the signed weights and a squared ratio above 1.001916. This is an explicit upper bound for this restricted task.
* **Lean · 4,911,135.** [Angular](Merge/Angular.lean) uses only a product projector and its complement. The [seven bins](Merge/Angular/Distribution.lean) include the coordinate draws. Tilting by $x$ leaves a centered statistic of variance $19644537/4$. Exactly one zero contributes $-1$ per position, and two zeros kill the first variation. After positive rescaling the first term is at most $\sqrt{19644537 n/4}-n$. Subtracting the square term in the full binary sum preserves strict negativity. [Physical](Merge/Angular/Physical.lean) realizes the scores with a binary Bob measurement. A Haar integral from a different model could not establish this sign.

**Lean · combined result.** The 76-copy example is a recorded mixture of twelve bases. [Concavity](Merge/Concavity.lean) gives an upper bound on the average of the component sums, valid even for signed masses. Hence at every $n\ge76$ one rank-one basis already fails. [Projective](Merge/Projective.lean) lets both parties use that very basis and score one point for an exact match. Bob’s extra diagonal term is constant on the support of the signed row. With the identical recorded POVM on both sides the full sum scales by $1/12$, preserving the exact crossing at 76. The exact first failure of the smaller family is **open**. For the full prior the first failing lengths $j,k$ for pairs and pooling are permanent, with $15\le j\le27$, $16\le k\le76$ and $j\le k$.

**Lean · why this gives no violation.** Averaging the flat off-diagonal multiplier to $-3/20$ [preserves the required moments](Merge/Damped.lean). The associated eight-letter correlation matrix has eigenvalue $-1/20$. The seven-letter matrix has smallest eigenvalue $1/10$. [Completion](Merge/Completion.lean) identifies two letters that never meet in a nonzero entry at a site and uses the positive seven-letter Gram matrix. The omitted pair can vary with site and positive summand. The common formula still normalizes across the POVM. This includes the probe, the recorded wheel, its bases and the binary obstruction. Arbitrarily many allowed Alice settings work against unrestricted joint Bob measurements, for all lengths.

### From 29 to 30

**Lean.** The submitted 24-point argument checked the orbit of $(23,10,10)/27$. Its [original proof](https://github.com/bodier123/loc-infinity/tree/9ff991047022771da4ac326236f7bc89f43b5322/Merge/Sphere) builds. We keep its full triple regression and use the stronger orbit of $(45,80,156)/181$ in the live proof. [Moments](Merge/Sphere/Site.lean) give the same $W$. Independent signs and coordinate permutations give 48 points. [Reduction to planes](Merge/Sphere/Signs.lean) and [integer pivots](Merge/Sphere/Certificates.lean) yield $5U\le31T$ and $T\le2U$ for the sum $U$ of two flips of a table entry $T$.

[The distance count](Merge/Sphere/Budget.lean) uses the reverse comparison at distance one. The smallest slack from the alternating coefficient is $29/11375>1/400$. [The resulting pair bound](Merge/Sphere.lean) dominates $1/400$ of the absolute integral. The [repair](Merge/Repair.lean) used for the other schedules then gives a simultaneous positive row retaining $2/401$ of the normalized positive part. In particular $27\le n\le30$ exhibits the failure of the old pair test together with actual unrestricted locality.

**Lean.** [Fresh protocols](Merge/Fresh.lean) start from physical POVMs. Each choice of up to 30 unused sites may depend on earlier answers. [The proof](Merge/Sphere/Fresh.lean) contracts a joint Bob test on either subset, bounds the score of the current block first, then uses induction on the continuation. Reversing this order would multiply an inequality by signed entries. This covers any total length with classical memory. General quantum memory across blocks remains **open**.

## 4. The numerical defect and the paper boundary

### A reproducible rounding counterexample

**Wrong in the submitted fine run.** The [original bounds file](https://github.com/bodier123/loc-infinity/blob/d0e9a01e119764de40ac3f0be4b39ad5d4b97ed2/checks/haar/bounds.py#L88-L96) takes a floor at fixed precision before taking the square root. Adding one unit afterward did not give the claimed upper endpoint for $\ell=3/\sqrt7$. The failing calculation needs no floating point.

```python
from math import isqrt
Q = 10**28
upper = isqrt((9*Q//7)*Q) + 1
assert upper == 11338934190276816816435496087
assert 7*upper**2 - 9*Q**2 == -4032414624099216219453819017
```

The negative sign puts the alleged upper endpoint **below** the true value. It is used in a denominator of the lower bound for the negative mean and in the upper tail calculation. This breaks the claimed enclosure even though that run printed positive slack. The same test passes at $10^{23}$ and at the older $10^{21},10^{27}$ scales.

**Repair.** [bounds.py](checks/haar/bounds.py) uses `j = isqrt(9*Q**2//7)` and checks $7j^2\le9Q^2<7(j+1)^2$ directly. [The 725 extension](checks/extend_725.py) checks the older pinned implementation at both of its actual scales. The new Haar checker also stops on an invalid cost interpolation or a negative upper bound on a variance. With the corrected endpoints both Haar partitions pass, retaining the submitted 1,024 conclusion. The added 19th stage has $(a,b,c,d)=(1350,4300,440000000,0)$, and covers two more updates. Its incoming cap is $0.44$. The outgoing error $0.4509442961\ldots$ exceeds that cap. Reusing this row for a third update would be unjustified.

### What the integer tests actually support

**Paper.** The critical inequality is [haar.tex (4)](paper/haar.tex). Fixing other rays leaves two generally indefinite Hermitian contractions. The comparison needs both signs of the discrepancy and a **single** multiplier for every frozen slice at a stage. After integrating the other rays first, the perpendicular compressions of the original effects are positive. This is where the shorter-length induction applies. Optimizing a different multiplier per slice would spoil that implication.

* Sections 3–8 reduce the absolute-moment minimum to constrained spectra, use the simplex section Hessian and the two negative-eigenvalue cases, and bound weighted perpendicular averages. [scalar.py](checks/haar/scalar.py) checks the resulting univariate polynomials and constants. The stationarity, concavity and operator arguments are human proofs.
* Sections 9–14 bound the direct comparison and the cost of positive drift. For (14) use upper constants in the whole lower polynomial before testing its derivative. For (15) an enlarged $K$ weakens the bound because it multiplies $-(T-m^2/s^2)\le0$. The value $s^2=1.155$ is exact on both grids. The [triangle check](checks/haar/triangle.py) verifies all three exceptional vertices, the two moment inequalities and all 24 interpolation vertices.
* Sections 15–18 either use the direct bound or check both affine inequalities (21) at the endpoints of the stage. All cases of a split must pass. [moments.py](checks/haar/moments.py) encloses the third-moment branch. The two meshes use different partitions and precisions but share the analytic reduction and implementation.
* Section 19 repairs the row by retaining a fraction $(1-2e)/(1-e)$ of the normalized positive part. The limit is an endpoint of a sufficient calculation. It gives no upper bound on the state's locality range.

**Lean.** [ErrorSchedule](Merge/ErrorSchedule.lean) provides one arithmetic proof for the [725](Merge/Schedule725.lean) and [Haar](Merge/HaarSchedule.lean) rows. It certifies $0.41452<e_{1024}<0.41453$ and $0.45094<e_{1026}<0.45095$. [Haar.local_of_estimates](Merge/Haar.lean) takes the physical comparison (3) as a premise. There is no formal proof of the underlying Haar integration or interval reduction here.

### How the older routes fit together

| Route | What Lean establishes | What supplies the physical input |
| --- | --- | --- |
| 231 | For nonnegative masses in range, [`Chain`](Werner/ChainAudit.lean) is equivalent to $N\le r_nP$. [The target](Werner/Targets.lean) needs `WeightedPairs`. | **Paper** [weighted.tex §§1–5](paper/weighted.tex) derives the bound with any absolute degree-two weight separately per site. Taking the other signed response times the matrix test gives the needed weight. The length-zero case is scalar. |
| 721 and 725 | The formal schedule uses the revised 725 fees. For $1\le n\le725$, [`Replay`](Merge/ReplayAudit.lean) is equivalent to $(1-2e_n)B\le G$. The type permits singleton constant slices. | **Paper** the new Haar comparison is strictly stronger at every positive length through 725. [`Haar.to_finiteInput`](Merge/Haar.lean) proves the transfer in Lean. This route avoids reliance on a missing older analytic manuscript. |
| Finite designs | [HeavyAtom](Merge/HeavyAtom.lean) rules out whole classes of small designs for these exact first-step estimates. | **Paper** [weighted.tex §10](paper/weighted.tex) mixes finitely many rotations of an exact two-design. Compactness and strict slack transfer the estimates uniformly over normalized tests at finitely many lengths. The resulting support size is unspecified. |
| Crossed partitions | [Combination](Werner/Combine.lean), [grouping](Merge/Grouped.lean) and [replacement](Merge/Neighbours.lean) prove the scalar and conditional steps. | **Paper** [weighted.tex §§6–9](paper/weighted.tex) verifies their integral hypotheses. An effect may be a finite sum of products of positive matrices with different partitions. An arbitrary joint effect need not have that form. |

For the last row, the original size-two reserve permits 4,200,016,404 sites. Replacing all factors touching one chosen block costs at most $1.07$ per replaced site. Replacing only the intersections could leave indefinite contractions. The uniform price gives **9,355,792,691** sites for factors of size at most two. A shared block of up to **1,026** can coexist with **2,836,701,603** more such sites by exact rational calculation. At 2.8 billion additional sites the proof retains at least $1/500$ of the clipped row. Both estimates use a common prior across settings. The paper also allows fresh blocks of size 1,026 at any total length with classical feed-forward.

## 5. What the general obstructions show

**Lean.** [FiniteObstruction](Merge/FiniteObstruction.lean) gives eventual binary failure of the analogous raw pooling criterion for a fixed finite, positive-weight, iid design with kernel $(26I-27Q)/181$. Adding a small identity component to the projector isolates the negative mass at zero of a nonnegative score. The binary first-variation argument then applies. `Copies` requires the full product law. The mixed-moment identity in `Frame.product` alone is weaker.

**Paper.** [Pooling with product measurements §§4–8](paper/pooling.tex) identifies the exponential rate for a fixed repeated measurement. With $C(q)=\mathbb E[pp^T\mid Q=q]$, it is the mean of $\max_{U\succeq0,\, U_{ii}=1}\operatorname{Tr}(CU)$. All-length pooling for that measurement is equivalent to $\operatorname{diag}(C\mathbf1)\succeq C$ almost surely. The upper bound uses the tensor product of dominating diagonals. For the lower bound round a Gram matrix to signs. The original logarithm argument works on finite support. The shared polynomial-phase estimate in [the correlated note §4](paper/correlated.tex) extends the result to any square-integrable iid law. Approximate on a **fixed** block with the measure weighted by the square of the absolute row mass, then take the number of blocks to infinity. Approximating inside a growing signed product without that control would be unsafe.

**Paper.** [Pooling with correlated hidden states](paper/correlated.tex) permits the law to change with length and allows a joint Bob density matrix. Alice still uses a trace-one Hermitian $K$ with $p_i=\operatorname{Tr}(M_iK)$, and the law must reproduce the state as $\mathbb E[K\otimes Q]$. For entangled states one recorded finite measurement repeated sufficiently often defeats every such representation. The proof uses the following points.

1. A strictly separating witness gives a spanning recorded mixture of bases and bounded polynomial weights with exponentially growing signed product.
2. Comparing a single label with all others forces a second moment bound. Conditioning on extra Bob sites preserves pooling by homogeneity. An informationally complete measurement, entropy averaging and compactness yield product hidden Bob states on any fixed retained length.
3. Thresholds control legal linear phases. Newton identities and an absolutely summable Fourier expansion bound the witness product by a polynomial under pooling. This contradicts the exponential growth.
4. With product Bob states the argument gives an exponential lower bound even when pooling fails. In general, at some finite length one **finite list** of Bob POVMs detects failure with a uniform negative margin, by compactness after testing deterministic answers. At longer lengths use agreement on the retained prefix. No explicit universal length or margin is obtained.

The converse uses a separable decomposition. Thus this linear pooling route characterizes separability at unbounded lengths. Ordinary local responses can depend on the whole POVM and need not respect linear relations among different effects at each hidden draw. **Open.** Neither the correlated argument nor the particular finite tests settle all-length Bell locality.

## 6. Dead ends and remaining premises

| Status | Attempt | Why it stops |
| --- | --- | --- |
| Lean | [`via_pooling`](Goal.lean) | A valid implication with a refuted premise. `pooling_route_fails` disproves the premise already at 76. The old `FromSix` instead asks for actual locality at every remaining length. |
| Lean | A negative seed, fixed-cut average or isolated pair | The quantifiers require the complete ordered expectation on the full prior. At 27 the negative pair coexists with a compensating third outcome and unrestricted locality. |
| Lean | [Scalar flip estimates](Merge/PhaseLimit.lean) | Abstract negative tables already obey the respective comparison bounds at 6, 12, 15 and 16. The extremal table pays the higher price on opposite signs. A physical realization has additional constraints. |
| Lean and paper | [Sphere constants alone](Merge/Sphere/Limit.lean) | A table satisfies both comparisons and even a forward constant of 6.18 at 31 yet has negative sum. An actual affine slice needs more than 6.19 by [exact arithmetic](scripts/check_sphere.py). A stronger argument must use more structure. |
| Lean | [Nine unbiased bases](Merge/NineBases.lean) | The specified uniform 72-ray model fails `Exact` for the given measurement since $1/9-20/181=1/1629$. [Six.one_copy](Merge/OneCopy.lean) succeeds on a different prior. |
| Lean | [Small two-designs](Merge/HeavyAtom.lean) | At an atom of mass $m$, choose its projector and complement. With $s=20/1448$, Jensen forces $(1-2e)m\,364/181^2\le2e\,s(1-8s)$. This excludes up to 5,950,000,000, 9,720,000,000 and 22,380,000,000 discrete seeds for the three first-step estimates respectively. Even `Six.frame` has an exact row while failing the scheduled premises. |
| Lean | [Fixed reserve](Werner/ScheduleLimit.lean) | The specified rules reach exactly 231. Even the limiting reserve forces a rate above $1/3$ at 232. The 230-step [joint script](scripts/verify_werner_joint.py) is older. The separate [319 and 1,343 obstructions](Werner/Obstruction.lean) assume their own rank-one recurrences. None bounds actual locality from above. |
| Lean | [Diagonal](Werner/Diagonal.lean) and [adaptive](Werner/Adaptive.lean) | The first restricts Alice to the computational basis. The abstract adaptive theorem needs a valid score tree. The fresh-block theorem constructs one for a specified class. |
| Lean and open | [Exact rows](Merge/Rows.lean), [majority](Merge/Majority.lean), [current](Merge/Current.lean) | Majority supplies exact rows, with a converse under sampling. The [one-copy reduction](Merge/FromTwo.lean) and affinity estimates do not construct the required common frame, repeated evidence or `LateInput` at all lengths. |
| Lean and open | [Amplification and sparse games](Werner/Targets.lean) | The amplification bridge and the corresponding upper cost or sparse bound remain premises. A positive linear fee fails sublinearity. A bad signed test does not supply a game advantage against joint deterministic strategies. |
| Lean and open | [Swap route](Werner/SwapAudit.lean) | For nonnegative decreasing weights and the stated rates, `Trials` reduces to a scalar price bound, with an extra condition at zero total. Singleton data witness the converse. `ApproxGame` and `ApproxSequence` similarly reduce to scalar floors for $d>0$. A physical `SwapCover` and the required bounds remain. The 59-million-pair and million-site menu checks are [arithmetic](scripts/verify_werner_swap.py). |
| Lean and open | [Abstract dichotomy](Dichotomy/Conclusion.lean) | Separation, composition, branching, diagonal and spectral hypotheses on the law and game are inputs. The product and average controls have restricted hypotheses. No branch of this dichotomy proves the unrestricted target here. |
| Lean and open | [Parameter conversion](Merge/Parameters.lean) | The scalar conversion $3/23\mapsto1/181$ and interval bounds do not prove realignment or a transfer between dimensions. |

## 7. Verification record

**Historical rebuild.** Lean 4.20.0, mathlib `c211948581bde9846a99e32d97a03f0d5307c31e`. The cache endpoint returned HTTP 403, so the pinned dependencies were built from source. Each input tree had its own project build. All three original `make full` runs completed. The [replay driver](checks/Replay.lean) from the audit branch was also run on the other two builds. The original main's Tectonic download failed, so its note was compiled twice with pdfLaTeX and shell escape disabled. Both branch paper builds succeeded.

| Source | Imported project modules | Theorems | Safe declarations replayed | Unsafe or partial entries excluded | Unsafe axioms among excluded | TeX references |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| main | 92 | 1,514 | 2,357 | 616 | 74 | 15 |
| audit | 131 | 2,163 | 3,208 | 1,165 | 121 | 35 |
| Haar | 111 | 1,838 | 2,779 | 912 | 83 | 44 |
| Reconciled | 157 | 2,657 | 3,890 | 1,324 | 132 | 89 |

[Audit.lean](Audit.lean) checks that the library files are reachable from `Goal`, tests the types of key theorems and follows the axioms of project theorems and safe definitions. Across all four trees the only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. No project axiom or admitted proof entered the results. The reference counts measure name resolution in the formal proof guide. Interpreting those statements and checking the analysis in the other notes require human review.

**Replay.** The second pass ran Lean's kernel over the project's safe declarations, starting with only external imports (39 in the reconciled tree). It checked that the declarations were restored, including comparisons of constructors and recursors. Unsafe and partial entries, including compiler-generated unsafe axioms, are outside that pass. This uses the same Lean kernel as the build.

**Reconciled checks.** `make full` passed, including both partitions of each of the following three calculations. The decimals are for orientation. The checkers use integer enclosures and rational recurrences for acceptance.

| Calculation | Endpoints of the error recurrence |
| --- | --- |
| Original correction | $e_{721}\approx0.4422631265$ |
| Revised fees | $e_{725}\approx0.4489886253$ |
| Corrected Haar | $e_{1024}\approx0.4145283914$ and $e_{1026}\approx0.4509442961$ |

The 19 Haar stages accepted 219,188 boxes at $Q=10^{23}$ and 327,474 at $Q=10^{28}$. The minimum integer slacks in the last stage were 33,574,394,363 and 5,557,697,838,888,190 in the respective units of $1/Q$. The [schedule check](scripts/check_schedules.py) compares the compiled Lean rows with the executable constants and printed tables. The [sphere check](scripts/check_sphere.py) examines all 2,024 and 17,296 triples for the two orbits, then all 496 distance budgets for the new proof.

`make test` also passed with Python site packages disabled. Regeneration reproduced [Tail.lean](Werner/Tail.lean) byte for byte. The expanded one-copy control compared 1,015 joint probabilities with the Born formula, with maximum absolute error $2.5\times10^{-16}$. The other numerical controls passed as well. These are diagnostics. The five notes built twice with `make paper`, without unresolved references. See [the command list](CONTRIBUTING.md#checks) to repeat the checks.

## Paired comparison

**Lean.** [The new proof](paper/pairs.tex) uses the critical one-site model from [Alignment](#alignment) and a separable two-site operator. [Compression](Merge/Ancilla.lean) works with arbitrary local spectator vectors, including zero vectors. Each vector may be entangled across every unused site in its lab. [The twirl](Merge/Pairs/Twirl.lean) uses the same Haar unitary in both labs. The joint operator is still a mixture of products across the labs. This is what allows the [induction over subsets](Merge/Pairs/Propagation.lean) without assuming that Bell locality is closed under tensor products.

For every Bell score and every valid deterministic ceiling, [the gap theorem](Merge/Pairs/Locality.lean) compares the shortfalls for the **same joint measurements** on the actual state and the separable reference $R=(8I-F)/504$. The factor is $g_n/(55\cdot1448^n)>3/400$ for $n\le119$. The proof allows zero reference gap. Combining this with the high-order estimate in [Masked](Merge/Masked.lean) gives signed perturbations around the actual experiment under the same $1\le m$ and $n\le50m$ hypotheses. The fresh-block proof still requires a separate one-sided response.

**Lean.** [A common law around the actual experiment](Merge/Pairs/Shared.lean) follows by subtracting the certified fraction of the reference table and applying separation to the normalized remainder. For $n=0$ the remainder is zero. Adding the same nonnegative residual mass to the two scaled laws from [Shared](Merge/Shared.lean) preserves the pointwise factors $1/2$ and $3/2$. This stronger statement allows $|\xi_S|\le1$. The ordinary locality conclusion allows $|\xi_S|\le2$.

[The theorem statements](Audit.lean) check both QuantumLib locality and the original entrywise Born rule with arbitrary positive semidefinite effects summing to the identity. A single normalized distribution over pairs of complete response tables precedes all settings and outcomes. [Goal](Goal.lean) combines locality with failure of the full pooled sum at every length from 76 to 119.

**Lean, limits of the methods.** [The scalar proof](Werner/SubsetLimit.lean) keeps the first three signed orders together, giving at least $1/500$ of the reference gap in the rescaled sum at 104. At 105 the values $1,229/200,-1,24/25,0,\ldots$ by subset size pass both block tests and give $-11959/23847320$. The new two-site comparison would require $63b_0+81b_2\ge0$, whereas this array gives $-18$. The obstruction therefore applies only to the scalar tests. The [integer recurrence](Merge/Pairs/Arithmetic.lean) first turns negative at 120. [Independent exact checks](scripts/check_pairs.py) expand the powers modulo $x^2+63$ and check the matrix coefficients and the scalar array.

**Open.** A negative lower bound at 120 cannot show a Bell violation. The separate paper proof covers 120 through 1,026. Extending unconditional locality to unbounded lengths would settle the question.

## Alignment

[Paper](paper/Alignment.tex) · [Lean](Werner/Alignment.lean) · [Exact checks](scripts/check_alignment.py)

* **§§2–4.** I checked [Zhang–Chen, Theorem 1, equations 4–10](https://arxiv.org/pdf/2612.03902). The update preserves uniform phase and translates an exponential squared radius. The geometric mixture restores a common marginal. The label-dependent covariance must be computed before size biasing. The appendix gives the calculation, including the normalization and separable spectator sites. The limit can be taken in a fixed finite Bell polytope. Their theorem about steering two pairs does not license tensoring two models.
* **§§7–8.** One fixed noisy control is chosen before the experiment. Disjoint question labels let the two violations use different subgames. Strict inequalities persist locally, exact interpolation need not. On signed inputs the replacement map needs a trace factor. The amplification proof reveals the sampled records, keeps both full strings arbitrary and charges their conditioning cost. Multiplying one-round classical values would be invalid. The checker includes a two-round counterexample.
* **§9.** Positivity only on physical states would leave a hole. The penalty is positive on the full histogram simplex, including fabricated words. The games and polynomial are fixed before the final word length. The degree-$N$ perturbation comes last, with a finite minimum over replies.
* **§10.** The extension to any polynomial needs both ends of the line. Below $-181$, dilute, then transpose Bob's whole POVM in an isotropic violation. An even monomial costs $181^r$ in the limit. The odd price still depends on the unknown endpoint. The twirled formula is exact at fixed feasible length. Convergence of the infimum gives no rate or attainment.

### Lean 4.33

[HaarShift](Merge/HaarShift.lean) proves the contraction inequality (A) from complex area, the two phase completions and normalized Haar integration. [Shift](Merge/Shift.lean) and [Critical](Merge/Critical.lean) turn it into a score bound using one prior across the entire menu. [Endpoint](Merge/Endpoint.lean) states the result for the normalized critical state as QuantumLib Bell locality. This is the Bell implication of Zhang–Chen's first theorem. Their general steering theorem and Gaussian construction are outside this formalization.

[HaarComparison](Merge/HaarComparison.lean) proves the other sign of (5). [Ancilla](Merge/Ancilla.lean) compresses each joint POVM by the sampled spectator rays. Consequently [Masked](Merge/Masked.lean) needs neither a model hypothesis nor a restriction to product measurements. [Shared](Merge/Shared.lean) proves (6) with one law chosen before the signs. [SheetLaw](Merge/SheetLaw.lean) checks the mass, all marginals and both pointwise inequalities. At $m=1$ the constant mask recovers the original state through 50 copies. The independent 1,026-copy comparison in [Haar](Merge/Haar.lean) still has an analytic hypothesis.

[Step](Merge/Step.lean) counts how often a named set survives uniform activation. [StepScore](Merge/StepScore.lean) proves the strict 2% increment bound in (7) for the same joint measurements at two consecutive steps. Only the sums at each order through the step must be nonnegative. The classical ceiling can be any deterministic upper bound, provided its positive gap is reached.

[Sector](Merge/Sector.lean) pulls the six-dimensional orthogonal-ray twirl back to each fixed coordinate sector. At $t=2/47$ the matrix is $(6I-F)/376$. The unmatched diagonal terms are product rays. [SectorScore](Merge/SectorScore.lean) handles all powers, and [SectorGain](Merge/SectorGain.lean) derives (9) for all fixed partitions of this size, including $6+2$, without a safety premise. The adaptive instrument in §11 remains a paper argument.

[Physical](Werner/Physical.lean) gives the old matrix and ensemble characterizations, including zero effects. [SeparableLocal](Werner/SeparableLocal.lean) compares the original cell order with the library polytope. [State](Merge/State.lean) identifies the Born table and the all-powers quantifier. Signed arrays remain necessary for score differences. The amplification and polynomial realization in §§7–10 remain paper proofs.
