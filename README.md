# Can an entangled state stay Bell local at every tensor power?

**[N12](https://openquantumproblems.com/p/N12) is open.** The missing counterexample is one **fixed entangled state** that stays Bell local for every positive number of copies and every finite choice of joint measurements. No such state has been proved to work here.

Each lab chooses a setting from a finite menu and can measure all its copies together. Bell locality means shared randomness can reproduce the whole probability table, with each lab answering only its own setting. The shared law can change with the number of copies and both menus. Within one experiment the same law must cover every setting pair and every outcome, including failure outcomes.

## What is proved

| Evidence | Result | What remains open |
| --- | --- | --- |
| **Lean and trusted judge** | [`AllCopies.scale`](Solution.lean) gives arbitrarily large $nt$ with an $8\times8$ Werner state $W_t$ local at length $n$ for all joint measurements. | The state can change with $n$. |
| **Lean** | For every fixed $C\ge0$, [`Triad.eventually_local`](Solution/Bell.lean) gives this locality at $t=C/n$ for **every sufficiently large** $n$. | The starting length depends on $C$. For each fixed $C$, $C/n$ still tends to zero. |
| **Lean** and **paper**, separately | For the fixed entangled state $W=W_{1/181}$, unrestricted locality holds through **119 copies in Lean** and **1,026 on paper**. [Details below](#the-fixed-werner-state) | No violation is known here. Neither finite bound settles every length. |
| **Lean** | The [$4\times4$ spin state](Solution/SpinQIT.lean) at $t=21/100$ is entangled with positive partial transpose (PPT). [Locality at every length](Solution/SpinBell.lean) holds with unrestricted Bob when Alice's measurements admit a [correlated expansion](SPIN.md#a-finite-correction-for-correlated-perturbations). | Arbitrary joint measurements on Alice remain open. This $t$ is a spin correlation, distinct from the Werner parameter. |

The [trusted Comparator verdict](https://github.com/bodier123/loc-infinity/actions/runs/51882542479/job/160405081595) covers **`scale` only**. A fixed positive $t$ working for all lengths would solve the Werner case. The [judge](checks/judge/Challenge.lean) calls a refutation in dimension $8\times8$ `n12` (`¬ LocEqSep8`) and one in [any finite dimensions](Merge/AllN/Dimensions.lean) `any` (`¬ LocEqSep`). Both remain open.

**Lean theorem.** [An entangled state local at every power exists if and only if some Werner state with negative partial transpose has a hidden-state model at every power](Solution/Steering/Local.lean). The [construction](STEERING.md) may change the state and dimension once. The resulting state is fixed across powers, and each menu gets its own ensemble of product states on the trusted side. This holds even if the original state fails a steering test. The existence question remains open.

**Lean implications.** Any such counterexample would force $X\mapsto\operatorname{Tr}(X)I-pX$ to send every joint positive input to a fully separable output at all powers in all dimensions for a fixed $p>0$. [Failures arbitrarily close to zero](Solution/Marginals/Alternating.lean) would prove `LocEqSep`. [A common decomposition for whole menus](Solution/Marginals/Menus.lean) in one dimension $d$ with $pd>1$ would refute it. The [paper bound from $W$](MAP.md) gives separability across each single-register cut at $p=1/181$. Full separability remains open.

## What the spin tests establish

“Honest Bob” uses the Born rule on a hidden quantum state. A Bell strategy can choose answers for a whole measurement without such a state. This difference matters even for the same observed table.

* **Lean.** For $1/\sqrt{15}<t\le1/3$, [specific finite menus](Solution/SpinSeparation.lean) give Bell-local tables at every length. At every sufficiently large length the same tables rule out mixtures of hidden **product** states on Bob. The proof allows arbitrary correlations among the product labels.
* **Paper.** A [different measurement family](LIMIT.md) breaks the sphere model for every physical $t>0.25478075484$, improving on [GHZ](HONEST.md). The [decimal bound](scripts/spin_limit.py) uses rational inequalities. The [reduction from general hidden quantum states](SPIN.md#can-correlated-hidden-quantum-states-avoid-the-product-prior) is also on paper. These obstructions leave $0.21$ open.
* **Lean.** For $385088920/1162261467<t\le 1/3$ (lower endpoint about $0.33132727$), a [finite Bell game](MATCHING.md#direct-finite-bell-game) with secretly matched groups of rotated triples rules out **all** local answer tables on some tensor power. [The theorem and full-rank PPT example at $83/250$](Solution/Matching/Spin.lean) use the same `localPowersOn` as the judge. The [overlap proof](REPETITION.md) gives exponential loss at a fixed repeated experiment. **Paper.** The [two-sided model](CONTEXT.md) works for the rotated-triple measurements at $0.21$.
* **Exact computation outside Lean.** The [certificate replay](scripts/spin_replay.py) and [paper argument](HONEST.md#certificate-at-one-third-for-the-whole-stabilizer-scan) cover all Pauli stabilizer bases through four registers at $1/3$.
* **Numerical only.** The [tilt fits](SPIN.md#other-tests-at-the-same-strength) and [logical measurement searches](HONEST.md#search-outside-stabilizer-bases) are diagnostics. The apparent crossing near $0.326$ disappeared on retest.

See the [research handoff](RESEARCH.md#handoff-at-the-end-of-the-spin-search) for the last two failed attempts and the next proposed test, [the response analysis](RESPONSE.md) for the missing estimates, and [the branch review](AUDIT.md#all-copy-and-spin-branch-review) for the evidence behind each claim.

## The fixed Werner state

The [Werner family](Merge/State.lean) is $W_t=((8+t)I-(1+8t)F)/504$ on $\mathbb C^8\otimes\mathbb C^8$, where $F$ swaps the factors. Its swap expectation is $-t$, so every $t>0$ in the physical interval gives an entangled state. Here $W=W_{1/181}=(23I-3F)/1448$. The [matrix equivalence](Merge/Compatibility.lean) relates the original Born rule and deterministic tables to [QuantumLib](Werner/Physical.lean). [Goal.lean](Goal.lean) collects the main statements for $W$. Ignoring extra copies is allowed, so locality at unbounded lengths would suffice.

| Status | Claim | Proof |
| --- | --- | --- |
| Paper + integer certificate | [Filtered realignment](REALIGNMENT.md) cannot detect $W$ at **any** length, even with different joint filters in the two labs. This rules out one test for Bell violations. | [Proof](REALIGNMENT.md), [exact input check](scripts/check_reversed.py) |
| Lean | All measurements through 119. For each Bell score, at least $g_n/(55\cdot1448^n)>3/400$ of the reference gap remains. | [Joint POVMs and raw matrices](Merge/Pairs/Locality.lean), [proof](paper/pairs.tex) |
| Lean | All measurements through 50. For $N\ge 1$, the orders $j\ge\lceil N/50\rceil$ stay local about the reference with arbitrary simultaneous multipliers in $[-2,2]$. | [Joint menus](Merge/Masked.lean), [proof](paper/Alignment.tex) |
| Lean | All measurements through 30. One positive response per Alice POVM works for every Bob test and retains at least $2/401$ of the normalized positive part of the signed row. | [Sphere](Merge/Sphere.lean), [finite proof §§13–15](paper/main.tex) |
| Paper | All measurements through 1,026. The corresponding retention exceeds 29% through 1,024 and 17.8% through 1,026. | [Haar integral and certificate](paper/haar.tex), [integer checks](checks/haar/verify.py). Lean verifies the [schedule](Merge/HaarSchedule.lean) and [implication from the estimate](Merge/Haar.lean). |
| Lean | Any number of copies if Alice adaptively measures fresh blocks of at most 30 sites with classical memory. | [Physical protocols](Merge/Fresh.lean), [local model](Merge/Sphere/Fresh.lean) |
| Lean | Any number if each Alice effect is a finite sum of positive matrices, each omitting some unordered pair of letters at each site in its nonzero entries. | [Positive completions](Merge/Completion.lean), [finite proof §10](paper/main.tex) |
| Lean | At every length, if Alice uses the same coordinate partition into sectors of size at most six at every site, locality holds even at $t=2/47$. With nonnegative aggregate coefficients supported on orders $j\ge m$, the gain at $W$ is at most $(47/362)^m$ times the reference gap. | [Sector comparison](Merge/SectorGain.lean) |
| Paper | The same gain bound holds for adaptive resolutions by weighted projections of ranks two through six, followed by a joint POVM on the retained spaces. | [Alignment §§11–12](paper/Alignment.tex) |
| Paper | Fresh blocks through size 1,026 at any length. Separate bounds for sums of products on crossing partitions, including 9,355,792,691 sites for blocks of size at most two. | [Weighted estimates §§6–10](paper/weighted.tex) |
| Open | All joint POVMs at every length. A first violation would have to occur at 120 or later by Lean, at 1,027 or later by the paper proof. | [`from_120_iff`, `cofinal_iff`, `violation_iff`](Goal.lean) |

Bob's measurements are unrestricted in each row of the Werner table. **Lean** denotes a kernel-checked statement including its displayed hypotheses. **Paper** denotes a mathematical proof outside the kernel, sometimes with exact finite computations. **Open** means unresolved here. Numerical controls are diagnostics only.

The [119-copy argument](AUDIT.md#paired-comparison) uses a separable average on two sites. Under $1\le m$ and $n\le 50m$, it also transfers the [high-order changes](Merge/Masked.lean) to the actual $W$ experiment at scale $g_n/(55\cdot1448^n)$. For multipliers in $[-1,1]$, [one law](Merge/Pairs/Shared.lean) works as the starting point for every choice of signs. Each complete table keeps between half and one and a half times its original weight. The separate sphere result gives the one-sided response needed for fresh blocks.

**Lean.** Fix the menus, score and a deterministic upper bound. If uniformly activating $k$ sites reaches the positive reference gap and all aggregate orders through $k$ are nonnegative, the [last increment](Merge/StepScore.lean) contributes less than 2% of that gain. The [original shared law](Merge/Shared.lean) around the reference works at every length. The [Haar comparison](Merge/HaarShift.lean) and the [critical Werner model](Merge/Endpoint.lean) are checked for every finite dimension.

**Paper.** On the line $W_{z/181}$, the limiting classical cost of implementing a real polynomial $p(z)$ is its maximum on $[-181,z_*]$ ([Alignment §10](paper/Alignment.tex)). **Open.** The endpoint $z_*$ is unknown. Deciding whether $z_*\ge1$ is the original all-copy problem.

## What would settle the Werner case?

**Lean.** [Combining the two-copy comparison and closedness](Merge/AllN/Criteria.lean), $W$ is local at every length if and only if for each fixed $0<t<1/181$ there are arbitrarily large lengths at which $W_t$ is local. The lengths can depend on $t$. Discard copies down to the desired length and take the limit in its local polytope.

**Open.** The required unbounded sets of lengths remain unknown. A [certified strength schedule](Merge/AllN/Test.lean) with positive limsup would give some fixed entangled Werner state. Limsup at least one suffices for $W$. The [example](Merge/AllN/Baseline.lean) at $t=50/(181n)$ works for every positive $n$, but it approaches separability and even $nt$ stays bounded. The [new proof of `scale`](RESEARCH.md#three-rays-and-two-grids) removes the bound on $nt$. A positive limiting strength is still missing. See [the criteria and failed inferences](AUDIT.md#what-would-settle-the-all-copy-problem).

## What failed

**Lean.** For any entangled state, [the signed variation bound](Solution/Barrier.lean) forces exponential cost if both response arrays obey the stated linear relations on every one-site slice. Ordinary Bell strategies can violate those relations. [One-sided exclusion](Solution/ExclusionBell.lean) proves nonlocality under explicit kernel and probability hypotheses. Its [application to long chains of PPT channels](EXCLUSION.md#application-to-long-chains-of-ppt-channels) is on paper. The test needs exact zeros, which the full-rank spin candidate lacks.

**Lean.** The [all-order extension of equation (6)](AUDIT.md#the-all-order-counterexample) is false. With alternating signs, a single computational-basis event drops below half its reference probability at 74 copies and becomes negative at 126. [The proof](Merge/MaskLimit.lean) concerns signed perturbations. The high-order result and the 119-copy theorem keep their stated hypotheses.

The old route used a fixed hidden-variable law and signed responses $p_i$. It asked for the full ordered sum $\mathbb E\sum_{i,j}p_i p_j|r_i-r_j|$ to be nonnegative for every Alice POVM and every list of Bob matrix scores. This would imply locality. **Its premise is false.**

* **Lean.** The [two block comparisons alone](Werner/SubsetLimit.lean) give a positive fraction of the reference gap at 104. An abstract array passes both tests and yields a negative signed sum at 105. The new two-site average excludes this array. Its [recurrence](Merge/Pairs/Arithmetic.lean) first turns negative at 120. Both limits concern the arguments. Neither supplies a Bell violation.
* **Lean.** On [the original phase law](Merge/PhaseLaw.lean), individual pairs are safe through 14 and the full sum through 15. The first permanent failures satisfy $15\le j\le27$, $16\le k\le76$, $j\le k$ ([`failure_windows`](Goal.lean)). Their exact values are **open**.
* **Lean.** [A joint measurement](Merge/FullPool.lean) crosses at 76. At every length from there, [one common projective basis](Merge/Projective.lean) suffices with one point for an exact match. [Two outcomes](Merge/Angular.lean) suffice from 4,911,135. The same measurements admit positive local responses at **every** length. From 76 through 119 Lean proves [pooling failure and unrestricted Bell locality together](Goal.lean).
* **Paper.** [A repeated one-site basis](paper/pooling.tex) suffices at 28,000. More generally [the correlated-representation theorem](paper/correlated.tex) characterizes separability by all-length pooling with linear signed Alice responses and quantum Bob states. Bell strategies may depend on the whole setting.

Read the [referee report](AUDIT.md) for the source comparison, the repaired rounding error, exactly which premises remain, unsuccessful approaches and reproduction results.

## Reproduce

[Lean 4.33.0](lean-toolchain), [Mathlib](lake-manifest.json) and [QuantumLib](https://github.com/Timeroot/Lean-QuantumInfo) are pinned. With [elan](https://lean-lang.org/install/), Make and Python 3.10+ with assertions enabled, run from this directory.

```sh
lake exe cache get   # optional if building mathlib from source
make check           # builds Goal and all Solution modules, checks axioms, types and regressions
make alln CERT=AllCopies.scale GATE=scale  # local precheck of the rate theorem
make replay          # second kernel pass over safe project declarations
make full            # includes both Werner meshes and numerical controls, needs NumPy and SciPy
python3 scripts/spin_replay.py  # separate exact check, needs igraph==1.0.0 and texttable==1.7.6
make paper           # LaTeX sources in paper/ to build/ using pdfLaTeX or Tectonic
```

Use `make build` for a Lean-only build. The pinned `lake build` targets just `Goal`. The Makefile adds `Solution` using a temporary configuration. Only the separate Comparator workflow can certify a judge submission.

[All-copy test](CONTRIBUTING.md#all-copy-test) · [Separate Comparator verdict](CONTRIBUTING.md#independent-comparator-check) · [Working on a proof](CONTRIBUTING.md) · [Type checks](Audit.lean) · [Continuous integration](.github/workflows/check.yml)
