# Can this Werner state stay Bell local at every tensor power?

**Open.** For $W=(23I-3F)/1448$ on $\mathbb C^8\otimes\mathbb C^8$, where $F$ swaps the factors, the current bounds for **unrestricted** Bell experiments are **119 copies in Lean** and **1,026 copies on paper**. No Bell violation is known here. The swap expectation $-1/181$ proves [entanglement](Merge/State.lean).

Each laboratory can use any finite collection of joint POVMs on all its copies. Local means the entire table of probabilities is a mixture of deterministic local response tables. The [matrix equivalence](Merge/Compatibility.lean) relates the original Born rule and deterministic tables to [QuantumLib](Werner/Physical.lean) for every state. See [the target](Goal.lean) and the [review of PRs 2–6](AUDIT.md#pull-request-review). Ignoring extra sites is allowed. Locality at unbounded lengths would suffice to answer yes.

## Results for the state

| Status | Claim | Proof |
| --- | --- | --- |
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

Bob's measurements are unrestricted in each row. **Lean** denotes a kernel-checked statement including its displayed hypotheses. **Paper** denotes a mathematical proof outside the kernel, sometimes with exact finite computations. **Open** means unresolved here. Numerical controls are diagnostics only.

The [119-copy argument](AUDIT.md#paired-comparison) uses a separable average on two sites. Under $1\le m$ and $n\le 50m$, it also transfers the [high-order changes](Merge/Masked.lean) to the actual $W$ experiment at scale $g_n/(55\cdot1448^n)$. For multipliers in $[-1,1]$, [one law](Merge/Pairs/Shared.lean) works as the starting point for every choice of signs. Each complete table keeps between half and one and a half times its original weight. The separate sphere result gives the one-sided response needed for fresh blocks.

**Lean.** Fix the menus, score and a deterministic upper bound. If uniformly activating $k$ sites reaches the positive reference gap and all aggregate orders through $k$ are nonnegative, the [last increment](Merge/StepScore.lean) contributes less than 2% of that gain. The [original shared law](Merge/Shared.lean) around the reference works at every length. The [Haar comparison](Merge/HaarShift.lean) and the [critical Werner model](Merge/Endpoint.lean) are checked for every finite dimension.

**Paper.** On the line $W_{z/181}$, the limiting classical cost of implementing a real polynomial $p(z)$ is its maximum on $[-181,z_*]$ ([Alignment §10](paper/Alignment.tex)). **Open.** The endpoint $z_*$ is unknown. Deciding whether $z_*\ge1$ is the original all-copy problem.

## What would settle it?

**Lean.** [Combining the two-copy comparison and closedness](Merge/AllN/Criteria.lean), $W$ is local at every length if and only if for each fixed $0<t<1/181$ there are arbitrarily large lengths at which $W_t$ is local. The lengths can depend on $t$. Discard copies down to the desired length and take the limit in its local polytope.

**Open.** The required unbounded sets of lengths remain unknown. A [certified strength schedule](Merge/AllN/Test.lean) with positive limsup would give some fixed entangled Werner state. Limsup at least one suffices for $W$. The [example](Merge/AllN/Baseline.lean) at $t=50/(181n)$ works for every positive $n$, but it approaches separability and even $nt$ stays bounded. See [the criteria and failed inferences](AUDIT.md#what-would-settle-the-all-copy-problem).

## What failed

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
make check           # Lean, types, axioms, arithmetic, paper references and all-copy regressions
make replay          # second kernel pass over safe project declarations
make full            # includes both certificate meshes and numerical controls, needs NumPy and SciPy
make paper           # LaTeX sources in paper/ to build/ using pdfLaTeX or Tectonic
```

[All-copy test](CONTRIBUTING.md#all-copy-test) · [Separate Comparator verdict](CONTRIBUTING.md#independent-comparator-check) · [Working on a proof](CONTRIBUTING.md) · [Type checks](Audit.lean) · [Continuous integration](.github/workflows/check.yml)
