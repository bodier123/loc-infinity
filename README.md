# Can this Werner state stay Bell local at every tensor power?

**Open.** For $W=(23I-3F)/1448$ on $\mathbb C^8\otimes\mathbb C^8$, where $F$ swaps the factors, the current bounds for **unrestricted** Bell experiments are **119 copies in Lean** and **1,026 copies on paper**. No Bell violation is known here. The swap expectation $-1/181$ proves [entanglement](Merge/State.lean).

Each laboratory can use any finite collection of joint POVMs on all its copies. Local means the entire table of probabilities is a mixture of deterministic local response tables. See [the Bell definition](Werner/Bell.lean), [physical measurements](Werner/Quantum.lean) and [the target](Goal.lean). Ignoring extra sites is allowed. Locality at unbounded lengths would suffice to answer yes.

## Results for the state

| Status | Claim | Proof |
| --- | --- | --- |
| Lean | All measurements through 119. For each Bell score, at least $g_n/(55\cdot1448^n)>3/400$ of the reference gap remains. | [Joint POVMs and raw matrices](Merge/Pairs/Locality.lean), [proof](paper/pairs.tex) |
| Lean | All measurements through 50. For any $N$, the orders $j\ge\lceil N/50\rceil$ stay local about the reference with arbitrary simultaneous multipliers in $[-2,2]$. | [Joint menus](Merge/Masked.lean), [proof](paper/Alignment.tex) |
| Lean | All measurements through 30. One positive response per Alice POVM works for every Bob test and retains at least $2/401$ of the normalized positive part of the signed row. | [Sphere](Merge/Sphere.lean), [finite proof §§13–15](paper/main.tex) |
| Paper | All measurements through 1,026. The corresponding retention exceeds 29% through 1,024 and 17.8% through 1,026. | [Haar integral and certificate](paper/haar.tex), [integer checks](checks/haar/verify.py). Lean verifies the [schedule](Merge/HaarSchedule.lean) and [implication from the estimate](Merge/Haar.lean). |
| Lean | Any number of copies if Alice adaptively measures fresh blocks of at most 30 sites with classical memory. | [Physical protocols](Merge/Fresh.lean), [local model](Merge/Sphere/Fresh.lean) |
| Lean | Any number if each Alice effect is a finite sum of positive matrices, each omitting some unordered pair of letters at each site in its nonzero entries. | [Positive completions](Merge/Completion.lean), [finite proof §10](paper/main.tex) |
| Paper | Fresh blocks through size 1,026 at any length. Separate bounds for sums of products on crossing partitions, including 9,355,792,691 sites for blocks of size at most two. | [Weighted estimates §§6–10](paper/weighted.tex) |
| Open | All joint POVMs at every length. A first violation would have to occur at 120 or later by Lean, at 1,027 or later by the paper proof. | [`from_120_iff`, `cofinal_iff`, `violation_iff`](Goal.lean) |

Bob's measurements are unrestricted in each row. **Lean** denotes a kernel-checked statement including its displayed hypotheses. **Paper** denotes a mathematical proof outside the kernel, sometimes with exact finite computations. **Open** means unresolved here. Numerical controls are diagnostics only.

The [119-copy argument](AUDIT.md#paired-comparison) uses a separable average on two sites. Combining its gap estimate with the [high-order estimate](Merge/Masked.lean) also allows simultaneous changes of the high orders around the actual $W$ experiment, scaled by $g_n/(55\cdot1448^n)$ for $n\le119$. This controls Bell scores. The separate sphere result gives the stronger one-sided response needed for fresh blocks.

[Alignment](paper/Alignment.tex) leaves one question. Can the lower orders exhaust the classical gap? For any fixed menus, [one reference law](Merge/Shared.lean) handles all high-order multipliers in $[-1,1]$. Each complete sheet keeps between half and one and a half times its reference weight. The [Haar comparison](Merge/HaarShift.lean) and the [critical Werner model](Merge/Endpoint.lean) are checked for every finite dimension. The [audit](AUDIT.md#alignment) covers the polynomial argument and its limits.

## What failed

The old route used a fixed hidden-variable law and signed responses $p_i$. It asked for the full ordered sum $\mathbb E\sum_{i,j}p_i p_j|r_i-r_j|$ to be nonnegative for every Alice POVM and every list of Bob matrix scores. This would imply locality. **Its premise is false.**

* **Lean.** The [two block comparisons alone](Werner/SubsetLimit.lean) give a positive fraction of the reference gap at 104. An abstract array passes both tests and yields a negative signed sum at 105. The new two-site average excludes this array. Its [recurrence](Merge/Pairs/Arithmetic.lean) first turns negative at 120. Both limits concern the arguments. Neither supplies a Bell violation.
* **Lean.** On [the original phase law](Merge/PhaseLaw.lean), individual pairs are safe through 14 and the full sum through 15. The first permanent failures satisfy $15\le j\le27$, $16\le k\le76$, $j\le k$ ([`failure_windows`](Goal.lean)). Their exact values are **open**.
* **Lean.** [A joint measurement](Merge/FullPool.lean) crosses at 76. At every length from there, [one common projective basis](Merge/Projective.lean) suffices with one point for an exact match. [Two outcomes](Merge/Angular.lean) suffice from 4,911,135. The same measurements admit positive local responses at **every** length. From 76 through 119 Lean proves [pooling failure and unrestricted Bell locality together](Goal.lean).
* **Paper.** [A repeated one-site basis](paper/pooling.tex) suffices at 28,000. More generally [the correlated-representation theorem](paper/correlated.tex) characterizes separability by all-length pooling with linear signed Alice responses and quantum Bob states. Bell strategies may depend on the whole setting.

Read the [referee report](AUDIT.md) for the source comparison, the repaired rounding error, exactly which premises remain, unsuccessful approaches and reproduction results.

## Reproduce

Lean 4.33.0, Mathlib and [QuantumLib](https://github.com/Timeroot/Lean-QuantumInfo) are pinned. With [elan](https://lean-lang.org/install/), Make and Python 3.10+ with assertions enabled, run from this directory.

```sh
lake exe cache get   # optional if building mathlib from source
make check           # Lean, theorem types, axiom audit, arithmetic and paper references
make replay          # second kernel pass over safe project declarations
make full            # includes both certificate meshes and numerical controls, needs NumPy and SciPy
make paper           # LaTeX sources in paper/ to build/ using pdfLaTeX or Tectonic
```

[Working on a proof](CONTRIBUTING.md) · [Type checks](Audit.lean) · [Continuous integration](.github/workflows/check.yml)
