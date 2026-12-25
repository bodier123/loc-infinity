# Audit of the all-copy locality argument

**Verdict.** The proposed all-length use of [`Pooled`](Goal.lean) is closed.
A binary POVM makes the expected **complete ordered sum** strictly negative
on the original finite prior at every $n\ge4{,}911{,}135$. A different
construction proves actual Bell locality of the candidate through 29 copies.
Whether the state stays local at all tensor powers remains open.

## Scope and review order

The baseline is [`a8e863e`](https://github.com/bodier123/loc-infinity/tree/a8e863e9651e3a4d0b1f39a62526702e6a4583b1).
Original line numbers below refer to that commit. The 88 modules under
`Werner/`, `Dichotomy/` and `Merge/` and the three corresponding library roots
match `Werner_Merged_Lean_v3.zip` byte for byte. The repository supplies the
separate `Goal.lean` entry point. The old `LocInfinity_Full_20261220_1100.zip`
supplies the angular argument. Its checks and the v3 papers are independent
evidence, never Lean premises.

| Priority | Finding | What to review |
| --- | --- | --- |
| Decisive | The premise of `via_pooling` is false. The original implication is valid. | [Binary proof](Merge/Angular.lean), [unchanged definition and negative theorems](Goal.lean) |
| High | The negative witness itself has a positive simulation, including against arbitrary joint Bob tests. | [Positive row](Merge/Angular/Positive.lean), [Bob POVM](Merge/Angular/Physical.lean) |
| High | The 231 and 725 schedules need physical estimates. Both fail at one copy on the shipped six-phase frame. | [Chain](Werner/ChainAudit.lean), [Replay](Merge/ReplayAudit.lean), [one-atom test](Merge/HeavyAtom.lean) |
| High | A failed signed pair coexists with Bell locality at 27, 28 and 29 copies. | [Independent law](Merge/Sphere.lean) and `pair_failure_with_locality` |
| Closed questions | The original prior works through 14. The third score admits a sharp pointwise criterion. | [Joint flips](Merge/JointFlip.lean), [affine scores](Merge/AffineThird.lean) |
| Still open | Both first failure counts, and locality of the state at all higher powers. | [Padding](Merge/Padding.lean), `failure_windows`, `from_thirty_iff` |

The [mathematical note](paper/main.tex) derives the formulas. For the shortest
review of the main result, follow the first two rows. No later positive
result or schedule is used to make the signed sum negative.

## 1. Start at the actual quantifiers

[Original Goal, lines 20–77](https://github.com/bodier123/loc-infinity/blob/a8e863e9651e3a4d0b1f39a62526702e6a4583b1/Goal.lean#L20-L77)
quantifies over every finite nonempty Alice outcome type, joint POVM
and list of Bob scores in `testSpace`. The fixed law is
[`Lending.law`](Merge/PhaseLaw.lean#L12). A score is in the range of the
real-linear [`testMap`](Merge/Lending.lean). The sum in
[`Repair.lean`](Merge/Repair.lean#L100) counts both orders. A single
negative summand, a single negative seed or a conditional average would
each be insufficient.

The implications at a fixed length are

$$
\text{PairSafe}\ \Longrightarrow\ \text{Pooled}\ \Longrightarrow\
\text{AllMeasurementsLocal}.
$$

The first sums the pair bounds after subtracting two scores. The second
uses the pointwise threshold bound and [local separation](Werner/Bell.lean#L127).
The historical theorem `via_pooling` assumes pooling for every $n\ge6$.
We retain its proof. The new `not_via_pooling_input` refutes that assumption.
The old goal `FromSix` in [Lending](Merge/Lending.lean#L97) instead asks
for *locality*. It is still equivalent to the all-copy target.

### Why the archive does not apply verbatim

`sparse/ANGULAR.md` §§1–2 uses independent complex Haar rays, kernel
$(26I-27Q)/181$, a continuous negative interval and a Fourier coefficient.
Its functional is half the ordered sum. The archived script's integer
checks reproduce its recorded output. A Haar integral gives no sign for
[the finite seven-cut kernel](Merge/PhaseBase.lean#L38). Nor does the
archived sparse-game construction imply a Bell violation. The transferable
parts are a binary coarse graining, a product score and the sign of the
discarded square in equation (6). The following argument is discrete.

### The seven weights

Let $\alpha=e^{2\pi i/3}$ and $P$ project onto $(e_0+\alpha e_1)/\sqrt2$.
Alice measures $P^{\otimes n}$ and its complement. Put
$q=\mathrm{Tr}(PK)$, $x=1-\mathrm{Re}(8\bar\alpha Q_{10})$,
$A=4053/2$, $B=3803/2$ and $y=A-Bx$.
The two Bob scores are zero and

$$H=\sum_i y_i\prod_{j\ne i}x_j.$$

[`Operators.lean`](Merge/Angular/Operators.lean) constructs the actual
projectors and the score matrix. It proves `alice_yes` and `score_eval`.
The matrix for $x$ is $T=I-4(\bar\alpha E_{01}+\alpha E_{10})$.
The one for $H$ is the coefficient of $t$ in $(T+t(AI-BT))^{\otimes n}$.
This is a first variation of a product, with no limiting operation.

[`seven_bins`](Merge/Angular/Distribution.lean#L128) proves
$15204\,\mathbb E[q f(x)]=\sum_x w(x)f(x)$ for every real test $f$.

| $x$ | $0$ | $2$ | $1$ | $1/2$ | $3/2$ | $1-\sqrt3/2$ | $1+\sqrt3/2$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $w(x)$ | $-1$ | $161$ | $761/2$ | $349$ | $331$ | $340+9\sqrt3$ | $340-9\sqrt3$ |

This includes the coordinate cases, which contribute $441/2$ to the
weight at 1. On a separating cut at exact phase $\alpha$ the signed
response is $-1/640$. The cut, phase and noise probabilities reduce that
negative mass to $-1/15204$.

Multiply $w$ by $x/A$ to get a probability $\nu$ on $x>0$.
Under it $U=A/x-B$ has mean zero and variance
$A(12623/3)-B^2=19644537/4$. Write $p=\prod_i q_i$. A word with
two zeros contributes nothing. Exactly one zero contributes $-1$ for
each of its possible positions after normalization. Thus

$$
\frac{\mathbb E[p\lvert H\rvert]}{(193/1448)^n}
=\mathbb E_{\nu^n}\left|\sum_i U_i\right|-n
\le \sqrt{19644537n/4}-n.
$$

[The finite second-moment argument](Merge/Angular/Variation.lean#L126)
and [the exact arithmetic](Merge/Angular/Bins.lean#L128) make this strictly
negative above the stated variance. Both off-diagonal terms together
give $2\mathbb E[p\lvert H\rvert]-2\mathbb E[p^2\lvert H\rvert]$.
This proves the strict result without enumerating exponentially many words.
[`negative_binary`](Merge/Angular/Physical.lean#L68) also permits actual
Bob effects $I/2\pm D/(2L)$, where $D$ is the score matrix and
$L=1+\sum_i|\lambda_i(D)|$.

**Sanity check on the conclusion.** Replace the flat-site coherence
multiplier by its cut average $-3/20$ and leave the coordinate response
alone. The adjusted answer is in $[0,1]$ and
$\mathbb E[\tilde q Q]=\mathbb E[qQ]$. Independence gives an exact positive
row for this Alice measurement at every length
([`simulated`](Merge/Angular/Positive.lean#L146)). The test refutes a
sufficient criterion. It supplies no Bell inequality separating the
physical behavior from the local polytope.

## 2. Which copy counts have evidence?

| Number | Meaning | Source |
| ---: | --- | --- |
| 5 | Original unconditional locality range, from $30n\le161$. | [Lending](Merge/Lending.lean#L77) |
| 6 | The old separate flip constants allow an abstract bad table. Its entries have no POVM realization supplied. | [PhaseLimit](Merge/PhaseLimit.lean#L38) |
| 12 | The two-word pair first becomes negative **conditional** on the fixed cut and noise. | [PhaseTwelve](Merge/PhaseTwelve.lean#L69) |
| 14 | New unconditional bound for both signed tests on the unmodified full law. | [JointFlip](Merge/JointFlip.lean) |
| 27 | First negative **full-prior pair for the named probe**. Proves failure of `PairSafe` from here. | [PairBarrier](Merge/PairBarrier.lean#L38) |
| 29 | New proof for arbitrary finite joint POVMs on the state. | [Sphere](Merge/Sphere.lean) |
| 231 | Sharp scalar horizon under the specified reserve and fee rules. | [ScheduleLimit](Werner/ScheduleLimit.lean#L72) |
| 725 | Endpoint of a different verified scalar schedule. | [Schedule725](Merge/Schedule725.lean#L139) |
| 4,911,135 | Explicit upper bound on the first failure of the original pooling condition. | [Angular](Merge/Angular.lean) |

**The two questions on the original contribution page.** For an actual
measurement, a quarter turn on one side of a cut permutes the noise.
The original six phases and their rotated copies give twelve equally
weighted vertices. A nonnegative effect restricts to an affine wave
nonnegative on the entire circle. [The two-flip estimate](Merge/JointFlip/Phases.lean)
controls the sum of the two possible flips by $23/2$ times the original
term when both bits are clear. [Counting](Merge/JointFlip/Parity.lean)
gives $322N_-\le23nP_+$ and hence `Pooled 6` and all lengths through 14.

For [the original third outcome](Merge/ThirdOutcome.lean#L75), put
$r_*=(1-t)r_++t r_-$. A half turn cancels the odd term after averaging.
[`affine_nonnegative` and `convex_equal`](Merge/AffineThird.lean)
show that every real $t$ works in expectation and every $t\in[0,1]$
gives the midpoint value. Pointwise the sharp criterion is `pointwise_iff`.
Both endpoints lose somewhere at every positive length. Only $t=1/2$
works at all positive lengths on every positive-mass atom. This resolves
that family without changing the measurement or extending its quantifiers.

**Permanence.** [Padding](Merge/Padding.lean) replaces each matrix by
$I\otimes M$ and pulls back the scores by ignoring that site. It preserves
the expected signed sum and the Born entries. There are first failures
$j,k$ with $15\le j\le27$ and $j\le k\le4{,}911{,}135$. Precisely,
`PairSafe n` iff $n<j$ and `Pooled n` iff $n<k$. Neither endpoint has
been identified as the exact first failure.

### Why the 29-copy proof is independent

[`Sphere`](Merge/Sphere.lean) uses 24 signed permutations of
$(23,10,10)/27$ in a qubit embedded on six of the eight coordinates.
It uses independent coordinate permutations and fourth-root phases.
The new kernel is $(182P(-v)-P(v))/181$ and Bob uses $P(v)$.
[The moment proof](Merge/Sphere/Site.lean) gives the same $W$.
Only the law used to **prove locality** changes. All negative tests still
refer to `Lending.law`.

[Affine restriction](Merge/Sphere/Rays.lean), [support reduction](Merge/Sphere/Signs.lean)
and [planes](Merge/Sphere/Planes.lean) reduce the comparison to planes
through triples of vertices. Symmetry leaves 253 choices, checked using
[integer pivots](Merge/Sphere/Numbers.lean) and [kernel reduction](Merge/Sphere/Certificates.lean).
The independent [Python verifier](scripts/check_sphere.py) checks all
2,024 triples by determinants without that symmetry reduction.
[The mask argument](Merge/Sphere/Budget.lean) combines both directions
of the single-site comparison at all 30 Hamming distances. The final
statement has the original [`AllMeasurementsLocal`](Werner/Quantum.lean#L201)
type. No measurement is assumed to factor over sites.

## 3. What is still conditional?

### Two schedules and one explicit obstruction

* [`exact_through_231`](Werner/Targets.lean#L19) needs `AnalyticGoal n`,
  an existential frame with [`WeightedPairs`](Werner/Quantum.lean#L208)
  at each length in scope. For nonnegative masses and $n\le231$,
  [`chain_iff`](Werner/ChainAudit.lean) proves that `Chain n P N` is
  equivalent to $N\le\mathrm{rate}(n)P$. Inverting a scalar move gives
  the reverse implication. The bound on physical integrals is still needed.
* [`through725`](Merge/Finite.lean#L121) needs `FiniteInput n`, an
  existential common frame with `RayProof` for **all** measurements.
  [`replay_iff`](Merge/ReplayAudit.lean) shows that for $1\le n\le725$,
  `Replay n G B` is equivalent to $(1-2e_n)B\le G$. The type of `Slice`
  allows singleton spaces and constant functions. Its comment about
  positive compressions does not impose a physical origin. What remains is
  exactly the comparison of the signed and absolute pair integrals for
  **every** ordered pair and matrix score.

Here is a concrete diagnostic for both routes. On a one-copy
[`Frame`](Werner/Quantum.lean#L72), choose the projector $P$ of an
atom of mass $m\ge1/(5\cdot10^9)$. Write $y=\mathrm{Tr}(PQ)$ and
$p=(26-27y)/181$. At that atom $y=1$, $p=-1/181$. The prescribed
moments give $\mathbb E[py]=20/1448$.

1. For `WeightedPairs` choose $P,I$ and absolute score $y$.
   With $N=\mathbb E[(-p)_+y]$, the rate $r_1$ requires
   $N\le r_1(20/1448)/(1-r_1)$. Already $N\ge m/181$ violates it.
2. For `RayProof` choose $P,I-P$ and the score matrix $P$.
   Write $G=\mathbb E[p(1-p)y]$ and $B=\mathbb E[|p(1-p)|y]$.
   Then $G\le20/1448$ and $B-G\ge2m\cdot182/181^2$. This exceeds
   the permitted $2e_1(20/1448)/(1-2e_1)$ for $e_1=465/10^{13}$.

[`small_support`](Merge/HeavyAtom.lean#L218) applies by averaging to every
nonempty discrete one-copy frame with at most five billion seeds. The
[shipped design](Merge/Design.lean) has $64\cdot4^8\cdot6=25{,}165{,}824$
labels, including duplicates. Every label has enough mass.
[`six_failure`](Merge/HeavyAtom.lean#L238) combines both failed premises
with the genuine [one-copy exact row](Merge/OneCopy.lean#L85).
This leaves open the existential questions over other frames.

**Another limitation of the old kernel.** For any fixed positive-weight
finite iid construction with $K=(26I-27Q)/181$,
[`FiniteObstruction.eventual`](Merge/FiniteObstruction.lean#L141)
gives a binary failure of its analogous raw pooled test at all sufficiently
large lengths. A small identity mixture in the effect puts all negative
mass on $1-\mathrm{Tr}(PQ)=0$. [`Copies`](Merge/FiniteObstruction.lean#L95)
requires a full product law, stronger than `Frame.product`, which factors
particular mixed moments only. `six_eventual` instantiates the result on
the actual `Six.finiteFrame`. This says nothing against positive repairs.

### Remaining routes and scope limits

* **State and locality.** [State](Merge/State.lean#L15) defines density,
  separability by the convex hull of product states, and `LocEqSep8`
  at fixed local dimension eight. `witness` gives density and swap
  expectation $-1/181$, hence entanglement. [Bell](Werner/Bell.lean#L24)
  uses deterministic response tables and the full convex hull, and
  [Quantum](Werner/Quantum.lean#L201) quantifies over finite experiments.
  [Diagonal.all_powers](Werner/Diagonal.lean#L135) restricts Alice to
  the computational basis. [adaptive231](Werner/Adaptive.lean#L70)
  needs a `Play` tree per score and question. Neither supplies the missing
  unrestricted statement.
* **Exact rows and majority.** [Rows](Merge/Rows.lean#L163) defines
  `Exact` for a specified prior. [Majority](Merge/Majority.lean#L155)
  implies it. With `Sampling` the converse also holds, in particular for
  [the explicit product prior](Merge/FromTwo.lean#L52).
  [Survival](Merge/Survival.lean#L73) and the affinity estimates control
  evidence when supplied. They do not create the required lower bounds.
  [NineBases](Merge/NineBases.lean#L63) rules out `Exact` for the specified
  uniform unbiased frame and measurement, since $1/9>20/181$.
  The separate [`Six.one_copy`](Merge/OneCopy.lean#L90) is unconditional.
* **All-copy interfaces.** [`Block m`](Merge/Current.lean#L12) requires
  one frame shared by all measurements at that length. The choice of
  `RayProof` with $m\le725$ or `Majority` may depend on the measurement.
  [`Remaining ↔ OpenInput`](Merge/FromTwo.lean#L21) removes one copy.
  `current` still takes `OpenInput`. Splitting at 725 requires both the
  early inputs and `LateInput`. `from_sqrt` assumes sufficiently frequent
  evidence for each centered test. Locality alone does not supply that
  frame. The new 29-copy argument directly proves Bell locality.
* **Games and swaps.** [Targets](Werner/Targets.lean#L25) needs
  `AmplificationBridge` plus cost bounds. A positive linear fee is
  insufficient for the sublinear route. The archived witness gives one
  bad signed question, leaving the classical cost and sparse asymptotic
  claims untouched. [Current](Merge/Current.lean#L85) still requires
  `SwapCover` and an approximation sequence for the swap routes.
  [Tables](Merge/Tables.lean) proves bounds given a coupling.
  Approximation, coverage and amplification remain separate obligations.
* **Abstract dichotomy.** [Conclusion](Dichotomy/Conclusion.lean#L38)
  proves a dichotomy for a [law](Dichotomy/Law.lean#L13) and
  [game](Dichotomy/Game.lean#L18) with separation, composition, branching,
  diagonal and spectral hypotheses. A finite centered law of positive
  variance and these game operations are input data. The theorem does
  not decide the exact branch for this Werner state. Check the inputs to
  the [product](Dichotomy/Product.lean) and [average controls](Dichotomy/Controls.lean)
  before using them for joint effects.
* **Outside the Lean boundary.** [Parameters](Merge/Parameters.lean#L46)
  converts $3/23$ to $1/181$ and checks the scalar interval. It leaves
  realignment and dimension transfer outside Lean. Reproducing the v3 NPT
  package's 550 strict leading-minor checks and numerical controls does
  not certify its analytic reduction. The two background references
  retained in the paper are not premises or independently verified results
  of this audit.

## 4. Reproduction and limits of the checks

Use the pinned Lean 4.20.0 and mathlib revision `c211948581bde9846a99e32d97a03f0d5307c31e`.
A source build works without downloading the mathlib cache. Run from the
project root with Python assertions enabled.

```sh
lake exe cache get   # optional
make check
make full            # also requires NumPy and SciPy
make replay          # optional independent kernel pass over project declarations
make paper
```

**Baseline.** The original `make full` passed after a source build. The
original axiom walk reported 1,514 theorem declarations and 15 paper
references. [The original CI run](https://github.com/bodier123/loc-infinity/actions/runs/51768526304)
ran the smaller `make check`. The original contribution page already
described the two scheduled results as conditional. No hidden proof of
the all-copy claim was found.

**What the checks cover.**

| Check | Evidence and limit |
| --- | --- |
| [Audit.lean](Audit.lean) | Reachability from `Goal` for all library source files. Project theorems and safe definitions are checked transitively against `propext`, `Classical.choice`, `Quot.sound`. Declaration counts include generated theorems. Paper names are resolved, and explicit examples pin selected types. A name lookup alone cannot check a prose claim. |
| [Kernel replay](checks/Replay.lean) | Starts with external imports alone. Lean rechecks each safe, nonpartial project declaration. We compare regenerated constructors and recursors in the kernel map because Lean 4.20's elaborator lookup can miss them after replay. Excludes unsafe and partial entries, including unsafe compiler axioms, and reports their counts. External dependencies and Lean itself remain trusted. |
| [Original lending check](scripts/check_lending.py) | All 4,096 one-site entries and exact phase convolution through 64. The displayed decimals are illustrative. The all-length sign theorem is in Lean. |
| [New angular check](scripts/check_angular.py) | Exact arithmetic in $\mathbb Q(\sqrt3)$, the seven weights, positive adjustment, brute-force signed words through four sites, all 66 pairs of phase zeros and both one-atom inequalities. |
| [New sphere check](scripts/check_sphere.py) | Moment coefficients, 2,024 plane triples and the 30 distance classes at 29. |
| [Gen tail](scripts/gen_tail.py), [joint verifier](scripts/verify_werner_joint.py), [schedule](scripts/schedule.py) | The generated polynomial matches the committed source byte for byte. The older joint script checks 230 steps. The separate schedule checks 231, 13 block sizes and the fixed-rule obstruction at 232. |
| [Compiled schedule comparison](scripts/check_schedules.py) | Reads the compiled Lean rows, compares each of the 231 and 725 steps with rational source parameters, including the mesh deltas. This guards against drift between independent encodings. |
| [725 extension](checks/extend_725.py) | The imported checker is hash-pinned. Revised fee units are 465 for the first stage and 510 thereafter, all in $10^{-13}$. Both interval meshes, $1/100$ and $1/125$, pass with positive integer slack. The final error lies in $(0.44898,0.44899)$. This checks the schedule and specified inequalities subject to the analytic reduction. |
| [One-copy](scripts/check_one_copy.py), [controls](scripts/check_controls.py), [swap checks](scripts/verify_werner_swap.py) | Exact design identities and rational bounds coexist with numerical tests. In the baseline run the seeded one-copy matrix check reported a maximum absolute Born error of $2.5\cdot10^{-16}$. Numerical controls cannot prove universal measurement claims. |

**Review recommendation.** Retain the original implications, keep the
signed tests tied to their actual law, and use `from_thirty_iff` or
`cofinal_iff` when working directly on the remaining Bell problem.
Any claim of a smaller first failure needs both a negative example and
the matching lower range. A Bell violation needs a physical behavior
outside the local polytope.
