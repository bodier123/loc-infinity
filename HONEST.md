# Breaking the independent-sphere model

This is a steering obstruction for the spin family with a quantum response on Bob. It does not give a Bell violation against unrestricted response tables.

**Stronger asymptotic obstruction.** [A family using all orders](LIMIT.md) beats GHZ and works above $0.25478075484$.

**Paper result.** Every fixed $t>3\pi/32=0.29452431\ldots$ in the physical spin interval fails the independent-sphere test at some finite length. In particular $t=331/1000<1/3$ fails on six registers. By the [prior reduction](SPIN.md#can-correlated-hidden-quantum-states-avoid-the-product-prior), no all-length hidden state model on Bob works at such a strength, even allowing arbitrary entangled hidden states, changing ensembles at each length and menu, and the repeated-experiment overlap criterion. The example at $t=21/100$ is still below this obstruction.

## What is being optimized

Use $\Gamma=(XI,YI,ZX,ZY,ZZ)$ with tensor signs omitted and put $\Gamma_0=I$. For a word $x$ let $k(x)$ count its nonzero sites and let $z^x$ be the corresponding monomial on independent uniform $z_i\in S^4$, with zeroth component one. For any joint POVM $M_a$ and any real scores $f_a(z)=\sum_x c_{ax}z^x$ the necessary and sufficient test, quantifying over all scores, is

$$
\frac{1}{4^n}\sum_a \mathrm{Tr}\left[M_a\sum_x c_{ax}t^{k(x)}\Gamma_x\right]
\le \mathbb E\max_a f_a(z).
\tag{1}
$$

Indeed a row $p(a\mid z)$ has moments $\mathbb E p(a\mid z)z^x=t^{k(x)}\mathrm{Tr}(M_a\Gamma_x)/4^n$. The support function of all rows is the right side. The attainable moments form a compact convex set by weak compactness of joint laws of the labels and the finite answer with fixed label marginal.

## A GHZ obstruction below one third

Use only the first qubit on every register. For each $s\in\{-1,1\}^n$ with $s_1=1$ write $w_i=(1-s_i)/2$. Measure in the orthonormal basis $(|w\rangle+b|\bar w\rangle)/\sqrt2$ for $b=\pm1$, leaving all second qubits untouched. Use the scores

$$
f_{s,b}(z)= b\,\mathrm{Re}\prod_i(z_{i1}+\mathrm{i}s_i z_{i2}).
$$

In the quantum operator in (1), $X+\mathrm{i}s_iY$ becomes $2|w_i\rangle\langle 1-w_i|$. Taking the Hermitian part of the tensor product and including $b$ gives eigenvalue $2^{n-1}$ on the chosen answer space. The left side is therefore $2^{n-1} t^n$. The right side is at most $\mathbb E\prod_i R_i$ for $R_i=(z_{i1}^2+z_{i2}^2)^{1/2}$. The squared radius has the $\mathrm{Beta}(1,3/2)$ law, hence $\mathbb ER_i=3\pi/16$. This proves

$$
t\le 2^{1/n}\,\frac{3\pi}{32}.
$$

For a rational check at six sites, $2(3(22/7)/32)^6<(331/1000)^6$ and $\pi<22/7$. The large-length bound follows by taking roots. No discretization of the sphere is involved.

### The exact threshold for this measurement

There is only one relevant score coefficient after averaging. Conjugation by local Paulis permutes answers and flips an even subset of the five spin axes. These symmetries preserve the prior and the left side of (1), and averaging them cannot increase the right side. The subgroup fixing each answer includes all second-qubit Paulis and the first-qubit stabilizers $X^{\otimes n}$ and $Z_iZ_j$. Thus the only surviving nonconstant spin words use $X,Y$ at every site with an even number of $Y$'s. The full Pauli action is transitive on the outcomes, so the coefficient for each such word is a constant times its eigenvalue for that answer. Rotating the $X,Y$ plane by $\pi/2$ at any even number of sites preserves the measurement up to relabeling and acts transitively on the surviving words. This leaves just the displayed score up to scaling and a common constant. A negative scaling cannot give a violation because the answer scores sum to zero.

Writing the projected spin in polar coordinates with angles $\theta_i$, the exact crossing is

$$
t_{\rm GHZ}(n) = (3\pi/32)(2C_n)^{1/n},\qquad
C_n=\mathbb E\max_{s_1=1}\left|\cos\left(\sum_i s_i\theta_i\right)\right|.
$$

The angles are independent uniform and independent of the radii. One can integrate out the first angle. Form all subset sums modulo one of $n-1$ independent uniforms on $[0,1]$ and let $d_j$ be their cyclic gaps. The answer is $(2/\pi)\mathbb E\sum_j\sin(\pi d_j/2)$, by integrating the cosine of the distance to the nearer endpoint in each gap. For two sites this gives $8/\pi^2$. For three through six the numerical thresholds are $0.359895,0.347050,0.337425,0.330357$.

## Search over stabilizer measurements

**Exact enumeration, numerical score optimization.** An $n$-register complete Pauli stabilizer basis corresponds to a Lagrangian over $\mathbb F_2$ of dimension $2n$ in $4n$ binary coordinates. The unitary spin symmetry permits every permutation of the five gamma axes, adding signs for orientation, and permutations of the registers. General two-qubit Clifford rotations need not preserve the spin space. We divide only by the stated symmetries.

| Registers | Bases accounted for | Orbits | Best crossing found | Plain GHZ |
|---:|---:|---:|---:|---:|
| 2 | 2,295 | 6 | 0.369793 | 0.375000 |
| 3 | 4,922,775 | 28 | 0.359889 | 0.359895 |
| 4 | 163,204,759,575 | 604 | 0.346239 | 0.347050 |

[The enumeration](scripts/spin_codes.py) starts at a product basis and takes both neighbors through every hyperplane. This graph is connected since one can insert a desired vector and retain the whole hyperplane commuting with it, increasing the intersection with the desired Lagrangian. A Pauli word uses the unique subset of size at most two of the five axes at each site. A colored incidence graph encodes sites, axes and an invariant spanning subset of codewords. Graph automorphisms count the stabilizer of each representative. The orbit sizes sum to $\prod_{i=1}^{2n}(2^i+1)$ in each dimension, a second check on coverage.

[The optimization](scripts/spin_support.py) uses only the nonidentity spin words $x$ in the Lagrangian. As for GHZ, Pauli averaging removes every other term from (1) and makes each remaining coefficient its eigenvalue $s_x(a)$ times a free real number $\lambda_x$. The joint eigenvalue table includes the signs of Clifford products. Each objective is
$$
\mathbb E\max_a \sum_x \lambda_x s_x(a) z^x -\sum_x \lambda_x t^{k(x)}.
$$
Different direct summands of the binary vector matroid of the surviving words allow independent eigenvalue choices. Their maxima add, even when their sphere coordinates overlap. For one summand we can average over site and axis permutations preserving its word set, since these signed permutations preserve the set of eigenvalue assignments up to corresponding signs. There were 184 distinct summands through four sites. Rescale the monomials by $(3/8)^{-k(x)}$ so each has mean absolute value one. Minimize the first term on the hyperplane where the second is one, and update the trial strength using the resulting polynomial. The search permits negative score coefficients. The reported numbers are crossings of specific scores. Numerical optimization does not certify that no better scores exist.

### Leading measurements and scores

* **Two sites.** Take the maximally entangled common eigenbasis of the five $\Gamma_j\otimes\Gamma_j^T$. The five signs have product $+1$, and all sixteen such lists occur. Axis symmetry gives equal coefficients. At fixed labels one can align all five coordinate products except when their sign product is negative. In that case flip the smallest absolute one. The resulting threshold is exactly
  $t^2=(3/8)^2-\mathbb E\min_j|z_{1j}z_{2j}|/5$.
  For numerical integration take two independent standard five-dimensional Gaussian vectors and divide the expected minimum of their absolute coordinate products by $(\mathbb E\chi_5)^2=128/(9\pi)$. The five products are independent before normalizing. A single absolute product has density $2K_0(u)/\pi$, so integrate the fifth power of its survival function. This gives $\mathbb E\min=0.01939134\ldots$.
* **Three sites.** Jointly measure the commuting words in the two rows below, with 32 joint eigenvalue assignments. The digits denote the spin axes in (1), and zero denotes identity.
  $$
  \begin{array}{l}
  110,\ 540,\ 450\\
  324,\ 234,\ 225,\ 335
  \end{array}
  $$
  Weight the two row **averages** of $s_x(a)z^x/(3/8)^{k(x)}$ by $(0.011,0.989)$.
* **Four sites.** The 256-answer basis simultaneously measures the following three groups.
  $$
  \begin{array}{l}
  1100,\ 1010,\ 0110,\ 1001,\ 0101,\ 0011\\
  1111\\
  3222,\ 2322,\ 2232,\ 3332,\ 2223,\ 3323,\ 3233,\ 2333,\\
  \quad 5444,\ 4544,\ 4454,\ 5554,\ 4445,\ 5545,\ 5455,\ 4555
  \end{array}
  $$
  Give the three row averages weights $(0.0425,-0.0037,0.9538)$, grouping the last sixteen words together. This combines two GHZ tests on disjoint spin planes. The signs on the remaining axis are linked to the two plane assignments. Maximizing each plane separately is optimal for its score alone, but need not produce the pair moments. This gives the gain from mixed orders.

For the last two scores, [the independent check](scripts/spin_validate.py) subtracts the sample optimum of the GHZ group alone and adds back its mean computed by the gap integral. It uses full signed uniform sphere samples. Twelve independent Sobol scrambles of $2^{18}$ points gave ranges $[0.3598890,0.3598898]$ and $[0.3462338,0.3462440]$. These ranges measure variation of numerical estimates, not proven error intervals. For the three leading codes the computed joint spectra were checked against direct complex diagonalization of generic weighted sums of their spin words.

### Reproducing the calculation

Use Python 3 with NumPy and SciPy. For the enumeration and scan also install `igraph==1.0.0`. From the repository root run

```sh
export OPENBLAS_NUM_THREADS=1
python3 scripts/spin_codes.py --output /tmp/codes.json
python3 scripts/spin_support.py /tmp/codes.json /tmp/support.json --power 11
python3 scripts/spin_support.py /tmp/codes.json /tmp/finalists.json --power 15 --seed 993 --initial /tmp/support.json --cutoff .351
python3 scripts/spin_validate.py --power 18 --reps 12
```

## Why the hardest measurements survive at one third

**Paper, without numerical integration.** In fact all three leading measurements in the table have sphere responses throughout the physical interval. For the two-site sign basis, flipping a uniformly random coordinate on a parity mismatch gives average sign agreement $4/5$ at each coordinate, independently of the magnitudes. The capacity per coordinate is therefore at least $(4/5)(3/8)^2=9/80>1/9$.

For the other two measurements use the odd-parity version of GHZ on a plane at each register. Write the two coordinates in that plane as $R_i(\cos\theta_i,\sin\theta_i)$. Choose a sign string $s$ up to global negation, with $s_1=1$, and a sign $b$. On a word using the second direction at the sites in an odd set $Y$ the eigenvalue is
$$
b\,(-1)^{(|Y|-1)/2}\prod_{i\in Y}s_i .
$$
Hence the sum of the corresponding sphere scores equals $b(\prod_iR_i)\sin(\sum_i s_i\theta_i)$. Call $s$ the orientation. The angles are independent uniform and independent of the radii and of the other axes. This holds simultaneously for disjoint coordinate planes by rotational invariance. It does not require the two radii on one site to be independent.

**Checking only the displayed correlations suffices.** Randomly conjugate the simulated answer by a Pauli, applying the same spin signs to the incoming labels. Each spin monomial is a character of the Pauli conjugation group and different words have distinct characters. The joint spectral projectors of a rank-$r$ commuting group are $2^{-r}$ times the sum of its elements weighted by the corresponding eigenvalues. The Pauli average therefore makes each answer uniform and leaves for each active word $x$ only the correlation $\mathbb E[s_x(a)z^x]$, with target $t^{k(x)}$. Inactive words vanish. To equalize the GHZ terms of one plane one may additionally rotate that plane by $\pi/2$ on any even subset of the sites. This acts transitively on the odd subsets and preserves all words outside that plane. It thus suffices to attain the required **sum** per plane and the other specified moments. These averages are performed on the whole response, including the permutation of the outcome labels. A stabilizer refinement which has no additional active words can use independent uniform labels for the extra generators.

**Three registers.** Use the listed three pair words with signs $p_1,p_2,p_3$ and the plane $(2,3)$ on the first two sites, $(4,5)$ on the third. The only compatibility constraint beyond the GHZ signs is $s_1s_2=p_1p_2p_3$. Indeed multiplying $110,540,450$ gives the product of $324,234$, using $\Gamma_1\cdots\Gamma_5=-I$. The GHZ block has three independent commuting generators, and the pairs add two independent generators, giving all 32 choices.

Put $\beta=t/(3/8)$. On each pair take the sign of its coordinate product times an independent random sign of mean $\beta^2$. Each pair then has correlation $t^2$. The product fixes $s_2$, while $s_3$ remains free. Choose $s_3$ to maximize
$|\sin(\theta_1+s_2\theta_2+s_3\theta_3)|$.
Conditional on the non-angular data used so far, the two angles with the two possible signs of $\theta_3$ are independent uniform modulo $2\pi$. This follows from the surjective integer linear map of tori, or by checking every nonconstant Fourier character. The expected maximum is $8/\pi^2$. With $b$ chosen to make the sine nonnegative the mean sum is $(3\pi/16)^3\,8/\pi^2$, which exceeds $4/27$. Independently attenuate $b$ by multiplying by a random sign of suitable mean in $[0,1]$ to give exactly $4t^3$. This does not change the pair signs.

**Four registers.** Use the planes $(2,3)$ and $(4,5)$ with orientations $s,u$ respectively. Write $r_i=s_i u_i$. The signs of the six pair words on axis one are $r_i r_j$ and the sign of $1111$ is $\prod_i r_i$. To see this, multiply the two single-second-direction words at $i,j$ in the first plane, then the corresponding two in the other plane. The result at both sites together is $\Gamma_1\otimes\Gamma_1$ since the two local orders are reversed in both planes. Pair products then give the four-site word. Each plane independently permits all eight orientations and both overall signs. Indeed each contributes four commuting generators, and these eight are independent since the four axes numbered two through five are binary independent at every site.

First choose $\tilde r_i$ as the sign of $z_{i1}$ times an independent sign of mean $\beta$. Put $r_i=\tilde r_i\tilde r_1$. This gives exactly all six pair correlations and the four-site correlation. For each orientation $s$ set $u_i=r_i s_i$, so these correlations remain unchanged. Restrict $s$ to the four rows of a Hadamard matrix with first column all ones. For each row consider the two angles
$$
\sum_i s_i\theta_i,\qquad \sum_i s_i r_i\phi_i
$$
in the two planes. Conditional on $r$ and the radii, the eight angles are independent uniform modulo $2\pi$. Each of the two integer matrices has full rank and the two input angle vectors are independent.

Choose the row maximizing the average of the two absolute sines, and choose the two overall signs to make the two scores nonnegative. By exchange symmetry both planes have the same expected absolute sine $C$, independently of the radii. For a uniform angle the distance to the nearest peak of the absolute sine is uniform on $[0,\pi/2]$. Let $L$ be the smallest sum of squares of these distances over the four independent pairs. Then $C\ge 1-\mathbb E L/4$ by $\cos x\ge1-x^2/2$. For $0\le x\le\pi^2/4$ the probability $\Pr(L>x)$ equals $(1-x/\pi)^4$ by the area of a quarter disk. For the rest of the interval up to $\pi^2/2$ it is at most $(1-\pi/4)^4$. Integrating gives
$$
C\ge 1-\frac{\pi}{20}-\frac{\pi^2}{16}(1-\pi/4)^4>0.841 .
$$
Consequently the sum in each plane has mean at least $(3\pi/16)^4 C>8/81$, exactly the margin needed for $8t^4$ throughout the physical interval. Attenuate both overall signs to the desired level. The elementary bounds $3.14<\pi<22/7$ suffice for both strict comparisons.

Thus the pair and four-site constraints consume some of the choice of GHZ orientations, but four independent angle pairs still suffice. This explains why the mixed score improves the numerical crossing only slightly and why its improvement does not put it below $1/3$.

## Certificate at one third for the whole stabilizer scan

**Computer-assisted, outside Lean.** Every Pauli stabilizer basis on one through four registers has an exact product-sphere response at $t=1/3$. The same prior works for all these bases. Coarse graining is free, and replacing each label independently with a fresh label with probability $1-3t$ gives any smaller nonnegative strength. There is no certification here of arbitrary measurements at these lengths.

Run the [separate replay](scripts/spin_replay.py) with Python assertions enabled and `igraph==1.0.0` from the project root.

```sh
python3 scripts/spin_replay.py
```

It uses the [saved data](scripts/data/spin_stabilizers.json), with no LP, numerical integration or search needed. The graph routines propose permutations. The replay checks that the permutations used preserve the site partition and act on the actual words as required. For each listed basis it checks both neighboring Lagrangians through every hyperplane up to verified symmetries. Given a hyperplane, add a vector outside the original Lagrangian commuting with the hyperplane, with or without adding one fixed complementary generator of the original Lagrangian. These are exactly the other two extensions. Connectivity therefore suffices for coverage without relying on an orbit count. The numbers of neighbor checks at the four sizes were 4, 46, 802 and 76,660.

For each representative, the visible nonzero spin words are partitioned into components spanning a direct sum over the binary field. Choices of joint eigenvalues on those components can be combined, since they specify a character on independent subspaces after division by any one valid eigenvalue assignment. Extend to the remaining generators and use the Pauli average described above. Thus only the individual word correlations in each component have to be constructed. The replay computes the eigenvalue signs by multiplying physical two-qubit Paulis, independently of the Clifford multiplication in the search.

Here is how the integer data give responses on the continuous sphere.

1. Use the signs of the five coordinates at each site. To decide on a joint eigenvalue assignment one may reduce the signs to their common parity sign by an even flip, undoing it on the assignment by Pauli conjugation. The parity signs are independent and fair. If two residual sign patterns on the words differ by a spectral character, multiplying the answer by that character transports any choice from one to the other. Keep one pattern per equivalence class, checking that the class sizes agree.
2. At a site, optionally compare disjoint pairs of coordinate magnitudes. Conditional on which is larger their means are $(3/8)\sqrt2$ and $(3/8)(2-\sqrt2)$. Indeed $\max(|x|,|y|)=(|x+y|+|x-y|)/2$ and the sphere is rotation invariant. The comparison is fair, and swapping a disjoint pair leaves each of these two magnitudes unchanged. Signs, other pair comparisons and unused coordinates introduce no further bias. Flip the reported comparison independently with probability $(1-12/(29(\sqrt2-1)))/2$, which is nonnegative since $41^2<2\cdot29^2$. The means conditioned on the report are now $(3/8)$ times $41/29$ and $17/29$. Uncompared coordinates retain their absolute mean $3/8$.
3. A rule in the data selects one actual joint eigenvalue assignment on each equally likely branch of these reported comparisons and residual parities. With the common scale $(3/8)^{k(x)}$ divided out, the resulting correlations are rational, by independence across sites. Average over verified symmetries of the component for equal correlations within each orbit. Use the listed rule weights in units of $10^{-11}$.
4. For any remaining normalized error on a word $x$, spend its absolute value of probability mass. On this part choose a uniform assignment subject to $s_x$ agreeing with the sign of the monomial, reversed for a negative error. This supplies $+1$ or $-1$ on that coordinate and zero on all the others, since two distinct nonzero words are binary independent. The target per word is $(8/9)^{k(x)}$. Any unspent mass uses a uniform answer.

The replay checked all 184 components. The largest total mass, including the repairs, was $328000000035967/328050000000000<1$. The [generator](scripts/spin_certify.py) uses column generation to find a small set of rules and rounds the weights, with the residual paid as in step 4. It is not part of the replay.

## Search outside stabilizer bases

**Numerical only.** [Logical-qubit search](scripts/spin_logical.py) leaves one logical qubit free after measuring $2n-1$ commuting Pauli generators. Inside each sector it takes the same rotated binary, trine or tetrahedral measurement in a chosen logical frame. For fixed scores the optimal orientation is a rectangular orthogonal Procrustes problem, solved by a singular value decomposition. We minimized the ratio in (1) over the sector-covariant coefficients while reoptimizing this orientation. This searches both the POVM and the score. It does not optimize over all choices of logical frame or over different rotations conditional on the sector.

There were 8, 137 and 13,283 symmetry representatives examined with two or more visible logical axes. At four registers I ran both binary and trine choices for all 13,283. In a first version an apparent crossing at 0.326 came from fitting terms common to all outcomes on an undersampled set of signs. Re-evaluating the score gave about 0.382. The final runs project out the common terms and randomize signs separately. After fitting I screened with fresh labels, then [retested](scripts/spin_retest.py) the top eight of each arity with four batches of $2^{17}$ labels each. The strongest trines in these retests crossed near 0.375, 0.362 and 0.348. No improvement over the leading stabilizer scores was resolved. In particular the strongest two-register binary candidate mixed logical axes whose product generates an ordinary plane rotation on a single register.

[Pauli rotations](scripts/spin_rotate.py) also checked the perturbation directions of the leading basis at each size. There were 7, 239 and 271 generator orbits outside the stabilizers, covering 240, 4,032 and 65,280 generators. This search kept the old coefficients and optimized extra terms at a trial angle of 0.55 radians on the logical Bloch sphere, then adjusted the angle and retested the difference from the reference. Directions without a visible new anticommuting term or without a positive reference contribution were skipped. This restricted perturbation test supplied no stronger violation. Neither this nor the other searches establishes optimality outside stabilizers.

To reproduce the numerical scans after the enumeration, use

```sh
python3 scripts/spin_logical.py /tmp/codes.json /tmp/log2.jsonl 2 --power 13 --arity 2 3 4 --starts 4
python3 scripts/spin_logical.py /tmp/codes.json /tmp/log3.jsonl 3 --power 11 --starts 2
python3 scripts/spin_logical.py /tmp/codes.json /tmp/log4.jsonl 4 --power 9 --iters 28 --check 12
for n in 2 3 4; do python3 scripts/spin_retest.py /tmp/log$n.jsonl; done
python3 scripts/spin_rotate.py /tmp/codes.json /tmp/rotations.jsonl
```
