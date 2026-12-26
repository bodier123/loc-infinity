# Breaking the independent-sphere model

This is a steering obstruction for the spin family with a quantum response on Bob. It does not give a Bell violation against unrestricted response tables.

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
