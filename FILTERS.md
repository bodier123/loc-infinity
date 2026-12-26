# What random bases after filters can detect

**Paper.** The random-basis argument in [LIMIT.md](LIMIT.md) can start with any instrument, including one acting on a large entangled block. Here is an all-length constraint and a limit on using it. If the starting filters act one register at a time, the constraint holds at least through
$$
t_0=18/85>21/100>1/5 .
$$
This includes filters using all five axes, even when the matrix scores couple all registers. The proof gives Hermitian matrices of controlled Hilbert–Schmidt norm. They need not be positive. The result limits the exponent comparison used to find a measurement. It does not prove locality of the resulting measurements.

## A comparison forced by all lengths

Use a block of $m$ sites, $D=4^m$, spin words $\Gamma_x$ and multi-indices as in [the sphere test](HONEST.md#what-is-being-optimized). Let the finite list of filters be matrices $K_j:\mathbb C^{r_j}\to\mathbb C^D$ with
$\sum_j K_j K_j^*=I_D$. For a positive measurement effect $E$ in the output space of filter $j$, the corresponding original effect is $K_j E K_j^*$. For any Hermitian matrix scores $B_j(z)=\sum_x z^x B_{jx}$ of sizes $r_j$ put
$$
L=\frac1D\sum_{j,x}t^{k(x)}\mathrm{Tr}\big(K_j^*\Gamma_x K_j B_{jx}\big),\qquad
H=\mathbb E_z\max_j\|B_j(z)\|_{\mathrm{HS}}.
$$
The norm uses ordinary trace. If honest Bob works at every length then
$$
L\le H. \tag{1}
$$
A strict reversal constructs failing joint measurements at every sufficiently large multiple of $m$.

**Proof.** Suppose $L>H$. Pad all the filters with zero columns and the scores with zero rows and columns to one common dimension $r$, as large as needed so that
$$
|L_0|<L,\qquad
L_0=\frac1{Dr}\sum_{j,x} t^{k(x)} \mathrm{Tr}(K_j^*\Gamma_x K_j)\mathrm{Tr}(B_{jx}).
$$
Padding keeps $L,H$ fixed. On $N$ blocks first apply the product instrument. Given its word $J$, measure in a Haar random orthonormal basis of the output of dimension $d=r^N$. For each basis vector $v$ use the real score
$$
v^* B_J(z)v-\mathrm{Tr}(B_J(z))/d,\qquad B_J(z)=\bigotimes_{i=1}^N B_{j_i}(z_i).
$$
Here $z_i$ is an entire block. Every filter outcome and every basis answer is included. For a full Haar basis and fixed $A,B$,
$$
\mathbb E\sum_v (v^*A v)(v^*B v-\mathrm{Tr}(B)/d)
=\frac{\mathrm{Tr}(AB)-\mathrm{Tr}(A)\mathrm{Tr}(B)/d}{d+1}
$$
by the second moment of a random projector. Apply this to each coefficient, taking $A$ to be the filtered spin word. The expected quantum score is $(L^N-L_0^N)/(d+1)$.

At a fixed sphere word the centered matrices all have Hilbert–Schmidt norm bounded by $\prod_i\max_j\|B_j(z_i)\|_{\rm HS}$. The [Gaussian exponential moment estimate](LIMIT.md#the-maximum-over-all-answers) applies to each basis vector using a common independent radius. If there are $\ell$ filters, the expected maximum is at most
$$
\frac{2(N\log(\ell r)+1/4)}{d} H^N
$$
after sphere averaging. If the norm bound vanishes all scores are zero there. The quantum score eventually wins in expectation and hence for some fixed collection of bases. This proves (1).

### Matrix responses

For fixed filters, (1) for every choice of scores is equivalent to existence of measurable Hermitian $V_j$ with
$$
\sum_j\|V_j(z)\|_{\rm HS}\le 1,\qquad
\mathbb E_z z^x V_j(z)=D^{-1}t^{k(x)} K_j^*\Gamma_x K_j.
\tag{2}
$$
Indeed the linear functional on score tuples extends with norm at most one to $L^1$ of the direct sum with maximum Hilbert–Schmidt norm. Its dual uses the sum of those norms. In the other direction integrate the trace pairing. In particular the rank-one filters already include the original probability problem, since their constant moments sum to one. The use of this comparison is that a single **matrix** violation, without finding an optimal basis or even specifying its size in advance, suffices to generate ordinary scalar violations.

## Why filters acting on separate registers have a floor

Take arbitrary one-register filters and choose a singular vector basis on the output of each. The nonzero columns within filter $j$ now have form $2\sqrt{w_i}\,e_i$ with orthonormal $e_i$ within that filter. Use separate indices for columns across the list of filters. Thus $\sum_i4w_i|e_i\rangle\langle e_i|=I_4$. Put $u_i=\langle e_i,\Gamma e_i\rangle$. These are unit vectors with weighted mean zero. In fact for a ququart vector written as two qubit vectors $(a,b)$ the first two coordinates have total square $4|a^*b|^2$ and the other three give the squared length of the difference of their unnormalized Bloch vectors. The sum is $(\|a\|^2+\|b\|^2)^2$ by the Pauli trace identities.

Write $x_i=u_i\cdot z$. Use the [single-register probabilities](SPIN.md#single-register-margin) at $9/35$ mixed with the baseline $w_i(1+x_i)$ at $1/5$. Take weight $7/34$ on the former. At $t_0=18/85$ this gives probabilities $p_i$ with
$$
\mathbb E p_i=w_i,\qquad \mathbb E z p_i=t_0 w_i u_i,\qquad
p_i(z)\ge \frac{27}{34}w_i(1+x_i).
\tag{3}
$$
Use these for the diagonal entries of $V_j$.

For two distinct columns $i,k$ of the same filter write $v=\langle e_i,\Gamma e_k\rangle\in\mathbb C^5$. Both its real and imaginary parts are orthogonal to $u_i,u_k$. They are mutually orthogonal and have equal length
$r_*=\sqrt{(1-u_i\cdot u_k)/2}\le 1$. Indeed $u_i\cdot\Gamma$ has eigenvalue one on $e_i$ by its norm and expectation, and similarly for $k$. This proves the first orthogonality. Now apply the unit-vector identity to $(e_i+\exp(\mathrm i\theta)e_k)/\sqrt2$ for all $\theta$. The length of $\mathrm{Re}(\exp(\mathrm i\theta)v)$ must be $r_*$ for every angle, proving the rest.

If $v=0$ set that entry to zero. Otherwise take orthonormal coordinates $z_1,z_2$ along the two parts, so $z\cdot v=r_*(z_1+\mathrm i z_2)$. Define
$$
R=(z_1^2+z_2^2)^{1/2},\qquad
W=\sqrt{(1+x_i)(1+x_k)},\qquad b=\mathbb E R W .
$$
There is a uniform bound $b\ge 8/15$. To see this, average $W$ at $z$ and $-z$. Their sum is at least $\sqrt{1-x_i^2}+\sqrt{1-x_k^2}$, since the difference factors as
$$
(\sqrt{1+x_i}-\sqrt{1-x_k})(\sqrt{1+x_k}-\sqrt{1-x_i})\ge0 .
$$
Given $x_i$, the mean of $R$ is $\frac23\sqrt{1-x_i^2}$. The remaining direction is uniform on $S^3$ and the squared fraction in a two-plane is uniform on $[0,1]$. Hence $\mathbb E R\sqrt{1-x_i^2}=(2/3)(1-1/5)=8/15$, and the same holds for $k$.

Use the entry
$$
(V_j)_{ik}=\sqrt{w_iw_k}\frac{2t_0r_*}{b}W\frac{z_1+\mathrm i z_2}{R}
$$
and its complex conjugate in the reversed position, setting the quotient to zero at $R=0$. Rotation in that plane gives mean zero and first moment $t_0\sqrt{w_iw_k}\,v$. Since $2t_0/(8/15)=27/34$, (3) gives
$$
|(V_j)_{ik}|^2\le p_i p_k .
$$
Take zero rows and columns for null singular values. Every two-by-two principal submatrix in the chosen basis is positive semidefinite. Summing the entry bounds gives $\|V_j\|_{\rm HS}\le\sum_{i\ \text{in}\ j}p_i$. This proves (2) on one register, undoing the basis changes at the end. Mixing with the constant means gives all smaller nonnegative strengths.

### Arbitrary lengths

For a product instrument take tensor products of these matrix responses. Norms multiply and the sum of the products is at most one at each word. Moments multiply by independence. The same argument permits choosing the next filter list from earlier filter outcomes, by summing from the leaves of the decision tree. No product assumption on the score matrices is needed. Thus even coupling all registers in the scores cannot reverse (1) for these instruments at $21/100$.

The construction cannot in general make every $V_j$ positive. For the single filter $K=I_4$, positivity would give
$$
5t=\mathbb E\mathrm{Tr}((z\cdot\Gamma)V(z))\le\mathbb E\mathrm{Tr} V(z)=1 .
$$
For filters on an **entangled block**, the orthogonal column pairs no longer have the one-register geometry used in (3). Extending (2) to every such block remains open.
