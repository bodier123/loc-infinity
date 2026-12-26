# What a first failure for honest Bob would require

**Paper.** Consider the [score test](HONEST.md#what-is-being-optimized). Let $s=5t>1$ and
$R_s(z)=I+s\sum_j z_j\Gamma_j$ on one register. Write $R=R_1$ and $\tau$ for trace divided by the dimension of the space indicated. Consider a failing measurement of *minimal length at that strength*, with any strict separating scores. The conclusions concern every individual register and every fixed set of registers. All other registers can be arbitrarily entangled in the measurement.

For the original $n$ sites write
$$
H(z)=h(z)I-\sum_a f_a(z) M_a,\qquad h(z)=\max_a f_a(z).
$$
Pointwise $H$ is positive semidefinite. Its integral paired with the product of $R_s$ is strictly negative, by the moment identities. For any nonempty set $S$ of sites, integrate out the others by pairing them with their $R_s$, using normalized partial trace. Call the matrix on the remaining registers $H_S(z_S)$. Then
$$
H_S(z_S)\succeq0,\qquad
\mathbb E\tau\left[H_S\bigotimes_{i\in S}R_s(z_i)\right]<0.
\tag{1}
$$
Indeed testing the first assertion on a unit vector on $S$ gives exactly the shorter score inequality with those labels fixed and the POVM compressed on that vector. For $S$ equal to all sites this just uses positivity of $H$. The second assertion follows by integrating in either order.

Divide each $H_S$ by its own $\mathbb E\tau H_S>0$. Write the normalized matrix as $gI-V$, where $g$ is its normalized trace and $V$ is traceless. The scalar $g$ is nonnegative with mean one, and $V$ is multiaffine in the remaining sphere coordinates. The common maximum term is removed by taking the traceless part.

## A single register

Set $Z=z\cdot\Gamma$ and
$$
c=\mathbb E\tau(ZV),\qquad
d^2=\mathbb E\tau((V-cZ)^2).
$$
For every site independently,
$$
1/s<c\le 1,\qquad
(1-\sqrt{3/5})d^2\le \sqrt{48}\sqrt{c^2+d^2}\,(1-c),\qquad
\mathbb E|g-1|\le 2(1-c)+d .
\tag{2}
$$
Thus any sequence of first failures approaching $1/5$ has $V\to Z$ uniformly and $g\to1$ in mean absolute value, with estimates independent of the length. Full use of all five directions is forced in this limit.

To prove the bounds put $q=\tau(RV)$. Since $R$ is positive with normalized trace one, $q\le\lambda_{\max}(V)\le g$, and $\mathbb E q=c$. This and (1) give the first inequality. The variance bound for a real random variable in an interval applied to the spectral measurement of $V$ in $R/4$ gives
$$
\tau(RV^2)-q^2\le
(\lambda_{\max}(V)-\lambda_{\min}(V))(g-q).
$$
The range of eigenvalues is at most $\sqrt{8\tau(V^2)}$. For an affine function on $S^4$ its supremum norm is at most $\sqrt6$ times its $L^2$ norm, also with Hilbert space values. Use the orthonormal functions $1,\sqrt5 z_j$ and Cauchy–Schwarz. This gives the right side of the middle estimate of (2) as an upper bound on the mean variance.

For the lower bound decompose $V=(a+Bz)\cdot\Gamma+W(z)$ in the trace-orthonormal basis consisting of the five spins and the ten Hermitian matrices $\mathrm i\Gamma_j\Gamma_k$ with $j<k$. Here $W$ uses just the latter ten. Products of one through four distinct spins have trace zero, by anticommutation. The two parts have no mixed term in the variance, since the anticommutator of a spin with a basis matrix of the second kind is either zero or proportional to a product of three distinct spins. Only the first part contributes to $q$.

* For the spin part the variance is $\|a+Bz\|^2-(z\cdot(a+Bz))^2$. Here $c=\mathrm{Tr}(B)/5$. Its mean is at least
  $\frac45\|a\|^2+\frac57\mathbb E\|(B-cI)z\|^2$.
  Use $\mathbb E(z^T Dz)^2=2\|\mathrm{sym}(D)\|_{\mathrm{HS}}^2/35$ for traceless real $D$ by the sphere fourth moments.
* Write $W=W_0+\sum_j z_j W_j$ and use the norm $\|W_j\|^2=\tau(W_j^2)$. Its contribution is
  $$
  \|W_0\|^2+\tfrac15\sum_j\|W_j\|^2+
  \tfrac25\sum_j \tau\left(\tfrac12\{\Gamma_j,W_0\}W_j\right).
  $$
  Half the anticommutator with $\Gamma_j$ kills the basis elements containing $j$. It carries the other six isometrically to signed basis elements, by the five-spin product identity. Summing its squared norms over $j$ gives $3\|W_0\|^2$. Cauchy–Schwarz bounds the magnitude of the last term by $\sqrt{3/5}$ times the first two together.

This proves the middle inequality. Finally $\mathbb E|q-c|\le d$ by Cauchy–Schwarz applied to $Z$ and $V-cZ$, and $g-q$ has mean $1-c$. This proves the last estimate.

## The condition on overlapping sets

Fix $k=|S|$. The normalized $H_S$ satisfies
$$
0\le\mathbb E\tau\left[H_S\bigotimes_i R(z_i)\right]\le(s-1)(1+s)^{k-1}.
\tag{3}
$$
The two products of matrices in (1) and (3) diagonalize together. On the all-plus subspace the eigenvalue of the first is at least that of the second. Elsewhere its negative part is at most the right side of (3) and the second vanishes.

For any sequence of these first failures with $s\downarrow1$ and a choice of $k$ sites for each, the normalized $H_S$ have a subsequence converging in $L^1$ to a positive multiaffine matrix $H_*$ with mean normalized trace one satisfying
$$
H_*(z)\bigotimes_{i=1}^k R(z_i)=0\qquad\text{for every }z .
\tag{4}
$$
Indeed $\mathbb E\tau|V|\le2$, so the multiaffine $V$ have a uniformly convergent subsequence by finite dimensionality. The nonnegative difference $g-\tau(V\bigotimes_i R(z_i))$ tends to zero in $L^1$ by (3). Thus $H_*=qI-V_*$ for the limiting $V_*$ and $q=\tau(V_*\bigotimes_i R(z_i))$. Positivity and (4) follow by continuity, full support and the zero trace pairing of two positive matrices.

To check multiaffinity of $q$, fix all but one position. The trace formula makes $q$ quadratic at most. By (4) each $z_j q$ is also quadratic at most, by inserting $\Gamma_j$ at this position in the trace formula for $q$ and using $\tau(\Gamma_jR(z))=z_j$. Hence the even part of $q$ times the vector $z$ is a linear function of $z$. A linear map taking every vector to a multiple of itself is scalar, so the even part is constant. This proves the claim at each position.

In particular (4) forces the form
$$
H_*(z)=\sum_{i=1}^k C_i(z_{-i})(I-Z_i),
\qquad Z_i=z_i\cdot\Gamma\ \text{on site }i ,
\tag{5}
$$
with multiaffine matrix coefficients. For one site the kernel of right multiplication by $R(z)$ on affine matrices consists exactly of $C(I-Z)$, by comparing the odd parts and then using $Z^2=I$. For the tensor product of these linear maps the kernel is the sum of the subspaces with at least one kernel factor, by choosing complementary subspaces. The $C_i$ need not be positive.

## Where this line stops

Even all the positivity and contraction constraints in (1) together admit a simple false lead. Fix $0<b\le1$ and $1<\lambda<(1+sb)/(1+b)$. On every nonempty $S$ take the unnormalized matrices
$$
H_S(z_S)= I-\lambda\bigotimes_{i\in S}\frac{I+b Z_i}{1+sb}.
$$
They are positive, integrating out any one position against $R_s$ removes that factor, and the final scalar is $1-\lambda<0$. Their normalized limits obey (2)–(5). The same expression on **all** $n$ positions has not been realized as $hI-\sum_a f_a M_a$. The last requirement involves a *single* measurement and its collection of multiaffine scores. Pointwise positivity does not supply it. Thus the smaller tests alone leave a gap at every $s>1$.
