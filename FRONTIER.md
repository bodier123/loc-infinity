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

## How to test a multiaffine proposal

If $H$ itself is multiaffine, the exact additional condition for a realization, up to a positive overall scale, is a finite decomposition
$$
H(z)=\sum_a g_a(z)N_a,\qquad g_a\ge0\ \text{multiaffine},\qquad N_a\succeq0 .
\tag{6}
$$
Indeed $hI=H+\sum_a f_aM_a$ must be multiaffine too. Take $g_a=h-f_a$. Conversely scale the $N_a$ down to a sub-POVM, add its complement and use scores $-g_a$ and zero for the complement.

Write $\Psi_t^{\otimes n}g=\sum_x t^{k(x)}c_x\Gamma_x$ for $g(z)=\sum_x c_x z^x$. Integrating (6) in the original pairing gives $\sum_a\tau(N_a\Psi_t^{\otimes n}g_a)$. A negative value requires a **single** nonnegative $g$ with a negative eigenvalue in its image. Conversely such a $g$ gives a binary measurement with one negative score $-g$ on the corresponding projector and the other score zero. I call the absence of such a failure *scalar positivity*. A general separating tuple of scores can have a maximum that is not multiaffine, as in [the random basis proof](LIMIT.md).

### A sharp coefficient bound

For $0\le u\le1/4$ and nonnegative multiaffine $g$,
$$
\|g\|_u^2:=\sum_x u^{k(x)} c_x^2\le (1+u)^n(\mathbb E g)^2 .
\tag{7}
$$
Equality holds for products of $1+v_i\cdot z_i$ with all $v_i$ unit. To prove this write $g=a+z\cdot b$ at one site with the other sites implicit, $m=\mathbb E a$ and $K=(1+u)^{n-1}$. The case of no sites is immediate. The norm is invariant under rotations of the axes. Arrange $\mathbb E b_j=0$ for $2\le j\le5$. Since $a\pm b_j$ are nonnegative, the inductive bound and the parallelogram identity imply
$$
\|a\|_u^2+\|b_j\|_u^2\le K m^2 \quad (2\le j\le5).
$$
For the first coordinate use the triangle inequality on the half difference of $a+b_1$ and $a-b_1$ to get $\|b_1\|_u\le\sqrt K\,m$. Now
$$
\|g\|_u^2\le (1-4u)\|a\|_u^2+5uKm^2\le (1+u)Km^2.
$$

For any density matrix $\sigma$, the coefficients $v_x=\mathrm{Tr}(\sigma\Gamma_x)$ themselves define a nonnegative multiaffine polynomial of mean one, by testing $\sigma$ against the product of $R(z_i)$. Applying (7) twice and Cauchy–Schwarz gives the sharp estimate
$$
\|\Psi_t^{\otimes n}g\|_{\rm op}\le (1+t)^n\,\mathbb E g\qquad (0\le t\le1/4).
\tag{8}
$$
This applies to all lengths and all nonnegative scores. The estimate controls the magnitude. It cannot rule out a small negative eigenvalue.

## Pairing two copies of a putative scalar failure

**Paper.** Suppose scalar positivity at $t$ holds on $2m$ sites. Then it holds on $m+1$ sites with $m$ strengths equal to $t$ and the remaining one equal to **any** $u\in[0,1/\sqrt5]$.

Take a nonnegative score $g(z,y)=a(y)+z\cdot b(y)$ with $m$ sphere points in $y$. Increase $a$ by a positive constant if needed and pass to the limit at the end. Let
$$
A=\Psi_t^{\otimes m} a,\qquad B_j=\Psi_t^{\otimes m} b_j,\qquad
C_j=A^{-1/2} B_j A^{-1/2}.
$$
Positivity on $m$ sites follows by padding, so $A$ is positive definite after regularization. The two scores
$$
a(y)a(y')\ \pm\sum_j b_j(y)b_j(y')
$$
are nonnegative by $a\ge\|b\|_2$. Reflect the second set of sphere points in the coordinates of the imaginary spin matrices, so its images are complex conjugated. Apply the assumed $2m$-site positivity and conjugate by $A^{-1/2}\otimes\overline{A^{-1/2}}$. This gives
$$
\left\|\sum_j C_j\otimes\overline{C_j}\right\|_{\rm op}\le 1 .
$$
For Hermitian $U_j,V_j$ use
$$
\left\|\sum_j U_j\otimes V_j\right\|_{\rm op}^2\le
\left\|\sum_j U_j\otimes\overline{U_j}\right\|_{\rm op}
\left\|\sum_j V_j\otimes\overline{V_j}\right\|_{\rm op}.
\tag{9}
$$
In fact, for a unit vector in Schmidt form $\sum_r\sqrt{p_r}\,e_r\otimes f_r$, apply Cauchy–Schwarz to its expectation, with weights $\sqrt{p_rp_s}$ on the matrix entries indexed by $j,r,s$. The two sums of squares are the expectations on $\sum_r\sqrt{p_r}\,e_r\otimes\bar e_r$ and $\sum_r\sqrt{p_r}\,f_r\otimes\bar f_r$ respectively. Taking the supremum proves (9).

With $U_j=\Gamma_j$ the first factor is five by the triangle inequality and the maximally entangled vector. Thus $\|\sum_j\Gamma_j\otimes C_j\|_{\rm op}\le\sqrt5$. Undoing the normalization gives positivity of $I\otimes A+u\sum_j\Gamma_j\otimes B_j$ as claimed.

In particular a first scalar failure with $u=t=21/100$ would force the norm for the $C_j$ in (9) to exceed $1/(5t^2)=2000/441$. The regularization can be small enough to keep the original strict failure. This amplifies the discrepancy relative to $A\otimes\bar A$ but duplicates the remaining sites, including any previously enhanced ones. It provides no induction to raise every strength above $1/5$.
