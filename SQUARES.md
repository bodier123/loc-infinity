# Turning a sum of squares into one failing score

**Paper.** The construction uses arbitrary lengths. It gives a binary measurement with scores zero and $-g$, $g\ge0$, above $1/(1+2\sqrt2)=0.261203\ldots$ by the [complex argument](#complex-coefficients-give-a-stronger-test). This is a different obstruction from [the stronger numerical bound using many answers](LIMIT.md). Here even the image of a **single nonnegative multiaffine function** acquires a negative eigenvalue. The real linear construction below has an exact limit of $1/\sqrt{13}$ regardless of how many registers it couples.

## Amplification

Write $\Omega=\Psi_t^{\otimes m}$ for the spin substitution on a block of $m$ sites. Let $a,c,b_1,\ldots,b_p$ be real multiaffine functions of the sphere points on this block with
$$
a,c\ge0,\qquad \sum_j b_j^2\le ac .
$$
Write $A=\Omega a$, $C=\Omega c$, $B_j=\Omega b_j$, and suppose $A$ is positive definite. A necessary condition for scalar positivity at **all** lengths is
$$
\sum_j B_j A^{-1} B_j\preceq C. \tag{1}
$$
A strict violation gives failing binary measurements at every sufficiently large multiple of $m$.

First consider a list of $q$ real functions $d_j$ with $\sum_j d_j^2\le h^2$ for a nonnegative multiaffine $h$. Take all the $d_j$ multiaffine and $H=\Omega h$ positive definite. Let $D_j=H^{-1/2}(\Omega d_j)H^{-1/2}$. Suppose there is a unit vector $v$ with
$$
\beta=\sum_j \|D_jv\|^2>1 .
$$
In a fixed real space of dimension $L=2^q$ with orthonormal basis indexed by subsets of $\{1,\ldots,q\}$, use
$$
U_j e_S=(-1)^{|\{i\in S:i<j\}|}e_{S\mathbin{\triangle}\{j\}} .
$$
The $U_j$ are symmetric involutions and anticommute in distinct indices, since only the lower index changes the higher one's sign. Thus $\|\sum x_j U_j\|_{\rm op}=\|x\|_2$.

On $N$ independent blocks take independent uniform signs $\epsilon_{ij}$ for block $i$ and component $j$. For each basis index $S$ put
$$
f_S(z)= e_S^T\left(\prod_{i=1}^N \sum_{j=1}^q
\epsilon_{ij}d_j(z_i) U_j\right)e_\varnothing .
$$
Here $z_i$ denotes a whole block. This function is multiaffine and $|f_S|\le\prod_i h(z_i)$. The image of $f_S$ after congruence by $(H^{-1/2})^{\otimes N}$ is
$$
Y_S=\sum_{j_1,\ldots,j_N}
(e_S^T U_{j_1}\cdots U_{j_N}e_\varnothing)
\left(\prod_i\epsilon_{i j_i}\right)
\bigotimes_i D_{j_i}.
$$
It is Hermitian. The sign expectation kills all distinct pairs of words. Summing over $S$ gives one for the squared real coefficient of each word by orthogonality. Consequently
$$
\mathbb E_\epsilon\sum_S\|Y_S v^{\otimes N}\|^2=\beta^N .
$$
As soon as $\beta^N>L$, some **fixed** signs and some $S$ give $\|Y_S\|_{\rm op}>1$. One of $\prod_i h(z_i)\pm f_S(z)$ has a negative eigenvalue in its image, since after congruence that image is $I\pm Y_S$. This gives a nonnegative score polynomial $g$ with the required failure. Measure the projector on a negative eigenvector and its complement, using scores $-g$ and zero. The sphere maximum vanishes identically while the quantum score is strictly positive. Neither the signs nor the measurement depend on the sampled sphere points.

For (1) use $\delta>0$ and
$$
h=a+\delta c,\qquad (d_j)_j=(a-\delta c,\ 2\sqrt\delta\, b_1,\ldots,2\sqrt\delta\, b_p) .
$$
The scalar hypotheses give the squared norm bound. For sufficiently small $\delta$, $H=A+\delta C$ is positive definite. The matrix difference before the final congruence is
$$
\sum_j(\Omega d_j)H^{-1}(\Omega d_j)-H
=4\delta\left(\sum_j B_j H^{-1}B_j-C+\delta C H^{-1} C\right).
$$
If (1) fails, a fixed vector gives a positive expectation in the parentheses for all sufficiently small $\delta$, by continuity. Congruence then gives $\beta>1$ as required.

## An explicit obstruction

Use $b_j=z_j+w_j$ on two sites, $a=\|z+w\|^2=2+2z\cdot w$ and $c=1$. Reflect the imaginary axes on the second site so the two sets of spin operators are $\Gamma_j$ and $\overline{\Gamma_j}$. With $v$ the normalized maximally entangled vector put $v_j=(\Gamma_j\otimes I)v$. Then
$$
B_j v =2t v_j,\qquad
A v_j=2(1-3t^2)v_j.
$$
In fact each $\Gamma_k\otimes\bar\Gamma_k$ fixes $v$, and anticommutes with the first factor $\Gamma_j$ when $k\ne j$. Thus its sign on $v_j$ is positive once and negative four times. Also $A\succ0$ throughout the physical interval, for instance by the triangle bound $2(1-5t^2)>0$. Hence (1) would require
$$
1\ge\sum_j\langle B_jv,A^{-1}B_jv\rangle=\frac{10t^2}{1-3t^2}.
$$
It fails for every $t>1/\sqrt{13}$ in that interval. Extra idle registers may always be appended.

## Why more linear terms cannot do better

Let $b=b_0+\sum_i T_i z_i$ take values in any real Euclidean space of dimension $p$, with $a=\|b\|^2$ multiaffine on the sphere product and $c=1$. Here $i$ indexes sites. Necessarily $T_i^T T_i=s_i^2 I_5$, since the quadratic form in that site's variable must be constant on its unit sphere. Write $S=\sum_i s_i^2$. By the Clifford relations the images obey
$$
A=\sum_j B_j^2+(1-5t^2)S I .
$$
The terms on distinct sites and the linear and constant terms agree in the two expansions. On a single site the classical contribution $s_i^2$ becomes $5t^2s_i^2$ in the sum of matrix squares.

For arbitrary complex vectors $u_j$ in the quantum space,
$$
\left\|\sum_j B_j u_j\right\|^2-\sum_{j,k}\|B_k u_j\|^2
=\sum_{j,k}\langle u_j,[B_j,B_k]u_k\rangle
-\frac12\sum_{j,k}\|B_k u_j-B_j u_k\|^2 .
$$
The commutator matrix on the right is a sum of one-site contributions. The matrix $([\Gamma_j,\Gamma_k])_{jk}$ equals $2(GG^*-I)$ for the column operator $G$ with entries $\Gamma_j$. Since $G^*G=5I$ this matrix is bounded above by $8I$. Each contribution is a congruence by $tT_i$ tensored with the identity, hence bounded above by $8t^2s_i^2 I$. Therefore
$$
\left\|\sum_j B_j u_j\right\|^2
\le \sum_j\langle u_j,A u_j\rangle
+(13t^2-1)S\sum_j\|u_j\|^2 .
$$
For $t\le1/\sqrt{13}$ and $A\succ0$, substitute $u_j=A^{-1/2}x_j$ to see that the row operator with entries $B_j A^{-1/2}$ is contractive. Multiplying by its adjoint gives exactly (1). A singular $A$ can be regularized by adding a constant to $a$.

The argument bounds this choice of $a,b,c$ at arbitrary length. A nonlinear multiaffine $b$ can contain operators overlapping at many sites, and the commutator estimate above uses that the terms from distinct sites commute. The interval immediately above $1/5$ remains open.

## Complex coefficients give a stronger test

**Paper.** The real linear bound above can be beaten by allowing complex intermediate functions. The separating scores remain real. For nonnegative real multiaffine $a,c$ and complex multiaffine $b_j$ with $\sum |b_j|^2\le ac$, all-length scalar positivity forces
$$
\sum_j B_j^* A^{-1}B_j\preceq C\qquad(A\succ0).
\tag{2}
$$
Here $\Omega$ is extended complex linearly. In particular for a single $b$ the image of every pointwise positive two-by-two matrix of multiaffine functions must be positive as a block operator, by the Schur complement and regularization of the upper diagonal entry.

To see (2) use exactly the same $h$ and $d_j$ as before, with adjoints inserted in the squares. We need the amplification when the $D_j$ are no longer Hermitian. Let $\beta=\sum_j\|D_jv\|^2>1$ and $q$ be the fixed list size. This time choose an independent sign $\epsilon_w$ for each word $w\in\{1,\ldots,q\}^N$ and consider
$$
T(x_1,\ldots,x_N)=\sum_w\epsilon_w\prod_i x_{i,w_i},
\qquad Y=\sum_w\epsilon_w\bigotimes_i D_{w_i}.
$$
Put $X=\|Y v^{\otimes N}\|^2$. Then $\mathbb E X=\beta^N$ and $\mathbb E X^2\le3\beta^{2N}$. Indeed in the fourth moment only matched pairs survive, and each of the three pairings is bounded by the squared sum of the squared vector lengths by Cauchy–Schwarz. Consequently
$\Pr(X\ge\beta^N/2)\ge1/12$, by bounding the contribution from the complementary event by $\beta^N/2$ and using Cauchy–Schwarz on this event.

With probability tending to one the norm of $T$ on $N$ complex Euclidean unit balls is at most $2N$. At any fixed list of inputs the squared coefficient magnitudes sum to at most one. The sign exponential moment bound $\cosh x\le\exp(x^2/2)$ on the real and imaginary parts gives $\Pr(|T|>N)\le4\exp(-N^2/4)$. Take a $1/(2N)$-net of the unit ball with at most $(1+4N)^{2q}$ points by packing disjoint balls of half that radius. A union bound on the $N$-fold product gives the assertion on the net with threshold $N$. Telescoping one input at a time adds at most half the full norm.

Thus at sufficiently large $N$ there are signs with both properties. The polynomial $T(d(z_1),\ldots,d(z_N))$ has modulus at most $2N\prod_i h(z_i)$, while its image after congruence is $Y$ with norm at least $\beta^{N/2}/\sqrt2$. Either the real or the imaginary part of the polynomial has normalized image of norm at least half this, since $\Omega$ preserves adjoints. Call the chosen real polynomial $f$. One of $2N\prod_i h(z_i)\pm f$ is the required nonnegative function with negative image. This proves (2).

### A single-site input for the amplification

Take
$$
a=1+z_5,\qquad c=1-z_5,\qquad b_1=z_1+\mathrm i z_2,\qquad b_2=z_3+\mathrm i z_4 .
$$
The scalar inequality is equality on $S^4$. In the frame $(XI,YI,ZX,ZY,ZZ)$ take $v=|11\rangle$. The two $B_jv$ have length $2t$ and lie in the negative eigenspace of $\Gamma_5$ while $v$ is in the positive eigenspace. Hence (2) requires
$$
\frac{8t^2}{1-t}\le 1-t,\qquad
t\le\frac1{1+2\sqrt2}=0.2612038749\ldots .
$$
This gives a single-score obstruction at every sufficiently large length above this threshold. It does not use the multi-answer random-basis obstruction.
