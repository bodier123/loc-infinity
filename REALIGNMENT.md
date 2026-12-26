# Filtered realignment misses the fixed Werner state at every power

**Paper theorem, with an exact integer check of the one-copy certificate.** Let $W=(23I-3F)/1448$ on two systems of dimension eight. For every $n$ and every two linear filters $A,B$ with arbitrary output dimensions, set
$$
 \sigma=(A\otimes B)W^{\otimes n}(A\otimes B)^* .
$$
Then
$$
 \|\mathcal R(\sigma)\|_1\le \operatorname{Tr}\sigma,\qquad
 \mathcal R(\sigma)_{ai,bj}=\sigma_{ab,ij}. \tag{1}
$$
Here $*$ is conjugate transpose and the norm is the sum of the singular values. The filters may be different and may act jointly on all copies in their lab.

A strict reverse inequality would give a finite Bell violation by [Kuprel, Theorem A](https://github.com/Kuprel/oqm-n12/blob/ab96b8b7c286f709bd407e6b0fcf12d43830f0ee/N12.tex). The test includes filtering down to a nearly maximally entangled pair but also detects some PPT states. Undistillability alone would leave this question unanswered. The proof below uses the stronger reversed block inequality of [Faisal, Lemma 2](https://arxiv.org/abs/2611.34921v2). It applies to **every** state with that inequality at all powers. This closes one possible route to a violation for $W$. It does not establish Bell locality or subexponential overlap.

## The hypothesis on the two maps

Let $u=\sum_{h=1}^r |h,h\rangle$ and $C=L\otimes M$ for completely positive maps on matrices of size $r$. Index the two output spaces by $i$ and $j$, respectively. Set $\sigma=C(uu^*)$. For every complex vector $z$ on the two inputs suppose
$$
 \begin{pmatrix}
 \sigma & C(zu^*)\\
 C(uz^*) & C(zz^*)
 \end{pmatrix}\succeq0 . \tag{2}
$$
Complete positivity alone gives a matrix with the off-diagonal blocks exchanged. We require (2) also for all tensor powers with $u$ replaced by $u^{\otimes m}$, after regrouping. Any pair of output filters preserves this hypothesis, by congruence at each power. Thus $L,M$ in the proof can already include the given filters on the given number of copies. No tensor product structure of either filter is used.

Put
$$
 P=L^*(I),\qquad Q=M^*(I)^T,\qquad
 E_{ia}=L^*(|i\rangle\langle a|),\qquad
 s_a=\operatorname{Tr}(E_{aa}Q).
$$
Here the adjoints of maps use the Hilbert–Schmidt pairing and $T$ is ordinary transpose in the basis defining $u$. The trace of $\sigma$ is $\operatorname{Tr}(PQ)=\sum_a s_a$. Both $P$ and $Q$ are positive semidefinite. Inverses below are taken on the support and set to zero on the kernel. Every $E_{ia}$ is supported on $P$, as is immediate from a Kraus representation. The same observation applies to $M^*$.

## A row inequality by random phases

Trace out the second output in (2) and use $z=(Y\otimes I)u$. The top-left, top-right and bottom-right blocks become $L(Q),L(YQ),L(YQY^*)$. Testing on $|a\rangle$ and an arbitrary vector $b$ gives
$$
 |\langle a|L(YQ)|b\rangle|^2
 \le s_a\langle b|L(YQY^*)|b\rangle . \tag{3}
$$
Take arbitrary matrices $Y_i$ and independent phases $\xi_i$ uniform on the fourth roots of unity. Set $b=\sum_i \xi_i |i\rangle$ and $Y=\sum_i\overline{\xi_i}Y_i$. The expectation inside the absolute value on the left of (3) is $\sum_i\operatorname{Tr}(E_{ia}Y_iQ)$. On the right, the phase average of the last factor is
$$
 \sum_i\operatorname{Tr}(P Y_i Q Y_i^*)+
 \sum_{i\ne j}\operatorname{Tr}(E_{ij}Y_i Q Y_j^*).
$$
Indeed the two unbarred indices must be the two barred ones with multiplicity. The second sum omits the intersection of the two possible matchings.

Write $E_{ij}=\sum_\ell v_{\ell i}v_{\ell j}^*$ using the Kraus operators of $L$. Each cross term for $\ell$ is the inner product of $Q^{1/2}Y_i^*v_{\ell j}$ and $Q^{1/2}Y_j^*v_{\ell i}$. Bounding it by half the sum of the squared lengths and summing bounds the whole second sum by the first. Jensen's inequality in (3) therefore gives
$$
 \left|\sum_i\operatorname{Tr}(E_{ia}Y_i Q)\right|^2
 \le 2s_a \sum_i\operatorname{Tr}(P Y_iQY_i^*).
$$
Use $Y_i=P^{-1} E_{ai}$. The sum on each side, before squaring or multiplying, is the same nonnegative number
$$
 e_a=\sum_i\operatorname{Tr}(Q E_{ia}P^{-1}E_{ai}).
$$
Thus $e_a\le 2s_a$. The factor two is independent of **all** dimensions. Apply the argument to the $m$-fold tensor power of the filtered pair and the same row repeated $m$ times. The sums factor, so $e_a^m\le 2s_a^m$ for every $m$. Consequently
$$
 e_a\le s_a . \tag{4}
$$
This also covers $s_a=0$. The argument works for every choice of output basis.

## Pairing the two row bounds

Let $G_{jb}=M^*(|j\rangle\langle b|)$. Put
$$
 X_{ai}=P^{-1/2}E_{ai}Q^{1/2},\qquad
 Y_{bj}=P^{1/2}G_{jb}^{T}Q^{-1/2}.
$$
Then
$$
 \operatorname{Tr}(X_{ai}^*Y_{bj})=\operatorname{Tr}(E_{ia}G_{jb}^{T})
 =\sigma_{ab,ij}.
$$
The support projections from the inverses act as identities on the adjacent factors. By (4),
$$
 \sum_{ai}\|X_{ai}\|_2^2\le\operatorname{Tr}\sigma,\qquad
 \sum_{bj}\|Y_{bj}\|_2^2\le\operatorname{Tr}\sigma .
$$
The second inequality is (4) with the labs exchanged, using $Y_{bj}^T=(Q^T)^{-1/2}G_{jb}(P^T)^{1/2}$ and summing over both indices. Here $\|\cdot\|_2$ is Hilbert–Schmidt norm. The realigned matrix is the product of the adjoint of the matrix of vectorized $X$ columns and the matrix of vectorized $Y$ columns. The trace-norm bound for that product gives (1).

## Checking the input for W

For clarity, the following is the sufficient certificate from Faisal, Eq. (5) and Sec. VI, including the paragraph “The state of the first version”. Use
$$
 L(X)=5\operatorname{Tr}(X)I-3X^T,\qquad M(X)=18\operatorname{Tr}(X)I+37X
$$
in dimension eight, before any filters. Their Choi matrices are $5I-3F$ and $18I+37uu^*$, both positive. Then $C(uu^*)=37(23I-3F)$. The positive normalization factor has no effect on (1).

For the Choi matrix $J$ of $C$, with the two input systems listed first, let $Vx=u\otimes x$. One needs a Hermitian $D$ with
$$
 J-D\succeq0,\qquad J+D\succeq0,\qquad D^{\Gamma_{\rm in}}\succeq0,
 \qquad (J-D)V=0 . \tag{5}
$$
The [integer checker](scripts/check_reversed.py) builds $8J$ and $8D$ directly using the two coefficient matrices in Sec. VI. It verifies the last equality and $V^*JV$, then partitions each symmetric matrix in the three inequalities by connected components of its nonzero entries. All 4,096 coordinates are included. The largest block has size 42. Fraction-free Schur elimination checks positivity, including the zero rows at singular pivots. Running `python3 scripts/check_reversed.py` gives ranks 4,032, 4,096 and 192 in the order of (5).

To see why this suffices, let $K$ be the map with Choi matrix $D$. Then $K$ after input transpose is completely positive and stays so under tensor powers. Also $C^{\otimes n}-K^{\otimes n}$ is completely positive. Expand the difference of Choi powers with the two positive matrices $(J+D)/2,(J-D)/2$ and keep twice the words with an odd number of minus factors. The equation on $V$ gives $K(zu^*)=C(zu^*)$ on every vector $z$, hence the same agreement on the adjoints and at every power by linearity. Apply $K^{\otimes n}$ to the input blocks with off-diagonal entries reversed. Transposition on the full input turns this block matrix into a positive matrix. The first three blocks agree with (2), and adding the positive difference on the last block gives (2) itself.

**Status.** The proof on this page and the finite integer calculation are outside Lean. The verified [judge result](README.md#what-is-proved) is for a strength that can depend on the length. No new judge target follows from (1).
