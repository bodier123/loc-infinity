# Opposite permutation symmetries and the marginal map

**Paper argument and exact finite checks.** I tried to make the negative terms of the [alternating sum](MAP.md) large while eliminating the positive terms. This works algebraically. A family of local filters is still missing. The simplest iteration below cannot supply it.

## A sufficient test

Write $W_p=I-pF$ without normalization, $u=\sum_i |i,i\rangle$ and $\Omega=uu^*$. Let $0<p<1$. Take any number $m$ of copies of $W_p$ in a common dimension $h$, and locally filter into two subspaces of $(\mathbb C^d)^{\otimes n}$,
$$
 \mathcal B_n=\operatorname{Sym}^n\mathbb C^d,\qquad
 \mathcal F_n=\bigwedge^n\mathbb C^d,
 \qquad 1\le n<d .
$$
Use arbitrary linear filters $A,B$ on the respective blocks. Denote the normalized output by $\sigma$ when nonzero. Let $\Omega_j$ test the $j$th pair, acting as identity on the rest. Put
$$
 z=\operatorname{Tr}\sigma\sum_{j=1}^n\Omega_j.
$$
**If $z>1/p$, the map at $p$ fails full separability on $m+n$ registers.** For distinct $i,j$, contracting both pairs with $u^*$ leaves a tensor unchanged under exchange of the two contractions. On the two input spaces the same exchange has opposite signs. The double contraction therefore vanishes. In particular
$$
 \operatorname{Tr}\sigma (W_p^\Gamma)^{\otimes n}
 =\operatorname{Tr}\sigma\prod_{j=1}^n(I-p\Omega_j)=1-pz .
$$
Here $\Gamma$ transposes the second lab.

For the implication, use the CP map $L(X)=\operatorname{Tr}(X)I-pX^T$ with Choi matrix $W_p$. A fully separable output of $L^{\otimes(m+n)}$ has positive partial transpose on the last $n$ sites. Equivalently the Choi matrix $W_p^{\otimes m}\otimes (W_p^\Gamma)^{\otimes n}$ of that partially transposed map must be nonnegative on every product of an input vector with an output vector. Take their entries to be $\overline{A_{a,i}}$ and $\overline{B_{b,j}}$ respectively, with $i,j$ indexing the first blocks and $a,b$ the last. Expanding gives the displayed trace times the filter success weight. In this convention $(W_p^\Gamma)^{\otimes n}$ is real symmetric. Pad both input dimensions to $\max(d,h)$ by zero and compress the outputs back to the indicated subspaces if necessary. The full input transpose converts $L$ back to the map in the question.

The same test works if the first block uses a smaller swap coefficient. Such a state is obtained by mixing the state at $p$ with the normalized identity, and replacing a factor by a product state preserves the separability test. The parameter here is the coefficient of $F$ in $I-pF$, so for the repository's $W$ it is $3/23$.

## Size and sign

Use the usual creation and annihilation operators $b_i^*,b_i$ on the symmetric powers and $f_i^*,f_i$ on the exterior powers. The first satisfy the canonical commutation relations, the second the canonical anticommutation relations. In formulas they act on different spaces. Define
$$
 Q=\sum_i b_i f_i,\qquad
 K=Q^*Q=\sum_{i,j} b_i^*b_j f_i^*f_j,\qquad
 J=K^\Gamma=\sum_{i,j} b_i^*b_j f_j^*f_i .
$$
Each one-site matrix unit $|i\rangle\langle j|$ compresses to $b_i^*b_j/n$ on the first space and $f_i^*f_j/n$ on the second. Indeed every slot gives the same compression and the sum over slots is the indicated occupation operator. Hence $z=\operatorname{Tr}(\sigma K)/n$. On $\mathcal B_r\otimes\mathcal F_s$,
$$
 K^2=(d+r-s)K,\qquad
 J^2=rsI+(r-s)J,\qquad
 \frac{\operatorname{Tr} K}{\dim(\mathcal B_r\otimes\mathcal F_s)}=\frac{rs}{d}.
$$
For the first identity use $Q^2=0$ and $Q Q^*+Q^* Q=d+r-s$. For the second, set $D=\sum_i b_i f_i^*$. Then $D^2=0$, $D^*D=rI-J$ and $D D^*+D^*D=r+s$. For the trace, off-diagonal matrix units have trace zero, and the mean occupation per mode is $r/d$ or $s/d$.

Thus at $r=s=n$ the largest eigenvalue of $K/n$ is $d/n$. For a violation one needs $d>n/p$. Every PPT state gives $z\le1$ since $J/n$ is an involution. In fact one register can give at most one on an undistillable state, even after filtering, by the singlet fraction bound. Summing this estimate gives only $z\le n$.

A negative swap can produce a strict excess over one. Take $n=h$, $d>n$, distinguish a mode $0$ and $n$ further modes $1,\ldots,n$. Send $|i\rangle$ on the bosonic side to the normalized occupation vector with $n-1$ copies of $0$ and one particle at $i$. On the fermionic side use the vector $f_i|0,1,\ldots,n\rangle$, including its sign. On these two codes the contribution from mode $0$ to $K$ is $(n-1)I$. The other modes contribute $I-F_n$ by the hole identity $f_i^* f_j=\delta_{ij}I-|j\rangle\langle i|$ after compression. Cross terms with mode $0$ vanish. Thus $K/n$ compresses to $I-F_n/n$. From the normalized eight-dimensional $W$ this gives $z=1+1/(8\cdot181)$. This strict excess does not approach the required $23/3$.

## An iteration that stalls

Start with the identity on $\mathcal B_0\otimes\mathcal F_{2n}$, with $d\ge2n$. Feed in one fresh $I-\alpha F_d$ at a time, putting the first new particle into the symmetric space by $b_i^*$ and removing one from the exterior space by $f_j$. Write $D_{ij}=b_i^* f_j$. On input $X$ from the preceding sector this is the unnormalized local filter
$$
 E(X)-\alpha C(X),\quad
 E(X)=\sum_{ij} D_{ij} X D_{ij}^*,\quad
 C(X)=\sum_{ij} D_{ij} X D_{ji}^* .
$$
For output occupation numbers $r,s$ and $l=d-s$ it preserves the span of $I,K$. The four entries, with left and right sides on adjacent sectors, are
$$
\begin{aligned}
 E(I)&=rlI,& C(I)&=rI-K,\\
 E(K)&=(r-1)[rI+(l-1)K],&
 C(K)&=(r-1)(rI-K).
\end{aligned}
$$
For $E(K)$ use $\sum_i b_i^* b_k^*b_t b_i=(r-1)b_k^*b_t$ and $\sum_j f_j f_k^* f_t f_j^*=\delta_{kt}I+(l-1)f_k^* f_t$. For $C(K)$ expand $f_j f_k^* f_t f_i^*$ by moving each creation operator to the left. The term with both creations left over vanishes by antisymmetry against $b_i^* b_k^*$. The scalar term gives $r(r-1)I$ and the three quadratic terms give $(-1-1+1)(r-1)K$.

For an input $aI+bK$ write $y=(r-1)b/a$ before this step and $y'=rb'/a'$ afterwards. Then
$$
 y'=\frac{\alpha+(l-1+\alpha)y}{l-\alpha+(1-\alpha)y},\qquad
 y'-y=\frac{(1+y)(\alpha-(1-\alpha)y)}{l-\alpha+(1-\alpha)y}.
$$
Here $l\ge1$. The update is increasing in $y$ since the numerator of the derivative is $l(l-1)$. Its nonnegative fixed point is $\alpha/(1-\alpha)$ for $0\le\alpha<1$. Even allowing a different $\alpha\le1/2$ at every step, $0\le y\le1$ persists from $y=0$. At the end $r=s=n$ and
$$
 z=\frac{n/d+y}{1+(n/d)y}\le1.
$$
This rules out this iteration. The code above shows why that bound cannot extend to arbitrary filters.

[The integer replay](scripts/check_occupation.py) checks the two square identities, trace, cancellation and four transfer formulas on 916 basis columns in eight sectors. It works in the unnormalized monomial basis where $b_i^*$ multiplies by $x_i$ and $b_i$ differentiates. The identities at arbitrary length above are on paper.
