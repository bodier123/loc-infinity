# A two-sided rounding attempt and a local counterexample

**Paper result.** The following obstruction applies to a particular way of moving a table toward a shared draw of answers. It works even for classical bits. It does not exclude approximate simulation by other rules.

## The attempt

Let $P_t$ denote the table of a fixed finite spin experiment at $0<t\le 1/3$. Imagine drawing answers for *all* the questions before either question is announced. At an intermediate step we would know a random conditional table $Q$ with the following properties.

* Each pair of questions has a probability table, and the one-party marginals agree across the other party's questions.
* The mean of $Q$ is $P_t$. Iterating this rule with the current table as the new mean would preserve the original table in expectation.

I tried adjusting the marginal answer probabilities freely and fitting each pair to those marginals by diagonal scaling. This changes the two marginal distributions while keeping all cross ratios of entries constant. I also tried weakening the correlations along the way by turning down the physical strength and by flattening the entries with a power. More precisely the update allows
$$
 Q_{xy}(a,b)=r_{xy}(a)s_{xy}(b)P_{t'}(a,b\mid x,y)^\lambda,\qquad
 0<t'\le t,\quad 0<\lambda\le1. \tag{1}
$$
The scaling factors are positive and may depend on the pair. The two parameters can be random and dependent on the whole draw. They are common to the menu.

**Claim.** For every such $t$ there is a finite experiment and a neighborhood of $(P_t,t,1)$ in which the only random update satisfying these conditions almost surely is the constant update. This includes arbitrary small jumps with arbitrary dependencies among the changes on each side.

All the measurements in this counterexample use a single spin axis. The original correlations have an immediate simulation. Draw independent pairs of fair signs with correlation $t$ and let each party apply the specified classical processing to its side of the draw. Even the exact simulation has no cost on repetition. The obstruction is to (1) as a way to *find* such a simulation.

## A necessary equation for a small update

Write $u=t/4$. On a question pair with original marginal laws $p,q$, use the centered real spaces $L^2_0(p),L^2_0(q)$. Let $K$ take a function of Bob's answer to its conditional expectation given Alice's answer under $P_t$. Its adjoint goes the other way. We use full-support tables, so $\|K\|<1$ on centered functions. Indeed equality would give a nonconstant function of Alice's answer equal almost surely to a function of Bob's answer.

Suppose there are nonconstant updates in arbitrarily small neighborhoods. Write $U_x=p'_x/p_x-1$ and $V_y=q'_y/q_y-1$ for the relative changes of the one-party laws. Divide all second moments by
$$
 h=\mathbb E\left[\sum_x\|U_x\|^2+\sum_y\|V_y\|^2+
                    (u-t'/4)+(1-\lambda)\right].
$$
This is positive. With both parameters and all marginals unchanged the scaling in (1) gives the original pair table. In fact $\sum (Q-P)\log(Q/P)=0$ by the row and column sums, and each summand is nonnegative.

Take a subsequential limit of the normalized second moments of the combined list of all $U_x,V_y$ and of the two normalized mean parameter decreases $d,e$. The second-moment matrix is positive semidefinite. Its trace plus $d+e$ is one. On a question pair let $A,B$ be its two diagonal blocks and $R$ its cross block. In operator formulas a kernel $F(a,b)$ acts by averaging against $q$ on Bob's side and projecting onto centered functions on Alice's side. Write
$$
 H=d\,\partial_u\log P_{4u}+e\,\log P_{4u}.
$$
The logarithms are entrywise. Then
$$
 R+KR^*K=AK+KB+(I-KK^*)H(I-K^*K). \tag{2}
$$

To see this, write $Q/P=1+L$. Decompose $\log(1+L)$ using (1) into a constant, a centered row $f$, a centered column $g$ and the parameter contribution $\lambda\log P_{t'}-\log P_t$, which is $O(\delta)$ for $\delta=(u-t'/4)+(1-\lambda)$. The constant is $O(\|L\|^2+\delta)$ by normalization. Thus
$$
 L=f+g+O(\|L\|^2+\delta),\qquad
 U=f+Kg+O(\|L\|^2+\delta),\quad
 V=g+K^*f+O(\|L\|^2+\delta).
$$
The linear system is invertible. Absorbing the quadratic error gives $\|L\|=O(\|U\|+\|V\|+\delta)$. All spaces are finite dimensional and all tables considered here approach the original one uniformly. Consequently $\mathbb E\|L\|^2=O(h)$ and $\mathbb E(\|L\|^3+\delta^2)=o(h)$.

Now $\mathbb E L=0$. Take expectations of $\log(1+L)=L-L^2/2+O(\|L\|^3)$, divide by $h$ and remove all row and column terms. The cross term from the square shows $\lim\mathbb E[f\otimes g]/h=H$. Taking the cross moment of $U-KV$ and $V-K^*U$ gives (2). In particular no assumption of independent or Gaussian moves went into it.

## Questions using ordinary bits

Take $m$ a power of two, $D=m+1$, and sufficiently many independent pairs of signs. For each pair the two labs see unbiased signs of correlation $t$. This is implemented on the spin state by measuring $\Gamma_1$ at both ends.

Include in both menus every question specified by two ordered lists of $D$ signed indices with all $2D$ underlying indices distinct. Toss one fair private coin for the entire question, select the first or the second list and output the indicated signs in order, without the coin. Call these the list questions. Each produces $D$ independent fair signs in its own lab.

Restrict the second moments for now to the list questions. Average over common permutations and sign flips of the underlying bits, over consistent changes of output coordinates and signs with their question reindexings, and over exchange of the labs. All these operations preserve (2) and joint positivity. In the averaged matrix, the variance of each individual output sign direction is the same number $a\ge0$. Within a given question the covariance block is diagonal in the basis of nonempty products of output signs. Indeed flipping both underlying indices in any slot flips that slot only, up to a reindexing of other questions. Equivalently one may include all signed output relabelings in the averaging. All diagonal entries before averaging were nonnegative, so $a=0$ will force each original individual sign variance to vanish.

Choose a sign matrix $S$ of order $m$ with $SS^T=mI$, for example the iterated two-by-two Walsh matrix. Use distinct underlying indices $e_i,e'_i,f_j,f'_j,g_{ij}$. Select the following questions among those already included. Each pair in parentheses specifies the alternatives for a slot, chosen by the single coin in that lab.

* Alice's question $i$ has first slot $(e_i,e'_i)$ and slots $(f_j,g_{ij})$ for all $j$.
* Bob's question $j$ has first slot $(f_j,f'_j)$ and slots $(e_i,S_{ij}g_{ij})$ for all $i$.

At $(i,j)$ only four output signs are linked. Denote them by $a_1,a_2$ in Alice's lab and $b_1,b_2$ in Bob's, with $a_2,b_2$ the indicated $j$ and $i$ slots. All other signs are independent fair signs independent of these four, even conditionally on the coins. Relative to uniform, the four-sign law is
$$
 F=1+u(a_1b_2+a_2b_1+S_{ij}a_2b_2)+4u^2a_1a_2b_1b_2.
$$
When both coins select the first list, two pairs match simultaneously. This accounts for the coefficient $4u^2$. The two first-degree spaces on these slots map to each other under $K,K^*$. For $S_{ij}=1$ the block of $K$ is
$$
 K=u\begin{pmatrix}0&1\\1&1\end{pmatrix}.
$$
For $S_{ij}=-1$ flip $a_2,b_1$ to reduce to the same formula. In particular the cross moment for $a_1,b_1$ picks up the sign $S_{ij}$. The restriction of (2) to these blocks is closed and has a unique solution since $\|K\|<1$.

## The cost of simultaneous rounding

On the positive-sign block, setting $H=0$ in (2) gives $R=2aK(I+K^2)^{-1}$. The first entry is $-ca$, where
$$
 c=\frac{2u^3}{1+3u^2+u^4}>0.
$$
Allowing either parameter decrease makes this entry strictly more negative. Here are details to check the sign. For a symmetric $2\times2$ block $H$, solving (2) gives the additional contribution
$$
 \frac{(1-4u^4+u^6)H_{11}
 -2u^2(1-u^2+u^4)H_{12}
 -u^2(1-4u^2+u^6)H_{22}}
 {(1-u^2)(1+3u^2+u^4)}. \tag{3}
$$
The formula follows by substituting a symmetric unknown with three entries in (2). The signs of the three coefficients in (3) are $+,-,-$ for $0<u\le1/12$.

For the derivative term set $x=a_1b_2$, $y=a_2b_1$, $z=a_2b_2$. Under the uniform reference these are independent signs and $a_1b_1=xyz$. The entries of the derivative block are the $xyz,x,z$ coefficients of $\partial_u\log(1+u(x+y+z)+4u^2xy)$. The $x$ coefficient is positive. Averaging over $x$ first gives
$$
 \frac{1+8uy+4u^2y(y+z)}
 {(1+u(y+z))^2-(u+4u^2y)^2}>0.
$$
The $z$ coefficient is the mean over $x,y$ of
$$
 J(x,y)=\frac{1-4u^2xy}{(1+u(x+y)+4u^2xy)^2-u^2}>0.
$$
The $xyz$ coefficient is $\mathbb E[xyJ(x,y)]<0$. Bringing the three fractions to the common denominator given by the product of the denominators of $J(1,1),J(-1,-1),J(1,-1)$ gives numerator
$$
 -2u^2(3+31u^2-26u^4+128u^6+512u^8).
$$
Integrating the three signs from zero gives the same strict signs for the log block. Thus $R_{11}=-ca-b$ with $b\ge0$ and $b>0$ if $d+e>0$.

The covariance on all the first slots must be a Gram matrix. The two lists of $m$ vectors have squared lengths $a$, with cross inner products $-(ca+b)S_{ij}$. Pairing against $S$ and using Cauchy–Schwarz and $SS^T=mI$ gives
$$
 m^2(ca+b)\le m^{3/2}a.
$$
Choose $m>c^{-2}$. For example $m=2^{24}$ suffices at $t=21/100$. We obtain $a=b=d=e=0$.

## Why higher products cannot start the update either

Add the following auxiliary binary questions at the outset, on both sides. For any list question $X$ and any nonempty subset $J$ of its slots, take a fresh index outside the list. With equal probabilities report the sign at the fresh index or the product of the answers in $J$ obtained by running $X$ locally. The sign supply can be fixed in advance with enough extra indices to make disjoint lists.

Use the original, unaveraged moments. The first-degree directions of every list question have zero variance, as shown above. The parameters have zero normalized drift. If a binary auxiliary question is paired with a list that shares just the fresh index, in a single slot, its conditional expectation operator has rank one along that slot with coefficient $t/4$. A zero variance direction has zero cross moments with everything. Projecting (2) onto that slot and the binary output therefore forces zero variance for the binary question too.

Now pair it with $X$. Its conditional mean given the list is the product of the $J$ slots times $(t/2)^{|J|}/2$, by the independent list choices in the two laboratories. Equation (2) with the binary variance zero forces the variance in this product direction to vanish. These directions span the centered output space. All diagonal blocks vanish, contradicting trace plus $d+e$ equal to one. This proves the claim.

A sampler could still move by a large jump, change the interaction terms separately, or seek only overlap. In particular the argument never compares the target with unrestricted local word strategies by a Bell inequality.
