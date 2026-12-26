# Using one pair of signs per register

**Paper result, restricted rule.** At $t=21/100$, some fixed finite spin experiment has exponentially small overlap under the two-sided word rule below, even with **six** real coordinates in its sign correlations. The five-coordinate version fails for every
$$
 t>\frac{\sqrt5}{(1+2\sqrt2)^2}=0.15256\ldots
$$
in the physical interval. In particular the rule can fail even for separable states. This discards a particular simulation rule. Bell locality at $21/100$ remains open.

## Rule and control

Start with a supply of independent copies of a device. Given local inputs $a,b$, it returns fair signs $s,r$ with
$$
 \Pr(s,r\mid a,b)=\frac{1+sr\,C(a,b)}4,\qquad
 |C(a,b)|\le1,\qquad \operatorname{rank} C\le d .
$$
Rank is ordinary real rank, equivalently $C(a,b)=u_a\cdot v_b$ with vectors of dimension $d$. The two input sets may be different and of arbitrary size. Even correlations requiring a nonlocal device are allowed for the upper bound.

Give each physical register one use of the device. For a joint question a lab may choose inputs and process the signs using its whole local question word and private randomness. It can use the signs from other questions and query the devices in any order, even adaptively. There is just one convention for designated elementary questions. For a product reading of $\Gamma(w_i)$, each lab enters its own fixed input for direction $w_i$ on that register and reports the sign directly. Both coordinate systems and the calibration of these elementary inputs are free. The device and the list of elementary inputs are the same across the word. They may be chosen anew given the experiment and repetition count, even by a shared random draw before seeing the questions. Condition on that draw throughout.

For ordinary fair bits of correlation $t$, use the scalar $C=t$, obtainable by sharing a sign and flipping it with probability $(1-t)/2$ on one side. Put an independent pair on each register. Reading either of two pairs, ignoring registers, and arbitrary classical processing of the local strings all have overlap one at every length. With the spin state, the proposal was to use the first five coordinates for the five directions, letting each lab choose new inputs for joint measurements.

## The sets of conditional means

Include as elementary settings all words of directions in a finite set $D$ containing the five coordinate vectors. For the sixth coordinate result also take $D$ fine enough that
$\max_{w\in D}|w\cdot x|\ge(99/100)\|x\|$ for all $x\in\mathbb R^5$.
Denote the elementary inputs by $a_w,b_w$. For an arbitrary Alice input $a$ form the vector
$$
 x(a)_j=C(a,b_{e_j})/t .
$$
Define $y(b)_j=C(a_{e_j},b)/t$ similarly. Let $K,L$ be the closures of the sets of $\pm x(a),\pm y(b)$ respectively. Both are contained in $[-1/t,1/t]^5$.

The following are necessary in a limit of devices with no uniform exponential loss. The justification of a **single fixed experiment** using this limit is below.

1. On elementary pairs $C(a_w,b_v)\to t\,w\cdot v$.
2. For each of the limiting sets $K,L$, for every $m$, substituting $I$ for $1$ and $\Gamma_j$ for $z_j$ in each register of any real multiaffine polynomial nonnegative on that set's $m$-fold product gives a positive semidefinite matrix. Denote this substitution by $\Omega$.

The sign of an actual answer has already been included in the sets. No moment equations for joint measurements are assumed in the rule.

## A bound for each side separately

Write $\kappa=(1+2\sqrt2)/5$. The second condition above forces a finite probability distribution on $K$ with
$$
 A=\mathbb E xx^T\succ0,\qquad \operatorname{Tr}(A^{-1})\le\kappa^{-2}. \tag{1}
$$
The same applies on $L$ with second moment $B$.

First, for every real $5\times5$ matrix $R$ with singular values $r_1\ge\cdots\ge r_5$,
$$
 \max_{x\in K}\|Rx\|
 \ \ge\ r_1+\sqrt{(r_2+r_3)^2+(r_4+r_5)^2}
 \ \ge\ \kappa\sum_i r_i . \tag{2}
$$
Use coordinates along the right singular vectors, rotating the spin generators accordingly. They still obey the Clifford relations. For $h$ strictly above the maximum, also take $h>r_1$. Use the four affine functions
$$
 a=h+\epsilon_1r_1z_1,\quad c=h-\epsilon_1r_1z_1,\quad
 b_1=r_2 z_2+i\epsilon_2r_3z_3,\quad b_2=r_4z_4+i\epsilon_3r_5z_5 .
$$
On $K$ they satisfy $a,c\ge0$ and $|b_1|^2+|b_2|^2\le ac$. By [complex amplification](SQUARES.md#complex-coefficients-give-a-stronger-test) all-length positivity implies
$$
 \sum_j (\Omega b_j)^* (\Omega a)^{-1} \Omega b_j\preceq\Omega c .
$$
That proof works on any compact domain and only requires positivity on real polynomials. Take a joint unit eigenvector of the commuting involutions $\Gamma_1,i\Gamma_2\Gamma_3,i\Gamma_4\Gamma_5$. Choose the three signs so their signed eigenvalues are all $+1$. The squared norms after applying the two $\Omega b_j$ are $(r_2+r_3)^2,(r_4+r_5)^2$, and these two outputs lie in the opposite first eigenspace. The estimate follows by taking $h$ down to its infimum. If $r_1$ alone is nonzero, the corresponding coordinate bound follows from positivity of scalar affine functions. For the last inequality in (2), use the Euclidean bound by the sum divided by $\sqrt2$ on the last two terms and $r_1\ge\sum r_i/5$.

Now minimize $\operatorname{Tr}(A^{-1})$ over convex combinations of $xx^T$ on $K$. A positive definite choice exists by (2), and a minimum is attained by compactness and divergence at the singular boundary. The derivative toward $xx^T$ gives
$$
 \max_{x\in K}\|A^{-1}x\|^2\le\operatorname{Tr}(A^{-1}).
$$
Apply (2) to $R=A^{-1}$ to get (1).

## Fitting the two sides together

Let $T_{ij}=C(a_{e_i},b_{e_j})$. Along the assumed limit $T\to tI$. After removing its five pivot rows and columns by elimination, the remaining matrix is
$$
 E(a,b)=C(a,b)-t^2 x(a)^T T^{-1} y(b),\qquad
 \operatorname{rank} E\le d-5. \tag{3}
$$
The identity extends to all rows and columns with zeros on the pivots. If $d<5$ the first condition already fails. On any finite selection of limiting vectors, approximate them by actual vectors with their signs, marking the same row and column signs in (3). Pass to a subsequence on this finite selection. We obtain a matrix with entries bounded by one of the form $t\,x^T y+E_{xy}$, with residual rank at most $d-5$.

Use the finite distributions from (1). Weight rows and columns by the square roots of their masses. The resulting matrix has Hilbert–Schmidt norm at most one. The five positive singular values of the weighted matrix of $x^T y$ are those of $A^{1/2}B^{1/2}$, say $\sigma_1\ge\cdots\ge\sigma_5$. This follows by factoring the two weighted lists of vectors as isometries times their positive square roots. Rank-one correction can remove at most the contribution of the largest singular value to the squared norm. Consequently
$$
 t^2\sum_{i=j}^5\sigma_i^2\le1,\qquad
 j=1\ (d=5),\quad j=2\ (d=6). \tag{4}
$$
For $q=6-j$ we have
$$
 t q^{3/2}\le \sum_{i=j}^5\sigma_i^{-1}
 \le \sqrt{S_q(A^{-1})S_q(B^{-1})},
 \tag{5}
$$
where $S_q$ sums the largest $q$ eigenvalues. The first inequality is (4) and the power means inequality. For the second, the left sum is the sum of the top $q$ singular values of $B^{-1/2}A^{-1/2}$. Use its left and right orthonormal singular vectors and Cauchy–Schwarz. At $d=5$ equations (1) and (5) give the claimed cutoff.

For $d=6$, at least one limiting set has radius at most $100/(99t)$. If both exceeded it, choose $x,y$ witnessing the excess and raw directions $v,w$ with $t|x\cdot v|>1,\ t|w\cdot y|>1$. In (3) take the two rows corresponding to $x,a_w$ and columns corresponding to $y,b_v$, using approximating vectors as before. The limiting residual entry at $a_w,b_v$ is zero by elementary calibration. The two cross entries are both nonzero since $|C|\le1$. This contradicts rank at most one.

The other set has radius at most $\sqrt5/t$. The smallest eigenvalue of an inverse second moment is at least the inverse squared radius. Thus by (1), (5) and the arithmetic mean bound,
$$
 8t\le \kappa^{-2}-\tfrac12\big((99/100)^2+1/5\big)t^2 . \tag{6}
$$
At $21/100$ the right side is less than $1.67967$ (use $\sqrt2>1414213/1000000$) and the left side is $1.68$. This proves the contradiction even with the extra coordinate.

## Why the loss is exponential in one fixed experiment

A failure of elementary calibration by a fixed margin is detected by averaging the product of the two raw signs, restricted to that question pair. On those uses the raw sign pairs are independent under the fixed device, regardless of how it is used elsewhere. This gives exponentially small probability of looking typical by the bounded independent variables inequality.

For a failure of the second condition on $K$, take $g\ge0$ on $K^m$ and a rank-one projector $P$ with $\operatorname{Tr}(P\Omega g)<0$. Adding a small positive constant to $g$ makes its minimum strictly positive while keeping the failure. Alice measures $(P,I-P)$, and Bob gets a uniform elementary word from $D^m$. To score, replace each nonconstant letter $z_{ij}$ of $g$ by
$$
 \frac{|D|}{t}\,1_{\{w_i=e_j\}}\,r_i ,
$$
where $w_i,r_i$ are Bob's direction and sign. Use the negative of this estimate on Alice's first outcome and zero otherwise. Its quantum mean is $-4^{-m}\operatorname{Tr}(P\Omega g)>0$.

Under the simulation, condition on Alice's entire local data including signs, and on which blocks Bob was asked to read directly. His directions on those blocks remain independent uniform words. His signs there are conditionally independent with means $s_i C(a_i,b_{w_i})$, where $s_i,a_i$ are Alice's sign and input on the corresponding register. One can sample all of Alice's fair signs first, then sample Bob conditionally on them. Each unqueried sign in Alice's lab can be filled in by making an arbitrary unused query. This sampling order works even with adaptive choices because each fresh device has a fair local marginal independently of the other input. The estimate of $g$ therefore has conditional mean $g((s_i x(a_i))_i)\ge0$. This holds for every word answer Alice might select. The scores on the relevant blocks are conditionally independent, uniformly bounded and have nonpositive conditional means. Interchange the parties for $L$.

Finally the arrays of raw correlations live in a compact cube, and nonempty closed subsets of the fixed compact box for $K,L$ are compact in Hausdorff distance. In the closure of the device data each point either fails calibration or has a strict polynomial witness as just proved. Each witness works on a neighborhood, by the strict margin and continuity. Take a finite subcover. Combine the finitely many tests in one menu, padding shorter measurements with ignored registers, with raw settings consisting of all words at the common length. Use independent uniform questions. A test score is zero off its indicated question events. Each such event has fixed positive probability. For a calibration test compare the empirical correlation score to its quantum mean. For a polynomial test use half its positive quantum mean as threshold.

Requiring all tests to look typical has quantum probability $1-\exp(-\Omega(N))$ by Hoeffding's inequality. For every device at least one test has probability at most $\exp(-\Omega(N))$ of looking typical, uniformly by finiteness and the margins. The same upper bound applies to their intersection after any prior mixture of devices. Splitting the overlap over this event and its complement proves the result.

**Scope.** The proof uses elementary signs that are read directly, one fresh use per register, a common calibration within the word, and a rank bound on the device. General local tables need none of these conventions. In particular a response may process even the elementary answers using the whole question word.
