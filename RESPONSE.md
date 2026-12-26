# Trying to construct the joint response at $t=21/100$

I use the [moment formulation](HONEST.md#what-is-being-optimized). Alice sees her whole POVM. The labels are uniform independent $z_i\in S^4$. For a product of Bob states $Q_{z_i}=(I+z_i\cdot\Gamma)/4$ it suffices to reproduce the moments against all spin words, including the identity at any subset of sites.

## How far a matrix estimate would go

The [filter bound](FILTERS.md) suggested keeping a matrix for a remaining site. There is more room at the last site than the polynomial response gave. The optimal single-site constant is $r=3/8$. Here is a direct proof for arbitrary many outcomes.

For any $p_a\ge0$ summing to one and vectors $v_a$ in the unit ball with $\sum p_a v_a=0$, there exist probabilities $q_a(z)$ summing to one with
$$
\mathbb E q_a=p_a,\qquad \mathbb E z q_a=r p_a v_a .
$$
By separation it suffices that for all scalar and vector coefficients $c_a,b_a$,
$$
\mathbb E\max_a(c_a+b_a\cdot z)\ \ge\
\min_x\max_a(c_a+r\|b_a-x\|).
\tag{1}
$$
The right hand side dominates $\sum p_a(c_a+r b_a\cdot v_a)$ by subtracting $x$. Let $x$ be a minimizer, which exists by coercivity. Write $L$ for the minimum. If any active $b_a=x$, its constant term is $L$ so (1) holds. Otherwise the active unit vectors $u_a=(b_a-x)/\|b_a-x\|$ contain zero in their convex hull. A direction strictly positive on all of them would decrease the maximum. Duplicate directions among active terms can be dropped.

Partition the sphere into the Voronoi cells on which $u_a\cdot z$ is maximal. Each cell lies in the hemisphere centered at $u_a$. On each meridian starting at $u_a$ the cell is an initial interval of that hemisphere, since each constraint $(u_a-u_b)\cdot z\ge0$ has this property. Thus the cell average of $u_a\cdot z$ is at least the hemisphere average, using the same radial measure $\sin^3\theta\,d\theta$ along each meridian and the decreasing function $\cos\theta$. The hemisphere average is $3/8$. On this cell
$$
c_a+(b_a-x)\cdot z=L+\|b_a-x\|(u_a\cdot z-r)
$$
has average at least $L$. The common shift $x\cdot z$ has mean zero. This proves (1), with sharpness from the two opposite vectors and equiprobable answers.

## Finishing the last site

Suppose $n-1$ sites have been assigned labels $y$ and one site is left. For a whole POVM $M_a$ on this site and the other registers, consider Hermitian matrices $V_a(y)$ with the following moments for all words $x$ on the other sites.
$$
\mathbb E y^x V_a(y)=4^{-n} t^{k(x)}
 \operatorname{Tr}_{\rm others}\big(M_a(I\otimes\Gamma_x)\big).
$$
Only the traces and the five spin coefficients of these identities are needed. Write $p_a=\operatorname{Tr}V_a$ and $b_a=\operatorname{Tr}(\Gamma V_a)$. The pointwise conditions
$$
\sum_a p_a=1,\qquad \sum_a b_a=0,\qquad
\|V_a\|_{\rm HS}\le p_a
\tag{2}
$$
suffice. Indeed the six orthogonal matrices $I,\Gamma_1,\ldots,\Gamma_5$ have Hilbert–Schmidt norm two. Bessel gives $p_a^2+\|b_a\|^2\le4p_a^2$. Therefore
$$
t\|b_a\|\le (21/100)\sqrt3\, p_a < (3/8)p_a \qquad(p_a>0).
$$
Use (1) with $v_a=t b_a/(r p_a)$ and drop zero masses. The response has conditional mean $p_a$ and conditional first moment $t b_a$. Multiplying by $y^x$ and integrating gives every required moment. Positivity of the matrices is unnecessary. In fact any $\|b_a\|\le(25/14)p_a$ works, since $r/t=25/14$.

For continuous labels the choice can be made measurably. For instance, use probabilities on $S^4$ times the finite answer set with fixed first marginal. This space is compact metrizable, and its continuous moment map admits a Borel section on its image. To obtain one, start with the whole space, cover each compact set by finitely many compact subsets of half its diameter, and choose the first whose moment image contains the target. The nested sets shrink to one point. Disintegrating the resulting joint law gives the row.

## What fails to iterate

The filtered proof with a list of instruments gives a bound on a **sum** of Hilbert–Schmidt norms. Condition (2) uses the trace of each individual matrix and requires the five first coefficients to cancel at every label. Averaging these cancellations would be insufficient.

Even requiring only the Hilbert–Schmidt version of positivity on an arbitrary untouched auxiliary space runs into the [product-effect obstruction](SPIN.md#why-a-physical-residual-measurement-can-fail-even-for-product-effects). For an outcome whose mean matrix $X$ is rank one, $\|X\|_{\rm HS}=\operatorname{Tr}X$. Thus equality holds throughout
$$
\|\mathbb E V\|_{\rm HS}\le\mathbb E\|V\|_{\rm HS}\le\mathbb E\operatorname{Tr}V.
$$
Equality in the first inequality forces $V$ to be a nonnegative scalar multiple of $X$ almost everywhere. The linear relations in that example then give the same contradiction if the full auxiliary identity must be preserved. This argument uses an arbitrarily large auxiliary space and all its matrix entries. It leaves open the five projected cancellation conditions at the last site.
