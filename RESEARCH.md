# All-copy research log

I started from main at `b74a426` after #7 and #8. I read [AUDIT.md](AUDIT.md) before picking a model. The trusted statement is [AllCopies.any](checks/judge/Challenge.lean). The test allows a fresh law for each length and menu. Within each menu the law has to explain every setting pair and every outcome, including failures.

## What the existing obstructions rule out

* A fixed hidden quantum state on Bob's side with a signed linear response on Alice's side can be useful at a given length. The [correlated pooling obstruction](paper/correlated.tex) precludes the all-length version of its sufficient inequality even if the law is changed at every length. A failed pooling test says nothing by itself about the local polytope.
* Extending all the high-order masks to the low orders loses positivity on a single coordinate event. The physical positive-parameter direction has very different signs. I did not assume the missing mask bound.
* Distillability excludes a possible counterexample by [Zhang, Wang and Chen](https://arxiv.org/abs/2612.26335) and [Barizien et al.](https://arxiv.org/abs/2612.24527). Failure of filtered realignment gives no local model. [Kuprel, §§9.1 and 9.4](https://github.com/Kuprel/oqm-n12/blob/ab96b8b7c286f709bd407e6b0fcf12d43830f0ee/N12.tex) gives a composition of two PPT maps for which that test fails on all powers, but a finite game can be won perfectly.

## Three rays and two grids

The aim of this calculation is to test whether the inverse-length loss is inherent even in a signed-response proof. A growing total parameter by itself does not give an entangled limit.

For a unit complex number $z$, embed $(1,z,z^2)/\sqrt 3$ into the first three coordinates. The three choices $z,\omega z,\omega^2z$ for a primitive cube root $\omega$ form an orthonormal basis of this subspace. Apply a common unitary to the rays. For Bob's choice $j$ let $Q_j$ be its projector and take Alice's signed matrix to be

$$K_j=(1+t)(Q_{j+1}+Q_{j+2})/2 - t Q_j.$$

It has trace one and $\mathrm{Tr}(K_j Q_j)=-t$. Twirling the two labs together gives the eight-dimensional Werner state with parameter $t$. The base phase matters for the absolute-value estimates even though it disappears from this signed identity.

At a frozen site let $x,y,h$ be any three real linear tests on these rays. The first two may be indefinite. For each $j$, put $X=(x_{j+1}+x_{j+2})/2$ and $A=(|x_{j+1}|+|x_{j+2}|)/2$, and use $Y,B$ for the corresponding quantities from $y$. The comparison uses the nonnegative difference

$$\sum_j (AB-|X||Y|)|h_j|.$$

If every absolute value in the three triples is at least $r$ and one of $x,y$ changes sign, one summand pays at least $r^3$. If both have a constant sign separately, the extrapolation shrinks their magnitudes relative to $(1+t)X,(1+t)Y$ when $0\le t\le r$ and the entries are bounded by one. The use of two independent alternative rays for Alice's two factors is what produces $AB$ before cancellation.

Multiplication by $z^2$ converts each test into a polynomial of degree at most four on the unit circle. A Vandermonde inverse for any five of the grid points gives a positive cutoff for a normalized polynomial, uniform under rotation. For each test and ray at most four points fall below that cutoff. The union across all three tests and three rays therefore loses at most 36 points. A fixed grid of 72 points controls the denominator. A second grid controls the exceptional fraction. The grid sizes play different roles, since the cutoff can deteriorate on refinement.

The remaining issue with this mechanism is that the error still grows by a factor of order $1+O(t)$ per step. For a prescribed total $C$, a sufficiently small initial error can absorb that growth at $t=C/n$. Taking $C$ arbitrarily large this way does not keep $t$ fixed.


## An obstruction even if both hidden operators have signs

I tried bounding the value of positive games by the total variations of the two local responses, with both hidden operators allowed to be indefinite and entangled among copies in their respective labs. A bound growing subexponentially, uniform over the measurements, would be particularly useful in view of the amplification argument in [Alignment](paper/Alignment.tex). The [matrix theorem](Solution/Barrier.lean) rules out that bound for finite signed laws even for a **single fixed pair of repeated measurements**. It uses only the linear relations separately along each coordinate and works for a new representation at every length.

Let $M=(M_x)$ and $D=(D_y)$ be finite POVMs. Let $E$ be the real image of all Hermitian matrices under $K\mapsto(\mathrm{Tr}(M_x K))_x$ and define $F$ similarly. Call a probability vector legal if it belongs to the corresponding subspace. Suppose the one-site outcome law $P$ lies outside the convex hull of products of legal probability vectors. Pick a real table $h$ with

$$
\sum P_{xy} h_{xy}>0,\qquad \sum u_x v_y h_{xy}<0
$$

for all legal $u,v$. There is a **finite** list of tables $h_j$ agreeing with $h$ on $E\times F$, such that for every pair of ordinary probability vectors $u,v$ some $h_j$ has strictly negative expectation. Indeed use $h$ for legal pairs. If $u\notin E$, add a multiple of a linear relation among the $M_x$ to every column so the expectation becomes negative. The same works on the other side. Strict negativity is open, and the two simplexes have compact product. Choose $\lambda>0$ so that $g=1+\lambda h$ and all $g_j=1+\lambda h_j$ are nonnegative.

Take arbitrary signed arrays $p(x^n),q(y^n)$ whose one-coordinate slices belong to $E,F$ respectively. Then

$$
\left|\sum_{x^n,y^n}p(x^n)q(y^n)\prod_i g(x_i,y_i)\right|
\le \|p\|_1 \|q\|_1.
$$

For the induction, use the two distributions of the first letters under normalized $|p|$ and $|q|$ to choose $j$. The zero-norm case is immediate. Replacing the first factor by $g_j$ leaves the sum unchanged when the other letters are fixed. Its entries are nonnegative, so apply the induction hypothesis to the remaining sites at each fixed first pair. The resulting upper bound is $\|p\|_1\|q\|_1$ times the chosen expectation of $g_j$, which is at most one. The choice can change with the prefix.

Consequently every representation $P^{\otimes n}=\mathbb E[p\otimes q]$ with these local linear relations obeys

$$
\mathbb E[\|p\|_1\|q\|_1]\ge (1+\lambda\langle P,h\rangle)^n .
$$

This includes signed operators $K,Q$ because freezing every outcome except one leaves a linear functional of that effect. The pointwise inequality also applies to integrable mixtures. The Lean conclusion quantifies over arbitrary finite signed laws, without independence across sites.

Every entangled finite-dimensional state admits the assumed measurement pair. Start with local informationally complete POVMs and enlarge them by recorded mixtures with projective tests. If all finite enlargements failed, take a convex representation of the state by products of trace-one Hermitians passing the chosen tests. Indeed the joint outcome probabilities determine the whole state by informational completeness. Nonnegative answers on the initial POVM keep each Hermitian in a fixed compact set by injectivity. Carathéodory bounds the number of terms independently of the enlargement by the real dimension of the joint matrix space plus one. All test constraints are closed. Compactness therefore gives a representation passing all rank-one tests simultaneously, which makes every factor positive semidefinite and contradicts entanglement.

**Limitation.** This does not forbid a local law on complete answer tables. Even a deterministic answer to one redundant POVM can violate a linear relation. The proof needs the freedom to change the scoring table separately for each hidden draw and each prefix. A Bell referee cannot see the hidden draw. Restricting to sequential product measurements cannot bridge this gap, since a one-copy local model already composes under local sequential operations on independent copies.

## Further directions checked

* For a four-dimensional lab, take the five Hermitian anticommuting unitaries $X\otimes I,Y\otimes I,Z\otimes X,Z\otimes Y,Z\otimes Z$, denoted by $\Gamma_i$. Their product is $-I$. The state $(I+t\sum_i\Gamma_i\otimes\Gamma_i)/16$ is positive for $0\le t\le1/3$. The commuting summands have sign product $+1$, so their sum is at least $-3$. Partial transpose flips two signs and preserves this argument. Every local spin expectation vector has Euclidean norm at most one, by anticommutation. The state has spin score $5t$, hence is entangled at $t>1/5$.
* A uniform hidden sphere point $z$ with Bob matrix $(I+z\cdot\Gamma)/4$ suggests extending the map $1\mapsto I,\ z_i\mapsto t\Gamma_i$ to arbitrary lengths. Induction with an unrestricted matrix ancilla fails immediately. The matrix function $I-\sum z_i\Gamma_i^T$ is positive on the ball, whereas its image has expectation $1-5t$ on a maximally entangled vector. Even scalar positivity at all orders would make the map with Choi matrix $I-t\sum\Gamma_i^T\otimes\Gamma_i$ tensor-stable positive, by testing positive input matrices on products of the displayed functions. This is a strong extra obligation and the simple induction supplies no such result.
* Extracting a fixed parameter from a bound at $C/n$ by deterministic local processing runs into trace distance. For each fixed $C$, the full-rank commuting family satisfies $D(\rho_t\|\rho_0)=O(t^2)$. At $t=C/n$ the total relative entropy tends to zero. Product channels and shared randomness cannot send a sequence approaching separable states in trace distance to one fixed entangled state.
