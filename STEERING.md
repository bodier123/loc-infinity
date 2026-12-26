# From arbitrary word models to a Werner state with a quantum response

**Lean theorem.** The following three existence statements are equivalent.

1. Some entangled finite-dimensional bipartite state passes the [slow overlap test](REPETITION.md) for every fixed experiment. Both labs may answer from their entire local question words.
2. Some entangled finite-dimensional bipartite state is Bell local at every tensor power.
3. In some dimension $d$ there is a **negative-partial-transpose Werner state** that is **unsteerable** at every tensor power. The untrusted lab may choose any joint POVM from a finite menu. The trusted lab uses the Born rule. For each menu the hidden states can even be taken to be **products** across the registers.

The same strength and dimension work for every power in (3). A model may change with the power and the menu. A counterexample in (1) or (2) could be PPT, in a different dimension, and could fail the hidden-state test at some finite power. The argument **uses** a failure of that test to build a new state in (3).

Lean proves [the equivalence of 1 and 2](Solution/Repetition/Powers.lean) and [the equivalence of 2 and 3](Solution/Steering/Local.lean). The latter uses the original `Merge.LocEqSep` and the QuantumLib NPT predicate. `Stable.ensemble` supplies one weighted list of deterministic tables and product density matrices for each joint menu. In particular, to prove that every entangled state eventually violates a Bell inequality, it would suffice to prove that every NPT Werner state eventually violates a **steering** inequality. No implication from undistillability to locality is used.

## Conditional matrices and a negative swap

For a Hermitian operator $Z$ on $C\otimes D$, set
$$
 L_Z(E)=\operatorname{Tr}_C[(E\otimes I)Z].
$$
For an operator on a tensor power we group all registers of a lab together. Say $Z$ admits product hidden states at all powers if for every $n$ and every finite menu $E_{y,b}$ on $C^{\otimes n}$ there is a common list such that
$$
 L_Z^{\otimes n}(E_{y,b})
 =\sum_\lambda q(b\mid y,\lambda)\ K_{\lambda,1}\otimes\cdots\otimes K_{\lambda,n},
 \qquad K_{\lambda,i}\succeq0.
 \tag{1}
$$
Here $q$ is stochastic. We allow unnormalized terms. Summing over answers fixes the total matrix and the sum of the traces. One may integrate in place of summing by convexity and compactness after normalizing each nonzero product term. For a density matrix, (1) is exactly the stated hidden-state model. We will also use (1) for auxiliary Hermitian operators, **without** assuming that they are positive semidefinite.

Write $F$ for swap when $C=D$. Our first objective is a square operator $Z$ satisfying (1) and
$$
 \operatorname{Tr}(FZ)<0. \tag{2}
$$
There are two cases for the state $\rho$ in statement 2, with labs $A,B$. In the first case an unsteerability test fails on some power. In the second case all the tests pass. The two cases give the negative swap on different spaces.

## If a steering test fails

Fix a power $\tau=\rho^{\otimes k}$ and an Alice menu $M_{x,a}$ for which the conditional matrices
$$
 \sigma_{x,a}=L_\tau(M_{x,a})
$$
have no hidden-state model on $B^{\otimes k}$, even allowing entangled hidden states within that lab. The cone of assemblages admitting such a model consists of sums of deterministic tables times positive matrices. It is closed since the trace of the total matrix bounds every positive summand, with only finitely many tables. Separating gives Hermitian matrices $H_{x,a}$ on $B^{\otimes k}$ such that
$$
 \sum_x H_{x,f(x)}\succeq0\quad\text{for every }f,
 \qquad \sum_{x,a}\operatorname{Tr}(H_{x,a}\sigma_{x,a})<0. \tag{3}
$$
In the first inequality we can replace each chosen term by any stochastic average over $a$ given $x$.

On two copies of $B^{\otimes k}$ put
$$
 Z=\sum_{x,a}\sigma_{x,a}\otimes H_{x,a}.
$$
The second inequality in (3) is exactly (2). To see (1), fix an arbitrary menu $E$ on $n$ blocks of Bob. Use the star with this measurement at the center and one copy of the chosen Alice menu on each leaf. The edge state $\tau$ is Bell local at all powers. The [independent-edge theorem](NETWORK.md) therefore gives the whole star law in the form
$$
 \operatorname{Tr}\left[E_{y,b}\bigotimes_{i=1}^n \sigma_{x_i,a_i}\right]
 =\int q(b\mid y,\lambda)\prod_{i=1}^n p_i(a_i\mid x_i,\lambda)\,d\mu(\lambda).
 \tag{4}
$$
Only ordinary locality **with the leaves separated** is needed in (4). A short derivation from two-lab locality is given below.

Multiply (4) by $\bigotimes_i H_{x_i,a_i}$ and sum over all the leaf questions and answers. The left side becomes $L_Z^{\otimes n}(E_{y,b})$. Each factor on the right is positive by (3), so this is (1). The untrusted lab of the new state is the original center.

**Lean.** [switch_lab](Solution/Steering/Switch.lean) proves this case from the original `Merge.localPowersOn` hypothesis, through the negative swap and all product-hidden-state inequalities. [Stable](Solution/Steering/Tests.lean) uses the dual of (1). It allows a new measurement menu at every power and tests the sum of one Hermitian matrix per setting on every product of positive factors. [star_nonneg](Solution/Steering/StarLaw.lean) proves the needed linear form of (4) for arbitrary finite-dimensional edges. Its [sampling estimate](Solution/Steering/Positions.lean) includes each address in the record, predicts the next answer from a short prefix and bounds the bias of fresh questions by a second moment. It does not require the partition lemma below.

## If all steering tests pass

First we need a product refinement of the available hidden states. For any fixed $n$ and menu on Alice, (1) holds for $\rho$ itself. Here is why.

Use $m$ copies of $\rho$ and ask for every placement of the given $n$-site measurement on an ordered sample of distinct positions, ignoring the rest. For this finite list take the common hidden ensemble of states on $B^{\otimes m}$. Taking the marginal at the requested positions gives precisely the prescribed conditional matrix on $n$ registers.

For every state on $m$ registers its marginals on a uniform ordered $n$-sample are close on average to mixtures of product states, uniformly as $m$ grows. For clarity, measure a fixed informationally complete finite POVM with $d_0$ outcomes on the registers in a random order. Write $h_j$ for the expected conditional entropy of outcome $j+1$ given the preceding $j$ outcomes and the order. These numbers decrease from at most $\log d_0$ to at least zero. Take $j$ uniformly from $0$ to $l-1$. Conditional on this prefix, the next $n$ outcomes have expected relative entropy from the product of their conditional marginals at most
$$
 \frac1l\sum_{j<l}\sum_{i=0}^{n-1}(h_j-h_{j+i})
 \le \frac{n(n-1)}{2l}\log d_0 .
$$
The identity on the left follows from the chain rule and exchangeability of the remaining positions in the random order. Pinsker's inequality and a fixed linear inverse to the $n$-fold tomographic measurement give vanishing average trace-norm error as $l\to\infty$, $l+n\le m$. For the product approximation take the tensor product of the conditional one-register states and average over the prefix outcomes. The corresponding average of the true conditional state is the original marginal. The ordered positions of the next $n$ registers are marginally uniform. This is the same sampling estimate as in [the spin argument](SPIN.md#can-correlated-hidden-quantum-states-avoid-the-product-prior) and uses no spin symmetry.

Choose the placement as part of the hidden draw. The original Alice response may depend arbitrarily on the placement, but its probability is bounded by one, so the average approximation error still vanishes for every question and answer. The resulting product-state ensembles are common to the menu. Closedness of their finite-dimensional convex hull gives (1).

Now separate $\rho$ from the separable cone. Choose a Hermitian $W$ on $A\otimes B$ such that
$$
 \operatorname{Tr}[W(X\otimes Y)]\ge0\quad(X,Y\succeq0),
 \qquad \operatorname{Tr}(W\rho)<0.
$$
Define $R$ by $\operatorname{Tr}[X R(Y)]=\operatorname{Tr}[W(X\otimes Y)]$. It is a positive map from matrices on $B$ to matrices on $A$. Put $Z=(\mathrm{id}\otimes R)(\rho)$ on $A\otimes A$. The product refinement makes (1) immediate by applying $R$ to each factor of every hidden operator. No positivity on entangled inputs to $R^{\otimes n}$ is needed. Since $\operatorname{Tr}[F(X\otimes R(Y))]=\operatorname{Tr}[X R(Y)]$, linearity gives (2).

**Lean.** [Simple.stable](Solution/Steering/Refinement.lean) proves the product refinement in dual form. [random_psd](Solution/Steering/RandomMarginal.lean) uses a finite informationally complete measurement and a squared prediction error in place of entropy. The list length is uniform over all hidden states and all choices from the fixed test family at each placement. [Stable.post_map](Solution/Steering/Post.lean) applies the positive map to product factors. [negative_of_slow and negative_of_counterexample](Solution/Steering/Negative.lean) combine the two cases to prove the negative-swap conclusion directly from the slow-overlap hypothesis on an entangled state or from `¬ Merge.LocEqSep`.

## Turning the auxiliary operator into a physical Werner state

Assume (1) and (2), in dimension $d$ on each side. The dimension is at least two since (1) implies nonnegative trace, which equals the swap expectation in dimension one.

A mixture of local unitary conjugates preserves (1). For a power of the mixture fix the whole word of conjugations, rotate the input measurements, and rotate the factors of the resulting hidden list on the output. Thus we can average over $U\otimes U$. This average can be taken as a finite convex combination by compactness.

**No separable noise is required.** The average is Hermitian of the form $aI+bF$, and the swap expectation $d a+d^2 b$ is unchanged and strictly negative. By (1) at one copy, every product input has nonnegative expectation. Orthogonal vectors give $a\ge0$, and identical vectors give $a+b\ge0$. Thus $b<0$, and the two eigenvalues $a+b$ and $a-b$ are nonnegative. The trace is strictly positive. Normalizing now gives a physical Werner state with exactly the original ratio of swap expectation to trace. The identity $F^\Gamma=|\Omega\rangle\langle\Omega|$ for $\Omega=\sum_i |ii\rangle$ proves NPT. This proves statement 3.

**Lean.** [Stable.orbit](Solution/Steering/Orbit.lean) handles arbitrary mixtures of common isometries. [Negative.twirl](Solution/Steering/Twirl.lean) applies the QuantumLib Haar twirl. [Negative.physical](Solution/Steering/Swap.lean) proves positivity, and [Negative.state](Solution/Steering/Physical.lean) gives the normalized state. [Pass.assemble](Solution/Steering/Primal.lean) uses separation of a compact finite-dimensional convex hull to recover the primal model. The [converse](Solution/Steering/Local.lean) constructs Bell-local tables by measuring the hidden products.

A further [Lean consequence](Solution/Steering/Physical.lean) is that the dimension can be increased arbitrarily **while keeping the swap expectation fixed** (`Witness.embed`). Embed both labs by the same isometry and twirl again. The input compressions are unital on the embedded space, and the output embeddings preserve product hidden states. Writing $p=-\operatorname{Tr}(F\rho)>0$, the normalized Werner state in dimension $d$ is proportional to
$$
 I-\alpha_d F,\qquad \alpha_d=(1+dp)/(d+p).
$$
In particular $\alpha_d\to p>0$. Dimension growth here is a consequence of a hypothetical solution.

**[Lean consequence](Solution/Marginals/Alternating.lean).** This gives a dimension-independent test. For every $D$ set $\Lambda_{p,D}(X)=\operatorname{Tr}(X)I_D-pX$. For the same $p>0$, every power of this map would have to send **every** positive matrix to a fully separable one in every $D$. Indeed on the embedded Werner state the conditional matrix is proportional to $\Lambda_{\alpha_d,d}(X)$, so (1) gives this conclusion at $\alpha_d$. Choose $d\ge 2D$ and use [two overlapping subspaces](MAP.md#which-strength-is-which) to set the smaller swap coefficient exactly. In particular, writing $X_S$ for the marginal of an arbitrary multipartite state $X$, the operator
$$
 \sum_{S\subseteq [n]} (-p)^{|S|} X_S\otimes I_{S^c}
$$
would have to be fully separable for every number of parties and every local dimension. The factors in this sum are put back in their original positions.

## A direct finite proof of the star step

This gives (4) without an infinite network representation. Fix the leaf menu, $n$ and the center menu. Take $m$ blocks in the two labs. Alice receives a word of $m$ independent uniform leaf questions and performs the product measurement. Bob receives his setting $y$ and an ordered list $I=(i_1,\ldots,i_n)$ of distinct positions and measures there. Under two-lab locality, condition on any deterministic pair of tables. Alice's answers may depend on **all** $m$ questions. Bob's answer may depend on **all** indices and his setting.

For the estimate choose the indices independently with replacement and extend Bob's answers arbitrarily at collisions. The change costs at most $\binom n2/m$ in event probabilities. For each $y,b$, write $g_{yb}(I)$ for Bob's answer indicator on $[m]^n$. There is a common partition of $[m]$ into at most $K$ cells, with $K$ independent of $m$ and the tables, for which the cell averages $\bar g_{yb}$ satisfy
$$
 \left|\mathbb E_I(g_{yb}-\bar g_{yb})(I)\prod_{j=1}^n 1_{i_j\in S_j}\right|
 \le \delta
$$
for every choice of subsets $S_j$. Indeed refine by all $n$ witnessing subsets whenever a bound fails. Orthogonal projection and Cauchy–Schwarz give an increase of at least $\delta^2$ in the sum of the squared norms of the cell averages. This sum is at most the number of indicators, and each step multiplies the cell count by at most $2^n$. The partition depends on the fixed tables, independently of the actual questions.

At fixed Alice question word the events of obtaining particular question-answer records at the selected positions are exactly products of these indicators of subsets. Thus replacing Bob's response by its cell averages costs at most $\delta$ per specified joint event. Draw the cells of the $n$ indices independently according to their sizes. Conditional on the cells and the word, Alice's sampled records are now independent draws from the empirical record laws within the indicated cells. Bob's replacement law depends only on the cells and $y$.

In each cell replace the empirical question marginal by the uniform law, keeping the empirical conditional answer law and filling unused questions arbitrarily. Averaged over the question word and a size-weighted cell, the $\ell_1$ error is at most $\sqrt{|X|K/m}$ by the binomial variance and Cauchy–Schwarz. The $n$ replacements cost at most $n$ times this. The resulting experiment is local with the leaves separated. The hidden draw includes the tables, the original word and the selected cells. The **new** questions are fresh and independent.

Averaging over the initial table law gives a vanishing error by first taking $m$ large for each $\delta$ and then decreasing $\delta$. Under the quantum law with distinct indices the selected question-answer records have exactly the star law including the uniform leaf questions. Dividing by their fixed positive probability and using closedness of the finite multipartite local polytope proves (4).

## Consequence for tensor-stable positive maps

**Paper.** Let $Z$ satisfy (1) and (2) and put $S(E)=L_Z(E)$. For any positive operator $D$ on $n$ input registers, $S^{\otimes n}(D)$ is fully separable, by scaling $D$ to an effect and using the two-answer menu in (1). Yet the Choi matrix of $S$ is $Z^{\Gamma_{\rm in}}$, which has negative expectation on $\Omega$. In particular $S$ cannot be completely positive or measure-and-prepare.

Writing $T$ for matrix transpose, $S\otimes(T\circ S)$ remains positive at all powers, since any partial transpose of a fully separable output is positive. It is neither completely positive nor completely copositive. Its Choi matrix has a first factor with a negative eigenvalue, and after output transpose the second factor has a negative eigenvalue. The companion factor in each case has a positive eigenvalue since $S$ is nonzero and positive. This is the same tensor trick as in [Müller-Hermes, Reeb and Wolf, Theorem 5](https://arxiv.org/abs/1502.05630).

**Open.** The argument establishes necessary consequences of a hypothetical slow-loss model even with two completely unrestricted classical labs. It supplies neither that model at $21/100$ nor a proof that the Werner states in statement 3 must eventually steer.
