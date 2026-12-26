# Choosing the shared signal before the questions

**Paper results.** Reweighting a Gaussian signal itself fixes [the bit calibration error](WORDS.md). Averaging the weights over questions fails already for two ordinary pairs of signs. There is also a more general leak if one tries to prove subexponential overlap **including** the signal. The second result allows interactions depending on the full empirical table of two words. It concerns that proof strategy, and by itself need not bound overlap after the signal is discarded.

## The bit control and the next test

For one pair of fair signs of correlation $0<t<1$, take $s^2=\operatorname{atanh}t$. Both parties answer $a$ with probability $e^{s a g}/(2\cosh(sg))$, independently given $g$. Change the standard Gaussian law by the density proportional to $\cosh^2(sg)$. Then the two denominators cancel and the pair probabilities are proportional to $e^{s^2 ab}$. Independent repeats give overlap one.

Now let each party choose which of **two** independent pairs to read. With two standard Gaussian coordinates put $Z_i=\cosh(sg_i)$. Reweighting by $Z_iZ_j$ would give the correct law for a known pair of settings $i,j$. Instead reweight by the average $(Z_1+Z_2)^2/4$ before either question is known. When both read the first coordinate the resulting correlation is strictly below $t$. Indeed relative to the successful density proportional to $Z_1^2$ the marginal density ratio is proportional to
$$
 1+2\mathbb E[Z_2]/Z_1+\mathbb E[Z_2^2]/Z_1^2 .
$$
It decreases strictly in $|g_1|$, whereas the conditional correlation $\tanh^2(sg_1)$ increases strictly. Averaging over independent question words just gives the product of these incorrect samplers. The overlap decays exponentially by the product affinity bound. Discard this rule. The control itself is easy, for example by using the successful single-pair change of density on each coordinate separately.

## A leak for whole-word interactions

Let $U=(X,A)$ and $V=(Y,B)$ be the two records in a finite experiment with independent questions and strictly positive joint law $P$. Write $p,q$ for its marginals and $K(u,v)=P(u,v)/(p(u)q(v))$. Assume nonsignaling. In particular the conditional answer law of $A$ given $X=x,V=v$ is $p(a\mid x)K((x,a),v)$.

Use a standard Gaussian $G$ in any finite dimension that can grow with $N$. Consider the unnormalized weight of a record word
$$
 p^{\otimes N}(u)\exp\{\langle G,F_N(u)\rangle-\|F_N(u)\|^2/2\}
$$
on Alice, and the analogous weight with $q,H_N$ on Bob. In this section $u,v$ also denote words when specified. Assume
$$
 \langle F_N(u),H_N(v)\rangle = N f(\widehat P_{u,v}),\qquad
 \langle H_N(v),H_N(v')\rangle = N h(\widehat P_{v,v'}),
\tag{1}
$$
where hats denote joint empirical distributions. Assume $f,h$ are bounded, $f$ is continuously differentiable near $P$ and $h$ twice continuously differentiable at interior points. No smoothness at the diagonal law of $(V,V)$ is needed.

Multiplying the two weights and the Gaussian law, then normalizing together, gives a joint law $J_N$ of records and signal. Its record marginal is proportional to $p^{\otimes N} q^{\otimes N}\exp(N f(\widehat P))$, and
$$
 G\mid u,v\ \sim\ \mathcal N(F_N(u)+H_N(v),I).
$$
This is a tempting way to design a signal. To use it locally one would like to keep the successful records while drawing the signal before the questions.

**Claim.** Suppose the law of the vector $(K(U,v'))_{v'}$ conditional on $X=x$ is different for two choices of $x$. There is a fixed neighborhood of $P$ such that, on words having empirical table in this neighborhood, the overlap of $J_N$ with **any** law of $(U^N,V^N,G)$ having $X^N\sim p_X^{\otimes N}$ independent of $(G,V^N)$ is at most $\exp(-\Omega(N))$. Every legitimate shared signal in a local model with independent questions has this independence.

The exception to the hypothesis is genuinely local. If those vector laws agree, share a sample $r$ of the vector, let Alice draw her answer conditional on $x,r$, and let Bob use $q(b\mid y)r(y,b)$. Nonsignaling ensures normalization and this gives $P$. The hypothesis can still hold in a local experiment, for instance the two independent bit pairs above.

### Proof

If $P$ does not maximize $f(Q)-D(Q\Vert p\otimes q)$, the probability of a sufficiently small neighborhood is exponentially small under $J_N$ provided a strictly better value is approximable by types. To avoid any boundary regularity issue we need only consider a better **nearby** value. If $P$ is not stationary, differentiability gives just such a value. The type estimate follows by the multinomial formula, with polynomially many types. So we can assume
$$
 (\partial_{u,v'}-\partial_{u,v_0}) f(P)
   =\log K(u,v')-\log K(u,v_0)
\tag{2}
$$
for every pair $v',v_0$, using derivatives tangent to the simplex.

Given $v$, define a vector $D_{i,v'}(v)$ by the following random change of Bob's word **inside the function** $H_N$. At every position except $i$ independently keep the letter with probability $1-\delta$ and draw a fresh one from $q$ otherwise, with $\delta>0$ small and fixed. Take the expected difference in $H_N$ between putting $v'$ and putting a fixed reference $v_0$ at position $i$. Use the same changes for the two evaluations. Form the statistic, computable from the signal and Bob's records alone,
$$
 T_{i,v'}=\langle G-H_N(v),D_{i,v'}(v)\rangle .
$$

Conditional on $u,v$ under $J_N$ the vector $T$ is Gaussian. Its mean in row $i$ is uniformly close to
$$
 r(u_i)=(\log K(u_i,v')-\log K(u_i,v_0))_{v'} .
$$
Indeed by (1) the mean is the expected first difference of $N f$ with empirical change of order $1/N$. For types near $P$ the modified table concentrates near $(1-\delta)P+\delta p\otimes q$. Use (2), taking $\delta$ and the neighborhood sufficiently small. The tails outside a fixed small ball are exponentially small by Hoeffding and cost at most $O(N)$ by boundedness. The error can thus be made arbitrarily small for all sufficiently large $N$.

The covariance of $T$ has operator norm bounded independently of $N$ and of the words. Its entries are inner products of the $D$'s, hence expected mixed differences of $N h$ with **independent** changes of the two words. Outside the one or two indicated positions, the empirical table of the two changed words concentrates in a compact subset of the interior, since its mean has entries bounded below by $\delta^2\min_w q(w)^2$ up to $O(1/N)$. The tails again cost $O(N)$ times an exponentially small probability. Distinct positions change different letters so the mixed difference is $O(1/N)$ by the second derivative bound. On the same position the bound is $O(1)$ by the first derivative estimate. The absolute row sums are bounded. Moreover each diagonal block depends only on $v_i$ and the type of $v$ by permutation symmetry.

The vector $r(U)$ determines the whole vector of $K$ values by $\sum_{v'}q(v')K(U,v')=1$. For some fixed $v_*$ the law of $r(U)$ given $X=x,V=v_*$ therefore differs across $x$. In fact this just reweights the hypothesized distinct laws by the same strictly positive coordinate $K(U,v_*)$, with normalizing constant one. Choose a real function $c(x)$ with $\mathbb E c(X)=0$ and a vector $\theta$ such that
$$
 \mathbb E_P\, 1_{\{V=v_*\}} c(X)\exp(i\theta\cdot r(U))\ne0 .
$$
This uses uniqueness of the characteristic function on a finite support. Take a real or imaginary part, with sign chosen to make the expectation positive. Use this same choice in the test statistic
$$
 \frac1N\sum_i 1_{\{v_i=v_*\}} c(x_i)
          \exp(i\theta\cdot T_i).
\tag{3}
$$
Conditional Gaussian averaging multiplies those terms by a common positive factor $\exp(-\theta^T\Sigma_*\theta/2)$ bounded below for fixed $\delta$, where $\Sigma_*$ is the diagonal covariance block for $v_i=v_*$. The mean approximation affects the terms **before** applying that common factor. Therefore for small enough $\delta$ and neighborhood the conditional mean of the real test is bounded below by a positive constant.

The test as a function of $G$ has Lipschitz constant $O(N^{-1/2})$, by the covariance norm bound and the gradient in the $T$ variables. Gaussian concentration gives exponentially small probability of falling below half the lower bound on the specified types. In any law satisfying the required independence, condition on $G,v$. The $x_i$ are iid, the summands have mean zero and Hoeffding gives exponentially small probability of exceeding that threshold. Split the restricted overlap according to the test to conclude.

**Limit of the argument.** Applying the requested overlap criterion to the **outputs alone** allows completely different conditional signal laws given the same outputs. The leak excludes matching the joint law including this signal at subexponential cost. It does not exclude every use of a Gaussian seed.
