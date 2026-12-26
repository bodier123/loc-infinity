# A Bell obstruction from rotated triples

**Lean theorem.** In the physical spin family
$$
 \rho_t=\frac1{16}\left(I+t\sum_{j=1}^5\Gamma_j\otimes\Gamma_j\right),
 \qquad 0\le t\le 1/3,
$$
Bell locality at every length implies
$$
 t\le \frac{385088920}{1162261467}=0.331327270957\ldots .
\tag{1}
$$
For instance $t=83/250$ gives a **full-rank PPT state** with a Bell violation on a finite power. Every effect used on either side uses at most three spin directions per register, but the directions rotate with the setting. [The formal proof](Solution/Matching/Spin.lean) uses the [direct finite game](#direct-finite-bell-game) with the estimates detailed at the end of this note. It gives no useful small copy count. It does not exclude $21/100$ or settle N12. The [state calculation](Solution/SpinState.lean) gives $16\rho_t\succeq(1-3t)I$ and unitary equivalence to its partial transpose.

The infinite-dimensional argument below and the explicit entropy estimate in the overlap section are on paper. Lean proves the failure of `localPowersOn` and [exponential overlap loss](REPETITION.md) by a finite argument.

The premise allows a completely new hidden distribution and arbitrary whole-measurement responses on both sides at every size. By the [overlap criterion](#why-this-also-costs-exponential-overlap), a failure means there is a fixed finite experiment whose repetitions have exponentially small overlap with every local word model. As a control, ordinary correlated bits work with overlap one even on the networks used here. On each edge sample the pair of bits, then use the bits incident to each vertex in its own classical measurement.

## A finite menu with a vector of scores

Write $\Gamma(v)=\sum_i v_i\Gamma_i$ for the five Hermitian anticommuting spin generators. Fix a length $k$. At each port choose a real orthonormal triple $v_1,v_2,v_3$ in $\mathbb R^5$. Write $P$ for projection onto its span. The frames can differ between ports. In a word $x\in\{0,1,2,3\}^k$ replace each nonzero letter by the corresponding $\Gamma(v_j)$ at that port and a zero by $I$. Denote the tensor product by $G_x$.

For these fixed frames there is a finite random setting $s$, a POVM $(M_{s,o})_o$ and real scores $F_x(s,o)$ such that
$$
 \mathbb E_s\sum_o F_x(s,o)M_{s,o}=G_x,
 \qquad
 \left\|\mathbb E_s\sum_o p(o\mid s)F(s,o)\right\|_2
 \le C_k 2^{k/2},
\tag{2}
$$
for **any** stochastic choice of the whole answer given the setting. Here $C_k$ grows only polynomially.

Use the sign construction at the end of [LIMIT.md](LIMIT.md#a-finite-proof-in-lean), doubling its scores. At each port extend the frame to an orthonormal basis and use the two rank-two sectors of $i\Gamma(v_4)\Gamma(v_5)$. This is a Hermitian involution that commutes with the active generators, has trace zero and anticommutes with both omitted generators. Let $P_a$ be the product of the sector projections indexed by a sign word $a$. Put $H_{a,x}=P_aG_xP_a$. For fixed $a$ these operators are trace-orthogonal with squared Hilbert–Schmidt norm $2^k$. Indeed, on each sector the three active generators are anticommuting involutions. Each has trace zero by conjugating with another one, and their pairwise products have trace zero by anticommutation.

Let $D=4^k$, let $m_u$ be the rows of a Walsh sign matrix of order $D$, and let $s=(g,h)$ be two independent uniform sign vectors of length $D$. For each answer $o=(a,u,c)$ with $c\in\{1,-1,i,-i\}$ use
$$
 g_u=m_u\odot g,\quad h_u=m_u\odot h,\quad w=g_u+c h_u,
 \quad M_{s,o}=\frac{P_a w w^* P_a}{8D},
 \quad F_x(s,o)=2\operatorname{Re}(c\,g_u^T H_{a,x} h_u).
$$
Summing $ww^*$ over $c$ removes the two mixed terms. Summing over $u$ then gives $8D I$, proving normalization. For any Hermitian $H$,
$$
 \mathbb E_s\sum_c\operatorname{Re}(c\,g_u^T Hh_u)ww^*=4H.
$$
In the phase sum only the two mixed terms survive, giving $2H$ each in expectation by the independent sign covariances and Hermiticity. Use $P_aH_{a,x}P_a=H_{a,x}$ and $\sum_a H_{a,x}=G_x$ to get the first identity of (2).

For any real unit vector $d$ the combination $H=\sum_x d_x H_{a,x}$ has squared Hilbert–Schmidt norm $2^k$. The [sign moment bound](Solution/SpinProbe.lean) gives
$$
 \mathbb E_s |d\cdot F(s,o)|^{2r}
 \le 2^{2r}\left(\frac{(2r)!}{r!}\right)^2 2^{kr}.
$$
Take $r=k\ge1$, sum over the $4\cdot 8^k$ possible answers, and take the $2k$-th root. This bounds $\mathbb E_s\max_o|d\cdot F(s,o)|$ and proves (2), for example with $C_k=24k$.

## Contracting many copies of this menu

Give each port an auxiliary real six-dimensional coordinate with basis $e_0,\ldots,e_5$. For $b>0$ send the four score coordinates into it by
$$
 D_P e_0=e_0,\qquad D_P e_j=b(0,v_j)\quad(1\le j\le3).
$$
The notation includes the ordered frame. Choose independent frames at the ports from a finite law with $\mathbb EP=3I/5$. The local score vector in auxiliary coordinates is obtained by applying the tensor product of the $D_P$ to $F$. The frame choices are part of the measurement setting. All these averages use independent choices at different vertices.

Take $L$ vertices on each side, each using this $k$-port menu. Match all $kL$ ports on the left to those on the right by **any permutation** $\sigma$. Put one copy of the state on each edge. Multiply the scores at the vertices, summing over one common auxiliary coordinate per edge. Equivalently this is the usual contraction of the score tensors along the matching.

By (2) the operator-valued mean score factors across ports. At a port the entry in coordinate zero is $I$, and entry $j>0$ is
$b\sum_i(\mathbb EP)_{ji}\Gamma_i=(3b/5)\Gamma_j$.
Thus **every matching** has quantum mean
$$
 \left(1+\frac95 b^2t\right)^{kL}.
\tag{3}
$$

Under the all-length locality hypothesis, apply [the independent-edge theorem](NETWORK.md) to this finite menu. We get one pair of stochastic kernels, valid on all of these graphs for all $L$. On each side take the conditional expectation of the auxiliary score vector, averaging over the local random settings and answers at fixed labels $u_1,\ldots,u_k$. This gives two real tensors $A,B$ in $H^{\otimes k}$ for $H=L^2([0,1];\mathbb C^6)$. We use the complex Hilbert space also for real tensors. Independence of the labels gives the classical mean
$$
 \langle A^{\otimes L},\sigma B^{\otimes L}\rangle .
$$
It must equal (3) for every $\sigma$. The matchings occur only in the proof. No graph restriction on the laboratories is assumed in the Bell problem.

## What averaging the matchings forces

For a Hilbert tensor $T\in H^{\otimes k}$ put
$$
 p(T)=\sup_{\|h\|=1}|\langle h^{\otimes k},T\rangle|.
$$
Here **complex** unit vectors are essential. Let $S_m$ denote orthogonal symmetrization over all $m$ legs. Then
$$
 \lim_{L\to\infty}\|S_{kL} T^{\otimes L}\|^{1/L}=p(T).
\tag{4}
$$
The lower bound follows by testing against $h^{\otimes kL}$. In complex dimension $d$ the mean of the projectors onto $h^{\otimes m}$ for uniform unit $h$ is $S_m/\binom{m+d-1}{d-1}$. For instance, expand the corresponding moment for independent standard complex Gaussians. Pairing the $m$ ordinary factors with the $m$ conjugates gives $m!S_m$. The radial moment is $d(d+1)\cdots(d+m-1)$. Thus the upper bound on the norm is $p(T)^L$ times the square root of a polynomial in $L$.

In infinite dimension project $T$ onto a finite-dimensional tensor power to get $T_0$ with $\|T-T_0\|\le\eta$. We have $p(T_0)\le p(T)$. The norm of a symmetrized tensor product is at most the product of the norms after separately symmetrizing either group, since full symmetrization absorbs both projections. Expand $(T_0+(T-T_0))^{\otimes L}$. The same polynomial factor at $m=kL$ bounds all smaller degrees, giving the upper bound with $p(T)+\eta$. Let $\eta$ decrease to zero.

Average (3) over $\sigma$ and use Cauchy–Schwarz on the two symmetrizations. By (4),
$$
 \left(1+\frac95 b^2t\right)^k\le p(A)p(B).
\tag{5}
$$
For $h=(h_0,v)$ with $h_0\in\mathbb C$, $v\in\mathbb C^5$ set
$$
 B(b)=\max_{|h_0|^2+\|v\|^2=1}
 \mathbb E_P\sqrt{|h_0|^2+b^2\|Pv\|^2}.
$$
To test $A$ against a unit $h\in H$, first fix all the labels and frames. Contract the vector in (2) against the tensor product of $D_P^*h(u)$ on the individual ports. Its absolute value is at most $C_k2^{k/2}$ times the product of their lengths. Average using independence of the frames and labels. By homogeneity and $\int\|h(u)\|\,du\le1$ this gives $p(A)\le C_k2^{k/2}B(b)^k$, and likewise for $B$. Taking $k$-th roots in (5) and then letting $k$ grow gives
$$
 1+\frac95 b^2t\le 2B(b)^2 .
\tag{6}
$$
The order of the limits matters. The kernels can change with $k$. At fixed $k$ they work at every $L$.

## A finite choice forcing a strict gap

Use the uniform signed permutations of a coordinate triple with probability $1/7$. With probability $6/7$ use the uniform signed permutations of the triple
$$
 e_1,\quad(e_2+e_3)/\sqrt2,\quad(e_4+e_5)/\sqrt2 .
$$
Both give $\mathbb EP=3I/5$. The mean sum of squares of diagonal entries is $(3+6\cdot 2)/7=15/7$. Using $\operatorname{Tr} P=\operatorname{Tr}P^2=3$, this gives, for $i\ne j$,
$$
 \mathbb E P_{ii}^2=3/7,\quad
 \mathbb E P_{ii}P_{jj}=12/35,\quad
 \mathbb E P_{ij}^2=3/70.
$$
Sign averaging kills the other mixed terms. Consequently for real symmetric $W$,
$$
 \operatorname{Var}(\operatorname{Tr}(PW))=
 \frac3{35}\left(\operatorname{Tr}(W^2)-(\operatorname{Tr}W)^2/5\right).
$$
For complex $v$ use $W=\operatorname{Re}(vv^*)$, a positive real matrix of rank at most two and trace $x=\|v\|^2$. Then $\|Pv\|^2=\operatorname{Tr}(PW)$ has variance at least $9x^2/350$.

Take $b^2=27/16$ and $\epsilon=1/80$. For a unit $(h_0,v)$ the expression under the square root is $Y=1-x+b^2\|Pv\|^2$, with $0\le Y\le2$, $\mathbb E Y=1+\epsilon x$ and $\operatorname{Var}(Y)\ge (1+\epsilon)^2x^2/14$. Since
$$
 1+(Y-1)/2-\sqrt Y=\frac{(Y-1)^2}{2(1+\sqrt Y)^2}\ge\frac{(Y-1)^2}{12},
$$
we obtain
$$
 B(b)\le\max_{0\le x\le1}
 \left(1+\epsilon x/2-\frac{(1+\epsilon)^2x^2}{168}\right)
 \le 1+\frac{21}{2\cdot81^2}=\frac{4381}{4374}.
$$
Substitution in (6) proves (1). The [arithmetic check](scripts/spin_matching.py) verifies all first and second projection moments, the rational bound, and the strict inequality $W<\sqrt V$ below for $t=83/250$ and $k=65536$. The block size $k$ is only one of the parameters of the Bell game.

For coordinate triples alone a unit $v$ with equal absolute entries has $\|Pv\|^2=3/5$ for every choice. There is no variance gain. This agrees with the [exact coordinate model at $1/3$](CONTEXT.md). For arbitrarily rotated triples the [two-sided model](CONTEXT.md#arbitrary-rotations) still works through $0.2700819\ldots$ at all lengths. Reaching $21/100$ requires measurements outside this class.


## Direct finite Bell game

Here is an alternative to taking the limit of kernels in [NETWORK.md](NETWORK.md). It specifies a single finite game with a strict gap for each $t$ above (1). It uses only the sampling estimate from section 1 of that proof. In particular this argument does not require compactness of labeled networks or a spectral trace theorem in infinite dimension.

Fix $b^2=27/16$, $B_*=4381/4374$ and $C_k=24k$. Choose $k\ge1$ large enough that
$$
 W=C_k(\sqrt2 B_*)^k <\sqrt V,\qquad V=(1+9b^2t/5)^k .
$$
This is possible by the strict numerical hypothesis. Set $R=2\cdot4^k(2b)^k$. Every auxiliary answer score vector has norm at most $R$ by $\|H_{a,x}\|_{\rm op}\le1$ and $\|g_u\|=\|h_u\|=2^k$. Let
$$
 \eta=\frac{\sqrt V-W}{2k},\qquad
 d=\max(1,\lceil 2R^2/\eta^2\rceil),\qquad
 U_L=e^{kR^2/\eta^2}(L+1)^{kd/2}(W+k\eta)^L .
$$
Choose $L$ with $U_L^2<V^L$. Use a uniform permutation of the $L$ vertices **independently for each port number**, matching only equal port numbers. This still gives (3) on every matching.

### A dimension-independent estimate

Suppose $T\in H_1\otimes\cdots\otimes H_k$ for finite-dimensional complex Hilbert spaces, of norm at most $R$, and
$$
 \sup_{\|h_1\|=\cdots=\|h_k\|=1}
 |\langle h_1\otimes\cdots\otimes h_k,T\rangle|\le W.
$$
Write $\Pi_L$ for the product of the $k$ separate symmetrizations of the $L$ copies of each leg. Then
$$
 \|\Pi_L T^{\otimes L}\|\le U_L .
\tag{7}
$$
To prove this, across each leg versus the rest, keep the left singular directions of $T$ of squared singular value greater than $\eta^2/2$. Let $P_i$ be this projection on leg $i$. Its rank is at most $d$. Write
$$
 T=T_0+\sum_{i=1}^k E_i,\qquad
 T_0=P_1\cdots P_k T,\quad
 E_i=P_1\cdots P_{i-1}(I-P_i)T .
$$
The product-vector bound for $T_0$ is still $W$. By the complex sphere moment used in (4), now separately on each of the $k$ legs of dimension at most $d$,
$$
 \|\Pi_j T_0^{\otimes j}\|\le (j+1)^{kd/2} W^j .
$$
Indeed the number of monomials of degree $j$ in $d$ variables is at most $(j+1)^d$. Zero projections give the bound directly.

Across leg $i$ the squared singular values $\lambda_a$ of $E_i$ satisfy $\max_a\lambda_a\le\eta^2/2$ and $\sum_a\lambda_a\le R^2$. The other projections act by contractions on the opposite side of this flattening. Symmetrizing just leg $i$ of $E_i^{\otimes j}$ gives squared norm
$$
 \sum_{m_1+\cdots+m_r=j}\prod_{a=1}^r\lambda_a^{m_a}
 \le \eta^{2j}\prod_a(1-\lambda_a/\eta^2)^{-1}
 \le \eta^{2j} e^{2R^2/\eta^2}.
$$
For the identity expand in a Schmidt basis. Words of a fixed multiplicity pattern remain orthogonal on the opposite side. On leg $i$ the squared norm after averaging each basis word is the reciprocal of the number of words in that pattern. This cancels their count. The last inequality uses $-\log(1-x)\le2x$ for $0\le x\le1/2$.

In the expansion of $T^{\otimes L}$ the projection $\Pi_L$ absorbs separate symmetrizations of each collection of equal terms. Bound the norm of each summand by the product of the bounds just obtained, then use the multinomial theorem. This proves (7) uniformly in the dimensions.

### Questions and payoff

Let $m$ be large with $s_0=\lfloor\sqrt m\rfloor$ and $s_0+L<m$. Set $n=m^3$. Each party gets $m$ ordered groups. Each group contains an ordered list of $k$ indices from $[n]$ and an independent random setting of the menu (frames and signs). Select $L$ positions on either side independently without replacement in uniform random order, keeping these positions secret. Use the matching above on the selected groups. Each matched edge gets an independent uniform index in $[n]$, used by both endpoints. Put fresh independent uniform indices in every remaining slot. All settings are independent, including on the two ends of an edge.

Each party returns one answer per group. The verifier contracts the auxiliary score vectors of the selected groups according to the matching as above. This is a real score of absolute value at most $R^{2L}$, by the norm bound on the two tensor products. The verifier's private choices can be averaged out conditional on the two input lists to obtain an ordinary Bell functional.

Use $n$ copies. Unless an index repeats within a lab, do the indicated measurements on the disjoint groups there. On a repetition use a fixed answer list in that lab. If neither lab has a repetition, summing out the dummy answers leaves exactly the active graph. The good event depends only on indices and has failure probability at most $2\binom{mk}{2}/n$. Thus the quantum mean is at least
$$
 V^L-4R^{2L}\binom{mk}{2}/n .
$$

### Classical bound against full lists

Fix two deterministic tables. Within either party the groups are iid, even at fixed matching. The sampling estimate in [NETWORK.md](NETWORK.md#1-sampling-a-few-groups-from-a-lab), applied with $L$ samples and prefix length uniform from $0$ through $s_0-1$, has total variation error at most
$$
 \delta_m=
 \left[\frac{\log(4\cdot 8^k)}{2}
 \left(\frac{L(L-1)m}{2s_0(m-s_0-L)}
      +\frac{Ls_0}{m-s_0}\right)\right]^{1/2}
       +\frac{\binom L2}{m-s_0}.
$$
Here the first term uses Pinsker and the entropy range bound when telescoping, and the last is the cost of sampling positions with replacement. The bound does not depend on $n$. Each side is approximated by a mixture of iid one-group rules, with the same input law as before.

Conditional on the selected groups' inputs and the matching, the positions and dummy groups in the two labs are independent across labs. Hence the joint error is at most $2\delta_m$. In detail, the error of a conditional answer kernel is integrated over the true marginal of its own active inputs, exactly the law used for the one-party estimate. No rare-event conditioning on a match is involved. The mixing measures are independent of the matching and fresh inputs.

For each resulting pair of rules use $H_i=L^2([n];\mathbb C^6)$ with uniform measure. Their decoded conditional tensors $A,B$ satisfy the hypothesis of (7). The product-vector estimate follows from (2) exactly as for (5), this time with a different unit test function at each port. Averaging over the independent matchings now gives $\langle\Pi_L A^{\otimes L},\Pi_L B^{\otimes L}\rangle\le U_L^2$. Taking the mixture and allowing for the total variation error gives a classical upper bound
$$
 U_L^2+4R^{2L}\delta_m .
$$
Choose $m$ so that $4R^{2L}(\delta_m+\binom{mk}{2}/n)<V^L-U_L^2$. This is possible since $k,L$ were fixed first. The strict Bell gap follows.

### Why this also costs exponential overlap

**Paper proof with an explicit rate.** The [Lean proof](Solution/Repetition/Overlap.lean) instead maximizes a density power over rectangles and proves the existence of a strictly positive exponent.

For completeness the strict gap suffices with uniform independent questions. Reweight the finite functional under this law, then shift and rescale all scores into $[0,1]$. Let the classical mean be $v$ and the quantum mean exceed $v+u$ for some $u>0$. On $N$ repetitions, the quantum probability of missing this threshold decays exponentially by Hoeffding.

For a deterministic classical word strategy condition the whole record on passing, an event of probability $p>0$. Write $D=-\log p$ and let $U_i,V_i$ be each side's question and answer for round $i$. Under the conditional law $I(U^N;V^N)\le D$ since the two records were originally independent. Start with $S$ constant. Whenever $I(U_i;V_i\mid S)>\varepsilon$, adjoin this pair of records to $S$. The index is chosen using the conditional mutual information averaged over $S$. By the chain rule each step decreases $I(U^N;V^N\mid S)$ by at least $\varepsilon$. Thus $H(S)\le C D/\varepsilon$ where $C$ is the log of the joint record alphabet size.

At each $i$ a legitimate one-round strategy samples $S$ by its marginal, receives fresh independent uniform questions, then uses the two conditional answer laws given the respective question and $S$. The divergence to this strategy including $S$, from the conditioned one-round law, is
$$
 I(U_i;V_i\mid S)+\log(|X||Y|)-H(X_i\mid S)-H(Y_i\mid S)
$$
for question sets $X,Y$. Its average over $i$ is at most $\varepsilon+(D+H(S))/N$ by entropy subadditivity and the question entropy loss $D$. The average score gap is at least $u$. Pinsker therefore gives $2u^2\le\varepsilon+(D+H(S))/N$. With $\varepsilon=u^2$ we get $D\ge Nu^4/(C+u^2)$. This is uniform in the tables and so bounds the pass probability for mixtures too. Splitting the overlap on the pass event bounds it by the sum of the two exponentially small errors.

## Lean proof of the matching bound

[shuffle_eventually](Solution/Matching/Shuffles.lean) proves the rate needed from (7), uniformly over all finite alphabets. The argument uses different constants. In this section $W$ bounds the **squared** product-test norm and $R$ the **squared** Hilbert norm. Given any $V>W$, all sufficiently large $L$ give
$$
 \mathbb E_\sigma\sum_b\prod_j T((b_{\sigma_i(j),i})_i)\prod_j S(b_j)
 \le V^L
$$
whenever both real arrays have the stated bounds. The input alphabet, $T$ and $S$ can all depend on $L$. The tests in the hypothesis still use complex vectors.

Here is the finite proof. Draw independent complex coordinates matching the moments of standard complex Gaussians through bidegree $(L,L)$. [Quadrature](Solution/Matching/Quadrature.lean) obtains these from roots of unity and a finite spectral measure. For $T$ of order $k$ write $Z_T$ for evaluation on $k$ independent such vectors and $m(T)=\mathbb E|Z_T|^{2L}$. [Wick pairing](Solution/Matching/Wick.lean) gives the displayed left side times $(L!)^k$ as the real part of $\mathbb E Z_T^L\overline{Z_S^L}$. Bound this by $(m(T)+m(S))/2$.

For $0<\delta\le1$ set $d=\delta^{-2}$ and $(d)_L=d(d+1)\cdots(d+L-1)$. The [induction](Solution/Matching/Moment.lean) proves
$$
 m(T)\le (d)_L^k \left[(1+\delta)^k(W+k\delta\|T\|^2)\right]^L.
$$
For the step from $k$ to $k+1$, write $R=\|T\|^2$. Diagonalize the map contracting the first leg, with squared singular values $s_i$ summing to $R$. The linear-form moment is invariant under this basis change. Contract by $v$ to get a tensor of squared norm $\sum_i s_i|v_i|^2$. On indices $s_i>\delta^2 R$ use the product bound, on the others use the full norm of the contraction there. Splitting the squared modulus of a sum with factors $1+\delta,1+\delta^{-1}$, the product bound for the new tensor **plus** $k\delta$ times its squared norm is at most $\sum_i c_i|v_i|^2$ with
$$
 c_i=k\delta s_i+
 \begin{cases}
 (1+\delta)W & s_i>\delta^2R,\\
 (1+\delta^{-1})s_i & s_i\le\delta^2 R .
 \end{cases}
$$
Put $M=(1+\delta)(W+(k+1)\delta R)$. The [coefficient estimates](Solution/Matching/SpectrumBound.lean) give $c_i\le M$ and $\delta^2R c_i\le M s_i$, so $\sum_i c_i\le dM$ (also immediate for $R=0$). By the [weighted moment bound](Solution/Matching/Quadratic.lean) the $L$-th moment is at most $(d)_L M^L$. Indeed, multiplying a monomial of degree $j$ in the squared moduli by the quadratic form increases its mean by a factor at most $\sum_i c_i + j\max_i c_i$. This proves the induction. Finally $(d)_L/L! \le (1+\delta)^L$ eventually, and [choosing $\delta$ sufficiently small](Solution/Matching/Rate.lean) yields the claim.

## Lean theorem for arbitrary finite menus

[Decodes.nonlocal](Solution/Matching/Obstruction.lean) takes a finite vector of scores $F$ for a POVM on $k$ registers, a finite coordinate set $C$ and operators $A_c$ on one register. It assumes
$$
 \mathbb E_x\sum_y F(x,y,c)M_{x,y}=\bigotimes_i A_{c_i},
 \qquad c\in C^k.
$$
If the squared product-test bound for $\mathbb E_x\sum_y p(y\mid x)F(x,y,\cdot)$ holds with $W$ for every stochastic $p$, and
$$
 0\le W < \left(\sum_{a\in C}\operatorname{Tr}((A_a\otimes A_a)\rho)\right)^k ,
$$
then `¬ localPowersOn ρ`. Both laboratories use the same menu. The theorem applies to any density matrix on two equal finite-dimensional spaces. The menu is finite with uniform settings and the trace sum is required to be real.

The [proof against whole lists](Solution/Matching/Classical.lean) combines the preceding matching estimate with the [sampling argument](Solution/Matching/Coupling.lean). It uses positions sampled with replacement. The [collision estimate](Solution/Matching/Clean.lean) charges separately for the two position lists and for repetition among any of the active or dummy physical indices, including unused dummies. The [actual measurements](Solution/Matching/Play.lean) give a fixed answer list on an input with a collision in that laboratory. The [scored quantum mean](Solution/Matching/Average.lean) is calculated on the disjoint samples. Every run counts in the Bell functional.

### Spin instantiation in Lean

The [operator identity](Solution/Matching/Signal.lean) and [uniform bound on the decoded vector](Solution/Matching/Vector.lean) hold for the same sign menu. [The one-port test](Solution/Matching/SignGame.lean) absorbs its overhead using a fixed sufficiently high even moment and then a sufficiently long group. It also accounts for the enlarged setting that includes the independent rotation at every port. [Reflections](Solution/Matching/Reflection.lean) implement each orthonormal triple up to signs, which cancel between the operators and the scores.

The [finite frame law](Solution/Matching/Frames.lean), [moment calculation](Solution/Matching/Design.lean) and [square-root estimate](Solution/Matching/Jensen.lean) give the exact constants in (1). In the [one-port calculation](Solution/Matching/SpinPort.lean) the scores decode $I$ and $(3b/5)\Gamma_i$ with $b^2=27/16$. This gives the mean $1+243t/80$. The [conclusion](Solution/Matching/Spin.lean) follows by comparison with $2(4381/4374)^2$. The theorem `Werner.Spin.Detector.example_ppt_nonlocal` checks rank 16, positive partial transpose, entanglement and failure of all-copy locality for one and the same state.
