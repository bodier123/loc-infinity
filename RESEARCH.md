# All-copy research log

I started from main at `b74a426` after #7 and #8. I read [AUDIT.md](AUDIT.md) before picking a model. The trusted statement is [AllCopies.any](checks/judge/Challenge.lean). The test allows a fresh law for each length and menu. Within each menu the law has to explain every setting pair and every outcome, including failures.

## What the existing obstructions rule out

* A fixed hidden quantum state on Bob's side with a signed linear response on Alice's side can be useful at a given length. The [correlated pooling obstruction](paper/correlated.tex) precludes the all-length version of its sufficient inequality even if the law is changed at every length. A failed pooling test says nothing by itself about the local polytope.
* Extending all the high-order masks to the low orders loses positivity on a single coordinate event. The physical positive-parameter direction has very different signs. I did not assume the missing mask bound.
* Distillability excludes a possible counterexample by [Zhang, Wang and Chen](https://arxiv.org/abs/2612.26335) and [Barizien et al.](https://arxiv.org/abs/2612.24527). Failure of filtered realignment gives no local model. [Kuprel, §§9.1 and 9.4](https://github.com/Kuprel/oqm-n12/blob/ab96b8b7c286f709bd407e6b0fcf12d43830f0ee/N12.tex) gives a composition of two PPT maps for which that test fails on all powers, but a finite game can be won perfectly.

## Three rays and two grids

**Accepted by the trusted judge.** The [Comparator run](https://github.com/bodier123/loc-infinity/actions/runs/51882542479/job/160405081595) on main at `b74a426` verified [`a2087f7`](https://github.com/bodier123/loc-infinity/commit/a2087f701ad650ffd95620cfac595dcdd1b4ea29) on 26 December 2026. The requested verification step returned success and printed `Comparator accepted AllCopies.scale`. The [separate precheck](https://github.com/bodier123/loc-infinity/actions/runs/51882417090) also passed. This is an unbounded total parameter. The challenge for one fixed entangled state remains open.

For a unit complex number $z$, embed $(1,z,z^2)/\sqrt 3$ into the first three coordinates. The three choices $z,\omega z,\omega^2z$ for a primitive cube root $\omega$ form an orthonormal basis of this subspace. Apply a common unitary to the rays. For Bob's choice $j$ let $Q_j$ be its projector and take Alice's signed matrix to be

$$K_j=(1+t)(Q_{j+1}+Q_{j+2})/2 - t Q_j.$$

It has trace one and $\mathrm{Tr}(K_j Q_j)=-t$. Twirling the two labs together gives the eight-dimensional Werner state with parameter $t$. The base phase matters for the absolute-value estimates even though it disappears from this signed identity.

At a frozen site let $x,y,h$ be any three real linear tests on these rays. The first two may be indefinite. For each $j$, put $X=(x_{j+1}+x_{j+2})/2$ and $A=(|x_{j+1}|+|x_{j+2}|)/2$, and use $Y,B$ for the corresponding quantities from $y$. The comparison uses the nonnegative difference

$$\sum_j (AB-|X||Y|)|h_j|.$$

If every absolute value in the three triples is at least $r$ and one of $x,y$ changes sign, one summand pays at least $r^3$. If both have a constant sign separately, the extrapolation shrinks their magnitudes relative to $(1+t)X,(1+t)Y$ when $0\le t\le r$ and the entries are bounded by one. The use of two independent alternative rays for Alice's two factors is what produces $AB$ before cancellation.

Multiplication by $z^2$ converts each test into a polynomial of degree at most four on the unit circle. A Vandermonde inverse for any five of the grid points gives a positive cutoff for a normalized polynomial, uniform under rotation. For each test and ray at most four points fall below that cutoff. The union across all three tests and three rays therefore loses at most 36 points. A fixed grid of 72 points controls the denominator. A second grid controls the exceptional fraction. The grid sizes play different roles, since the cutoff can deteriorate on refinement.

### From the comparison to Bell locality

[The theorem](Solution/Bell.lean) gives the following order of choices. For every $C\ge0$ there is an $N(C)$ such that for every $n\ge N(C)$ we have $0<n$, $C/n\le 1$, and Bell locality for all finite menus at $t=C/n$. The [challenge proof](Solution.lean) takes the budget $\max(C,1)$ so that even a nonpositive request has an entangled witness. The size of $N(C)$ is immaterial.

Write $D_b(x,y,h)=((1-b)|xy|-xy)|h|$. At a new site, the average of $D_b$ for Alice's two signed tests and Bob's ray is at most $(1+t)^2$ times the average of $D_a$ on the two independent alternatives and the same Bob ray. The [comparison](Solution/Comparison.lean) requires $m b\ge36$ and $b-a\ge Rbt$ for a fixed $R$ independent of $m$, together with a positive upper bound on $t$ depending on $m$. Take
$$
\delta=\tfrac12\exp(-2RC),\qquad m>36/\delta,\qquad
e_k=\delta(1+2Rt)^k .
$$
With $nt\le C$ and $t$ sufficiently small, $e_k\in[\delta,1/2]$ and $a=e_k,b=e_{k+1}$ satisfy both inequalities. The [grid choice](Solution/Schedule.lean) precedes the length choice.

[Induction](Solution/Replace.lean) starts with unsigned product rays, where positive Alice effects give $D_{e_0}\le0$. When removing the new site, condition on its three replacement rays. This restores a valid input to the previous bound even if the other sites have already become signed. At the end $\mathbb E[xy|h|]\ge(1-e_n)\mathbb E[|xyh|]\ge0$. The [tests](Solution/Tests.lean) allow both Alice effects and Bob's test matrix to couple all the registers. [Row completion](Merge/Rows.lean) then gives genuine local probabilities with the required Born statistics. The final call to [at_iff](Merge/AllN/Dilution.lean) proves QuantumLib locality including every outcome.

This argument can accommodate arbitrarily large $nt$. It still chooses a new small parameter at each length. The proof gives no uniform positive lower bound on the parameter.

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

Every entangled finite-dimensional state admits the assumed measurement pair. The [separation argument](Solution/Cones.lean) starts with a witness strictly negative on nonzero products of positive semidefinite matrices and positive on the given state. Normalize the two Hermitian factors separately to unit norm. The pairs where the witness is nonnegative form a compact set. At least one rank-one test must be negative on one factor of each such pair. [A finite subcover](Solution/Barrier.lean) suffices. Enlarge both finite test sets by [tomographically complete probes](Solution/Tomography.lean) and implement the resulting tests as [finite POVMs](Solution/Probes.lean). Any legal distribution reads out a nonzero Hermitian matrix passing all these tests. The witness therefore has the required strict sign on legal product probabilities.

**Limitation.** This does not forbid a local law on complete answer tables. Even a deterministic answer to one redundant POVM can violate a linear relation. The proof needs the freedom to change the scoring table separately for each hidden draw and each prefix. A Bell referee cannot see the hidden draw. Restricting to sequential product measurements cannot bridge this gap, since a one-copy local model already composes under local sequential operations on independent copies.

## Further directions checked

* For a four-dimensional lab, take the five Hermitian anticommuting unitaries $X\otimes I,Y\otimes I,Z\otimes X,Z\otimes Y,Z\otimes Z$, denoted by $\Gamma_i$. Their product is $-I$. The state $(I+t\sum_i\Gamma_i\otimes\Gamma_i)/16$ is positive for $0\le t\le1/3$. The commuting summands have sign product $+1$, so their sum is at least $-3$. Partial transpose flips two signs and preserves this argument. Every local spin expectation vector has Euclidean norm at most one, by anticommutation. The state has spin score $5t$, hence is entangled at $t>1/5$.
* A uniform hidden sphere point $z$ with Bob matrix $(I+z\cdot\Gamma)/4$ suggests extending the map $1\mapsto I,\ z_i\mapsto t\Gamma_i$ to arbitrary lengths. Induction with an unrestricted matrix ancilla fails immediately. The matrix function $I-\sum z_i\Gamma_i^T$ is positive on the ball, whereas its image has expectation $1-5t$ on a maximally entangled vector. Even scalar positivity at all orders would make the map with Choi matrix $I-t\sum\Gamma_i^T\otimes\Gamma_i$ tensor-stable positive, by testing positive input matrices on products of the displayed functions. This is a strong extra obligation and the simple induction supplies no such result.
* Extracting a fixed parameter from a bound at $C/n$ by deterministic local processing runs into trace distance. For each fixed $C$, the full-rank commuting family satisfies $D(\rho_t\|\rho_0)=O(t^2)$. At $t=C/n$ the total relative entropy tends to zero. Product channels and shared randomness cannot send a sequence approaching separable states in trace distance to one fixed entangled state.

## Testing entanglement that survives long chains of PPT maps

**Lean.** [One-sided exclusion](EXCLUSION.md) gives a Bell obstruction even when Bob's available vectors only span subspaces of high marginal weight. For each program $y$ let $q_y$ be the missed weight. If each nonzero vector of Alice has at least $r$ available programs, then $\sum_y q_y<r$ forces a Bell violation on a finite power. [Program.blocks](Solution/Blocked.lean) proves this against arbitrary local tables. It uses no compatibility across menus or copy counts.

* Initially I tried charging every word of questions on a block. There are $m^k$ words for $m$ programs. The union bound can lose even if each failure probability decays exponentially. Restricting to fixed small groups of sites gave a much stronger hypothesis than the one-sided entanglement test.
* I replaced the full list by a polynomial-size family. A linear functional on Alice's matrices can require a different program after each update. There are only three previous updates when making the fourth choice. The number of possible histories grows polynomially, so the logarithm of the number of possible rules is polynomial too. The [sampling argument](Solution/Sampling.lean) handles even rules chosen after seeing the list.
* Requiring the signed resolutions to have bounded coefficients independently of the missed weight would exclude the most interesting examples. Instead the [asymmetric game](Solution/Exclusion.lean) fixes Alice's row count after choosing the resolutions. It then drives Bob's total failure cost below one by choosing the column count. All failures remain in the observed table.

**Paper.** [The channel application](EXCLUSION.md#application-to-long-chains-of-ppt-channels) uses Correia and Faisal's external construction. For every $k$ some PPT channel has a many-copy nonlocal normalized Choi state even after $k$ iterations. This rules out deducing all-copy locality just from sufficient PPT depth, even in the interior after a small perturbation.

**Limitation.** Exact product zeros are essential to the proof. With a positive definite state, every nonzero pair of positive effects has strictly positive probability. A small error at one collision need not survive summation across the very large set of Alice questions. The one-sided test by itself cannot decide the full conjecture.

## Spin measurements and the weighted inverse

**Paper.** [Zhang and Cui, formulas (2) and (8)](https://github.com/DelicateNorman/pc-8564-sparse/blob/main/submission/proof.md) start at the same boundary. Rotate the spin basis above to $X I,Z I,Y X,Y Y,Y Z$ (tensor symbols suppressed). With their skew unitary $J$, conjugation on Bob takes the five matrices to their transposes. The projection onto the span of $I,\Gamma_i$ sends $A$ to $(A+JA^TJ^*)/2$. Taking its Choi matrix gives $\sum\Gamma_i\otimes\Gamma_i^T=2(4\Phi+R)-I$. At $t=1/5$ the rotated state equals their $\sigma$. Their perturbation adds correlations in ten other directions. For the spin measurement below its conditional moment is $r=(1+4\epsilon)/5$, while for our family it is $r=t$.

The bound (7) caps the ratio of a corrected answer to its baseline at two. Even an aligned joint product event needs a ratio $((1+r)/(1+1/5))^n$. Using only the final sign of (8) also fails. Take a binary spin measurement on each register and let $x$ be the hidden spin coordinate, oriented so the reference answer is plus. Its baseline is $(1+x)/2$. A second answer $b=\pm1$ has baseline $q_b=(1+bx)/2$. Write $s=1/5$. The weighted moment map after absorbing the normalization $1/d$ uses weight $(1+x)(1+bx)$. The inverse for target conditional moment $v$ is

$$L_+(v,x)=(25-35v+(-35+105v)x)/16,\qquad L_-(v,x)=(5+35vx)/4.$$

Indeed, $x$ has first four moments $0,1/5,0,3/35$. Multiplying by the weight and testing against $1,x$ gives $1,v$. Other traceless Bob tests orthogonal to this axis vanish by symmetry. This computation also holds for the original pure-label construction by averaging the two Bob branches and for its fourth-moment designs. Write $U_v=\sum_b q_bL_b(v,x)$ and $V_v=\sum_b q_bL_b(bv,x)$. The inverse tensorizes on each of the four product targets in the pair difference. Summing over the *whole* second answer string, (8) gives the multiplier

$$1+\prod U_r-\prod U_s-\prod V_r+\prod V_s.$$

At $x=-1/2$ on all sites, $U_v=43/64-595(v-s)/128$ and $V_v=127/64+245(v-s)/128$. For every fixed $s<r\le1/3$ the multiplier is eventually negative. A neighborhood works by continuity. For finite designs the axes can be chosen to put a positive-weight label at the specified coordinate.

Even the mean sum of absolute entries grows exponentially. Sample a uniform reference sign along with each label and weight by $1+x$ to get its baseline answer law. Each of $U_v,V_v$ has mean one. Keep only $x>-9/10$. On the deleted cap,
$U_s=(19+6x-21x^2)/16<0$ and $U_r-U_s=-35(x^2-6x+1)(r-s)/32\le -(r-s)$. Also $V_v=(19-22x+7x^2)/16+35(7x^2-2x-1)(v-s)/32$ is nonnegative everywhere for $s\le v\le1/3$. If the deleted baseline mass is at least $m>0$, the kept $U_s$ integral is at least one and that of $U_r$ exceeds it by at least $m(r-s)$. The kept $V$ integrals lie in $[0,1]$. Thus the assigned mass where every coordinate is kept is at least $(1+m(r-s))^n-2$. A uniform $m$ is available even for fresh product designs, by averaging the measurement axis over the sphere at each site. This kills the direct full-length weighted inverse. Independent one-site responses work for the very same measurements.

A different attempted induction would leave a physical POVM on the unprocessed sites after each step. For a maximally entangled projector on two registers the normalized residual states would have spin vectors $u(z)$ with $\mathbb E[z_i u_j(z)]=r\delta_{ij}$, in transposed spin coordinates. Then $5r=\mathbb E[z\cdot u(z)]\le1$. The induction imposed an extra requirement. Arbitrary joint responses need no such residual states.

## Exponential responses on the spin state

**Paper.** [The fixed-strength construction](SPIN.md) works at $t=21/100$ for arbitrary numbers of copies, unrestricted Bob and Alice measurements obtained from product measurements by a circuit of small two-site interactions. The bound is per register and permits a connected circuit on the whole input. The correction on a connected set can have signs. The proof sums it over all sets and proves the resulting probabilities strictly positive, which supplies an exponential tilt by entropy maximization. A separate sign model permits a missing spin direction chosen independently for every effect and site. Neither hypothesis holds for arbitrary POVMs.

**Lean.** [correlated_local](Solution/SpinBell.lean) gives another fixed-strength result with an explicit [finite sign correction](SPIN.md#a-finite-correction-for-correlated-perturbations). It permits correlated signed perturbations of the local factors and arbitrary stochastic processing of whole answer words. The lower bound for each perturbation is sixteen scalar linear tests. The proof includes entanglement and PPT of the fixed state and uses QuantumLib joint POVMs. The claim that weak circuits admit the stated expansion is on paper.

**Paper and numerical tests.** The [overlap check](SPIN.md#what-the-overlap-test-changes) explains why softening the error criterion alone cannot fix a failed moment match with an iid product ensemble and a fixed Born rule on Bob. The [numerical examples](SPIN.md#other-tests-at-the-same-strength) test the tilt where the linear answer fails. They do not supply a uniform bound.

### Limit of the correlated perturbation criterion

**Paper.** Even a two-register maximally entangled projector lies outside this sufficient cone. For a Hermitian local factor write $w=\mathrm{Tr}(E)/4$, $v=\mathrm{Tr}(E\Gamma)/4$. With $r=\mathrm{Tr}(R)/4$ split $E=R+D$ into $R-(r/100)I$ and $D+(r/100)I$. The first has $\|v\|\le(100/99)w$. The second has nonnegative signed readouts, so $w+5t v\cdot z\ge0$ on the sixteen labels. Their convex hull contains the ball of radius $1/\sqrt5$. Indeed before scaling, the even-sign hull is the cube cut by $\eta\cdot x\le3$ for each odd sign vector $\eta$. Two different active cuts require equality at every coordinate where the two signs agree, and the two normals are opposite on the remaining coordinates. Thus a vertex has at most one nonintegral coordinate, and the cut equations force that last coordinate to be a sign. The unit ball meets all the inequalities. Hence $\|v\|\le w/(\sqrt5t)$ on the second part and therefore on $E$.

Every positively weighted product of such factors has the trace-normalized score against $\sum_i\Gamma_i\otimes\Gamma_i^T$ at most $1/(5t^2)<5$, as does every positive sum. The maximally entangled projector has score five. This is a failure of the expansion only. For the joint eigenbasis of the five commuting pair observables, every projector gives signed probability $(1+5t^2\sum_i s_i\epsilon_i\epsilon'_i)/16$ with $\prod_i s_i=1$. The sum of signs is at least $-3$, so these probabilities are strictly positive at the same $t$. The finite hidden ensemble itself passes the test.

### Mixed high orders

**Lean and paper.** A [weighted anticommutation bound](SPIN.md#simultaneous-correction-of-the-highest-orders) gives a simultaneous correction for the whole tail starting at $9n/10$ with cost at most $2r^n$ relative to the reference outcome weights, $r^{20}=(80/9)^{10}(441/5000)^9<1$. It uses all five axes and all subsets in the tail. The high orders need no positivity assumption on the signed response. I do not have a positive model of the remaining truncation with the necessary margin.

**Paper.** [Correlated hidden quantum states](SPIN.md#can-correlated-hidden-quantum-states-avoid-the-product-prior) do not enlarge the all-length spin construction. A single informationally complete Bob measurement and a prefix entropy bound force exponential overlap loss at any fixed steering gap, even with entangled hidden states across repetitions. Random small marginals, tomography and local spin rotations reduce all-length hidden state models to independent uniform sphere labels. A small decrease in strength then gives strict exponential tilts. The proof does not apply to unrestricted Bob tables.

**Paper.** [Polynomial lifts of normalized effects](SPIN.md#cost-of-a-polynomial-or-smooth-dependence-on-one-input-effect) to probability laws on hidden Bob states need exponential degree. The derivative at the maximally mixed input gives a signed linear lift, to which the variation obstruction applies. Markov's inequality bounds its norm by one plus twice the squared degree. This rules out using a subexponential number of identical copies of the normalized effect as a quantum input to a fixed decoder without conditioning. The derivative argument needs a lift on mixed inputs.

**Paper.** [Two PPT channels](SPIN.md#a-limit-on-factoring-the-spin-state-through-ppt-channels) on any shared input cannot prepare this spin candidate, even with local filtering. Twirling each channel adjoint by the spin transpose makes the five output observables satisfy a joint sum-of-squares bound. This closes the proposed use of the composition theorem for filtered realignment here. It does not give a realignment violation.

**Paper.** [Product-effect obstruction](SPIN.md#why-a-physical-residual-measurement-can-fail-even-for-product-effects) rules out the ordered spin decoder that leaves a POVM on the rest even after restricting the original joint effects to products. The rank-one auxiliary effects impose exactly five linear relations, which force a bounded vector with impossible first moments. This is an obstruction to a chosen direction of processing, not to a whole-measurement rule.

**Paper.** [Cyclic binary questions](SPIN.md#whole-words-of-binary-spin-tests) permit a product of nonlinear binary responses under a scalar normalization identity, even without a fixed first site. A single trine shows the identity need not follow from the POVM equation. [A derivative estimate](SPIN.md#a-dimension-independent-derivative-bound-and-its-limitation) controls simultaneous squared sensitivities under arbitrary POVMs, by the variance of a sum of commuting site observables. Its coefficient diverges at the separable boundary and its average does not bound the worst individual answer.

**Paper and computation.** [The GHZ test](HONEST.md) breaks the honest-Bob model for every $t>3\pi/32$, including $331/1000$ at six registers. On a GHZ answer the two-axis complex product score has quantum value $2^{n-1}t^n$ versus the upper bound $(3\pi/16)^n$ for sphere responses. This proves an obstruction for all-length hidden state models, not a Bell violation. The stabilizer search covered all bases up to site and axis symmetries through four sites and numerically optimized their separating scores.

**Computer-assisted and paper.** [Independent rational replay](HONEST.md#certificate-at-one-third-for-the-whole-stabilizer-scan) closes the stabilizer search through four registers at $1/3$. The hardest example also has a direct response using four independent angle pairs after matching the lower moments. A separate joint optimization over logical measurements, including trines, and their scores found no reliable improvement on retest. An apparent failure near 0.326 was a sampling artifact from common score terms. Neither search settles the all-length question.

**Paper, all lengths.** [Random active-qubit measurements](LIMIT.md) break the proposed $3\pi/32$ cutoff. The Pauli orbit of one active-register vector with fixed spectators gives a quantum score whose excess grows as $((1+3st)/2)^n$ on average. Every score is a quadratic form with the same Hilbert–Schmidt norm at a fixed label. A Gaussian exponential moment bounds their maximum with only a linear prefactor. This gives failure of the sphere inequality for every $t>0.25478075484$ and every sufficiently large length. A random orthonormal basis on the active qubits works as well. It leaves the interval just above $1/5$ open and does not rule out general Bell tables.

**Limit of that approach.** [Two bounds](LIMIT.md#two-limits-of-the-construction) show why I stopped varying the active-qubit scores. A normalized projection of the sphere gives actual responses through $1/4$ for these measurements at all lengths. A different normalization proves optimality of $t_{\rm orb}$ for the Hilbert–Schmidt comparison even with matrix coefficients coupling every site. It does not give the corresponding positive responses. To reach the separable point by a counterexample requires measurements using more spin directions.

**First failure at arbitrary length.** [Compressing any set of sites](FRONTIER.md) gives a positive matrix at each label word if the shorter tests pass. If first failures approach $1/5$, the traceless part with sign reversed of every normalized single-register matrix must approach $z\cdot\Gamma$. A variance estimate gives the rate. For any fixed number of retained sites the limiting matrix must annihilate the product of the positive spin eigenspaces. A family of positive matrices satisfies all the partial contraction tests even with a negative final value. It lacks the required construction from a single measurement. This is where the induction by compression stops.

**Scalar tests.** [The multiaffine case](FRONTIER.md#how-to-test-a-multiaffine-proposal) reduces to one nonnegative score and a negative eigenvalue. I proved a sharp weighted coefficient estimate and an operator norm bound for all such scores. Pairing two copies of the remaining sites would force a normalized violation by a factor above $2000/441$ from a first scalar sign failure at $21/100$. This increases the number of remaining sites and the bound for one enhanced site does not iterate to a uniform gain. General maxima in the sphere inequality can also be non-multiaffine.

**Random bases after filters.** [An arbitrary instrument on a joint block](FILTERS.md) can be tested by a Hilbert–Schmidt norm inequality. A strict violation gives a failing family at every sufficiently large multiple of that block size. I tried using one-register filters involving all five axes and coupling the subsequent random measurement and matrix scores across all registers. A construction using the two-dimensional planes from pairs of orthogonal ququart vectors proves the comparison through $18/85$, even for adaptive choices of the filters. Positivity of two-by-two principal submatrices is enough for that bound. Full positivity is impossible already for the identity filter, so this does not supply a Born-rule response on both sides.

**Single nonnegative score at arbitrary length.** [A sum-of-squares test](SQUARES.md) gives a binary obstruction for every $t>1/\sqrt{13}$. A finite set of anticommuting matrices and independent signs turn a strict violation of an operator inequality into a single nonnegative multiaffine score with negative image on long tensor powers. A commutator bound proves that allowing any number of linear terms in the stated squared-norm construction cannot lower its threshold. The multi-answer result in [LIMIT.md](LIMIT.md) remains the stronger numerical obstruction.

**Complex amplification.** [Independent signs indexed by words](SQUARES.md#complex-coefficients-give-a-stronger-test) replace the finite real Clifford construction. A net costs only a polynomial in the length for the norm estimate. This gives a stronger single-score threshold of $1/(1+2\sqrt2)$ and shows why a failure on a pointwise positive two-by-two matrix of scores would also suffice. The final measurement uses only real scalar scores.

**Lean result for the all-length cutoff.** [A finite sign construction](LIMIT.md#a-finite-proof-in-lean) replaces Haar averaging by two independent sign vectors, the continuous sphere by a test on every tuple in the ball, and the maximum by a fixed even moment. `Werner.Spin.Limit.obstruction` in [SpinLimit.lean](Solution/SpinLimit.lean) excludes the closed convex hull of honest product responses for every sufficiently large length whenever $15t^2>1$. This verifies the strict improvement over GHZ with only the standard Lean axioms. The continuous paper argument gives the sharper numerical threshold. These tests still involve only three spin axes at a time, so the $1/4$ floor applies. The judge gates concern Bell locality, and this result has no such gate.

**Back to construction at 21/100.** [A spherical Voronoi argument](RESPONSE.md) gives the sharp final-site constant $3/8$ for arbitrary lists, hence permits a residual spin vector of length $25/14$. A Hermitian matrix with Hilbert–Schmidt norm bounded by its trace suffices by $\sqrt3<25/14$. The filter estimate alone controls the wrong normalization. Requiring the Hilbert–Schmidt bound on an arbitrarily large untouched auxiliary space with all its matrix entries preserved still fails on the old rank-one product example. Equality in the norm triangle inequality forces the same scalar rescaling as positivity did.

**A response when honest Bob fails.** [Two different radial rules](CONTEXT.md) give exact Bell probabilities at all lengths through $21\sqrt{7/5}/92>0.27$ when each lab can choose an arbitrary rotated triple at each register for each setting. This covers the offending measurements above $0.25478075484$ and all spin words needed to separate the hidden state model. The cubic rule on Alice and the sign change on Bob cancel their nonlinear cross terms for every relative orientation. The finite coordinate version reaches $1/3$. At $21/100$ the unrestricted problem cannot be solved by giving each lab a fresh quantum state depending on its setting. The ten-effect spin measurement would already require an impossible spin score at that single pair of settings.

**Lean verification of the separation.** [SpinSeparation](Solution/SpinSeparation.lean) uses the same measured QuantumLib table in both conclusions. At $t=1/3$ it lies in the Bell polytope at every length. For every sufficiently large length its probability differences lie outside the closed convex hull of honest product-state responses. [SpinCuts](Solution/SpinCuts.lean) also proves Bell locality when both labs have every joint measurement of the finite sign attack. These theorems depend only on the standard Lean axioms. The judge has no gate for this comparison.

**Trying to keep one qubit.** [The random triple reduction](RESPONSE.md#one-auxiliary-qubit-would-suffice) uses the last sphere point inside a randomly oriented three-space. A qubit POVM retaining $7/10$ of its polarization after the other registers would give exactly $21/100$. An explicit correction works for one update, with the scalar part chosen after seeing the full measurement. A fixed rule passing the same noisy qubit through each update fails even if the individual probabilities are nonlinear, when its mean is completely positive and all six moments are fixed linear functions of the old effect in each branch. Equality of a two-qubit fidelity bound forces each branch mean to be proportional to a unitary conjugation. Its spin moments then reduce to scalar labels and force $5t\le1$. This leaves measurement-dependent joint updates open.

**Size of the memory.** [The rank estimate](RESPONSE.md#allowing-more-memory-in-such-an-update) rules out carrying out this fixed update by choosing a larger but subexponential auxiliary system. Any nonnegative decomposition preserving both sets of probe relations inside each branch must have exponentially large mean real rank. The proof expands each branch in a determinant-maximizing basis and uses the earlier signed variation lower bound. It allows arbitrary correlations across registers within each branch.

**Compressing every register.** [The hyperplane argument](RESPONSE.md#how-much-of-the-four-dimensional-space-must-survive) shows that fixed compressions of rank at most three followed by arbitrary joint rules on their intermediate systems cannot reach $21/100$. The compressed spin pencil has two identical diagonal entries and one off-diagonal column. Complex amplification gives exactly its Schur complement bound. A full-rank branch can do better, yet even with such branches their required weight exceeds $16\%$. The hypothesis is that the intermediate rule works on arbitrary joint measurements of its input space at every length. That extra hypothesis is the part to avoid.
