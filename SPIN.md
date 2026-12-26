# An exponential tilt at fixed spin strength

**Paper proof.** Use the five matrices and state in the [research log](RESEARCH.md#further-directions-checked). Set $t=21/100$. This is a PPT entangled state since $5t>1$ and $t<1/3$. There is no upper bound on the number of copies in the result below. The restriction is on Alice's joint measurements. Bob may use arbitrary joint POVMs.

For each setting let Alice apply any circuit of two-register unitary gates and then measure any product POVM. Products here refer to the actual output registers. The circuit may depend on the setting and may connect all registers. For gate $e$ let $D_e$ be its action by conjugation on effects minus the identity map. Let $d_e$ bound the induced trace norm of $D_e$ tensored with an identity of any size. For instance $2\|U_e-I\|_\infty$ works, by inserting and subtracting a single cross term. Suppose

$$
\max_i\sum_{e\ni i}d_e\le 1/1200.
$$

Then all these experiments have an exact local model with a common product ensemble on Bob. In particular the model covers mixed orders, including effects involving all five spin directions. The constant is conservative.

## Single-register margin

Let $z$ be uniform on $S^4$ and $Q_z=(I+z\cdot\Gamma)/4$. We can use a finite positive fourth-moment design instead, by taking a finite convex representation of the moment vector. Bob uses the Born rule on the product of the $Q_z$. Write $w_a=\mathrm{Tr}(M_a)/4$ for a single-register POVM and $u_a=\mathrm{Tr}(M_a\Gamma)/\mathrm{Tr}(M_a)$ for nonzero effects. The $u_a$ lie in the unit ball, have $w$-weighted mean zero and can be split into unit vectors by refining the classical labels in this formula. The required single-register output depends only on $w_a,u_a$. Merge the probabilities again after the construction.

For unit vectors put $q_a=w_a(1+u_a\cdot z)$. At strength $t_*=9/35$, take

$$
p_a^*=q_a\left[1+\sum_b q_b\,\frac{2(u_a-u_b)\cdot z}{6+2u_a\cdot u_b}\right].
$$

The terms in the average have absolute value at most one. Antisymmetry preserves the sum. Each added pair has zero mean since $(u_a+u_b)\cdot(u_a-u_b)=0$ and odd moments vanish. Its vector moment uses

$$
\mathbb E\, z(1+u\cdot z)(1+v\cdot z)((u-v)\cdot z)
=\frac{6+2u\cdot v}{35}(u-v).
$$

Thus $\mathbb E p_a^*=w_a$ and $\mathbb E zp_a^*=w_a t_*u_a$. Mixing with $w_a$ gives the target $t$ and a uniform lower bound

$$
p_a\ge\beta w_a,\qquad \beta=1-t/t_*=11/60.
$$

For a repeated binary spin measurement the tilt has a simpler form. On a single site $p_\pm\propto\exp(\pm\lambda z\cdot u)$. The achieved spin moment $\mathbb E[x\tanh(\lambda x)]$ for $x=z\cdot u$ increases from zero to $\mathbb E|x|=3/8$ under the continuous sphere law. Product logits add. The joint correction below allows interactions between the outcomes.

## The joint response

There is also a signed linear rule on any set $S$ of registers. Put $K_z=(I+5t z\cdot\Gamma)/4$. Send an effect $A$ to $\mathrm{Tr}(A\bigotimes_{i\in S} K_{z_i})$. Its integral against Bob's product matrices is the required partial trace, since $\mathbb E K_z\otimes Q_z=\rho_t$. Only this signed identity is used on a touched set.

Expand the ordered action of the gates as a product of $1+D_e$. Fix an answer word $a$ and a term indexed by a set of gate occurrences $F$. On untouched sites use the strictly positive $p_{i,a_i}$ above. On the incident set $V(F)$ take the product of the corresponding $M_{i,a_i}$, apply just the chosen $D_e$ in circuit order, and use the signed linear rule on that output. Multiply by the untouched responses and sum over $F$, including the empty set. This defines the proposed probability.

Each term has the exact moment by independence across the two sets of sites. The empty term sums to one over the outcomes. Each nonempty term sums to zero, since summing the affected product measurement gives the identity and its first $D_e$ kills it. This argument requires the full set of answers. It would fail for selection on a favorable outcome.

Divide by the positive empty term, ignoring identically zero effects. The resulting number is a sum over gate sets with weight $W(F)$, where $W(\varnothing)=1$. Weights multiply over the connected components of the undirected multigraph of chosen gates, even if their positions in the circuit interleave. The trace norm estimate, $\|K_z\|_\infty=(1+5t)/4$ and the one-register margin give

$$
|W(F)|\le L^{|V(F)|}\prod_{e\in F}d_e,\qquad L=(1+5t)/\beta=123/11 .
$$

## Positivity

For any vertex $i$, the sum over nonempty connected gate sets $C$ incident to $i$ satisfies

$$
\sum_{C\ni i}2^{|V(C)|-1}|W(C)|
\le \sum_{C\ni i}\prod_{e\in C}(2L^2 d_e)\le 1/2 .
$$

Indeed $|V(C)|\le |C|+1\le 2|C|$. To see the second inequality, give the edges weights $b_e=2L^2d_e$. Their incident sum is at most $2/9$ since $9L^2<1200$. Enumerate rooted trees whose children at a vertex are any subset of the incident edges, with each edge leading to its other endpoint. Repetitions are allowed at different vertices of the tree. Every connected edge set containing $i$ has such a tree with the same product weight. Explore from $i$, attach each unvisited edge once at the first endpoint reached and treat an already reached vertex as a leaf on a subsequent visit. Fix a tie order. The labels of the tree recover the set. The sum of tree weights through any finite height, including the trivial tree, is at most $3/2$ by induction. The next bound is
$\prod_{e\ni i}(1+3b_e/2)\le (1-\sum_{e\ni i}3b_e/2)^{-1}\le3/2$
by the geometric series. Height equal to the gate count suffices. Subtract the trivial tree.

Let $Z(S)$ sum the weights for gate sets inside a vertex subset $S$. Starting with $Z(\varnothing)=1$, prove $Z(S)\ge Z(S\setminus\{i\})/2>0$ for every $i\in S$. Split according to the component of $i$ to obtain

$$
Z(S)=Z(S\setminus\{i\})+
\sum_{C\ni i,\,V(C)\subseteq S} W(C)\,Z(S\setminus V(C)).
$$

The induction bound on smaller subsets gives $Z(S\setminus V(C))\le 2^{|V(C)|-1}Z(S\setminus\{i\})$. The preceding sum bound finishes the induction. Taking $S$ to be the whole circuit proves strict positivity. It also gives the allowance for exponential changes of individual odds that is absent from a single bounded multiplicative adjustment.

## Why this gives the requested exponential family

With finite labels $\omega$ of positive prior mass, maximize the conditional entropy relative to the positive reference output weights $w_a$ subject to row normalization and all the linear moment equalities against $Q_\omega=\bigotimes Q_{z_i}$. The feasible set is compact. The strictly positive table just proved forces every maximizer to be strictly positive, by mixing it into a putative maximizer with zeros and using the infinite right derivative of entropy there. First-order optimality on the affine space gives, for Hermitian multipliers $H_a$,

$$
p_a(\omega)=\frac{w_a\exp(\mathrm{Tr}(H_a Q_\omega))}
{\sum_b w_b\exp(\mathrm{Tr}(H_b Q_\omega))}.
$$

Redundant constraints cause no difficulty since the orthogonal complement of the common nullspace is the span of the constraint rows. The proof gives existence at all lengths for the stated circuits. The multipliers depend on the whole POVM. A general joint POVM need not have a circuit with small total gate changes at each site.


## Other tests at the same strength

**Mixed orders with one absent direction per site.** Choose $z=\epsilon/\sqrt5$ with the five signs independent. This has the required covariance. Suppose that for each nonzero effect $A$ and each register, some spin direction $j$ in this fixed frame never occurs with a nonzero coefficient $\mathrm{Tr}(A\bigotimes_i\Gamma_{\alpha_i})$ where $\Gamma_0=I$. The missing direction may change with the effect and the site. In the signed linear rule omit this term from $K_z$ at that site. The scalar answer is unchanged. Anticommutation gives operator norm at most $2\sqrt5t<1$ for the sum of the remaining nonidentity terms before division by four. The response is therefore strictly positive. Its sum is one by linearity of the original rule, so there is an exponential tilt here too.

**Numerical check.** Run [scripts/spin_tilt.py](scripts/spin_tilt.py) with `OPENBLAS_NUM_THREADS=1 python3 scripts/spin_tilt.py` and NumPy and SciPy installed. The optional `--sweep` adds a scan over strengths. I fitted the tilt with a uniform distribution on the 16 sign vectors of positive parity at each site. Those vectors still have identity second moment before scaling. For a rank-one joint basis measurement of dimension $D=4^n$, let $v_a$ be the columns of the basis. Let $B$ have one row per sign word and one column per multi-index in $\{0,\ldots,5\}^n$. Its entries are the corresponding sign monomials with at most one letter per site. The target is
$A_{\alpha a}=(\sqrt5t)^{|\mathrm{supp}(\alpha)|}v_a^*(\bigotimes_i\Gamma_{\alpha_i})v_a$.
I used L-BFGS on $D\,\mathrm{mean}_\omega\log\sum_a \exp((BH)_{\omega a})-\langle H,A\rangle$, monitoring the maximum entrywise residual of $D B^T p/16^n-A$. At $t=0.21$ on three registers it fell below $2\cdot 10^{-7}$ for two entangled perturbations of a product eigenbasis of $\sum_j\Gamma_j$ and a random basis. For each of those tests $BA/D$ has negative entries. This is a diagnostic only. In particular the discrete design has limits. For one site aligned with a vertex, $x=z\cdot u$ has masses $1,10,5$ out of 16 at $1,1/5,-3/5$. The largest possible binary moment with balanced signs is $3/10$, attained by assigning the top half of these values the plus sign. The design cannot cover $t=1/3$ even though the continuous binary tilt can.

## What the overlap test changes

**Paper.** Fix an experiment and repeat it $N$ times with independent uniform questions. Write $P_N$ for the target joint law of questions and answers and $L_N$ for a local law with the same question distribution. The overlap is $\sum_\omega\min(P_N(\omega),L_N(\omega))$. Consider the relaxation that asks for overlap at least $\exp(-o(N))$ for each fixed experiment. Each local response may use the whole question string on its side. For the product-ensemble tilt with the Born rule on Bob, a one-block gap already forces exponentially small overlap, even with arbitrary interaction terms across repetitions.

Fix a block measurement on Alice. If its conditional Bob matrices cannot be realized by any stochastic rule with the specified product prior, a finite-dimensional separating functional $H_a$ gives a strict gap
$\sum_a\mathrm{Tr}(H_a T_a)>\mathbb E_z\max_a\mathrm{Tr}(H_a Q_z)$,
where $T_a$ are the target subnormalized matrices. The available tuples are compact for finite labels. For the continuous sphere one can use weak compactness of the joint laws on the compact label space and finite answer set with the given label marginal. Choose Bob's single informationally complete POVM $D_b$ and write $H_a=\sum_b h_{ab}D_b$. Measure it independently on each repeated block.

Under the simulated law, conditional on all labels and all Alice answers, Bob's scores are independent and their average conditional mean is at most the empirical average of $\max_a\mathrm{Tr}(H_aQ_z)$. These maxima are bounded and independent across blocks. Two applications of Hoeffding give exponentially small probability of reaching the midpoint of the gap. Under the target the failure probability is exponentially small. The common mass is at most the sum of these two errors. This argument also covers an Alice tilt coupling all the repetitions. A product prior chosen afresh from a fixed class is covered if the same functional has a uniform gap. The unrestricted Bell test permits a completely different Bob response, even for this single informationally complete measurement. No conclusion about Bell nonlocality follows from this obstruction.

## A finite correction for correlated perturbations

**Lean.** [The state](Solution/SpinQIT.lean) is entangled and PPT. [The Bell theorem](Solution/SpinBell.lean) uses the same strength $t=21/100$ at every length. It has no restriction on Bob. For each of Alice's settings the theorem permits a different decomposition as follows.

* Pick any finite set of labels $\lambda$ with weights $c_\lambda\ge0$. At each register $i$ and each $\lambda$, take a POVM $(R_b)$ and a tuple of Hermitian matrices $(D_b)$. These may all depend on the register and label.
* Let $z$ run through the sixteen even-parity sign vectors scaled by $1/\sqrt5$. Put $K_z=(I+(21/20)z\cdot\Gamma)/4$. The only lower bounds required of the perturbations are
  $\mathrm{Tr}(D_b K_z)\ge-\mathrm{Tr}(R_b)/400$.
* Form the effects
  $M_a=\sum_\lambda c_\lambda\sum_b g_\lambda(a\mid b)\bigotimes_i(R_{\lambda i b_i}+D_{\lambda i b_i})$
  where $b$ now ranges over words and $g_\lambda$ is a stochastic map on whole words. Require that $(M_a)$ is a POVM. The intermediate tensors can be indefinite, with totals depending on $\lambda$.

Here is the [single-register correction](Solution/SpinRows.lean). With $w_b,u_b$ defined as before, the signed response to $R_b$ is $w_b(1+(21/20)u_b\cdot z)$. Distinct [labels](Solution/SpinFrame.lean) have inner product $1/5$ or $-3/5$. For each $u_b$ at most one label $v$ has $u_b\cdot v<-39/50$, since $\|v+v'\|^2\le12/5$ for distinct labels. If it exists, let

$$
B_b(z)=\frac{16\,1_{v=z}-1-5v\cdot z}{10}.
$$

Otherwise take $B_b=0$. This function has zero mean and zero spin moment. It is one at the exceptional label and has absolute value at most $1/5$ elsewhere. Since $B_b(z)\le13/20-(9/20)u_b\cdot z$, the weighted mean $\bar B(z)$ is at most $13/20$. The corrected row

$$
p_b(z)=w_b\left[1+(21/20)u_b\cdot z+(B_b(z)-\bar B(z))/5\right]
$$

is at least $w_b/100$ in both cases. [Its matrix moments](Solution/SpinReadout.lean) equal those of the signed response. For $R_b+D_b$ use $p_b(z)+\mathrm{Tr}(D_b K_z)$. [Taking products](Solution/SpinTensor.lean) preserves all moments. [The sums](Solution/SpinPerturb.lean) over the local labels agree pointwise with the corresponding signed sums, so the final probabilities add to one. Strict lower bounds and positive weights on nonzero output paths suffice for the same entropy argument as above.

**Paper application.** A sequence of entangling interactions supplies such a decomposition. For each two-site conjugation on effects write the difference from the identity map as $\sum_j c_j L_j\otimes R_j$ with real coefficients and local Hermiticity-preserving maps of induced Hermitian trace norm at most one. This is always possible by expanding in any real basis of local Hermitian matrices and normalizing the elementary maps. In a fixed basis the sum $C=\sum_j|c_j|$ tends to zero with the size of the interaction. Skip zero differences. Choose $j$ with probability $|c_j|/C$ and an independent uniform sign $\xi$. Use the two local maps $1+\sqrt C\,\xi L_j$ and $1+\sqrt C\,\xi\,\mathrm{sgn}(c_j)R_j$. The expected tensor is the exact conjugation. Draw independently across gates and compose in circuit order.

If at each site $\prod_{e\ni i}(1+\sqrt{C_e})\le1+1/205$, the change $D_b$ of each original factor has trace norm at most $\mathrm{Tr}(R_b)/205$, by expanding its local composition. Since $\|K_z\|_\infty=41/80$, this implies the required lower bound. The weighted sum of products is the actual joint POVM. This is a more restrictive circuit estimate than the first paper argument, with a different finite ensemble. The expansion and the norm estimate here are on paper. Lean starts at the displayed local linear tests and the equality of the decomposed measurement with the actual POVM.

## Simultaneous correction of the highest orders

**Lean and paper.** [The kernel comparison](Solution/SpinKernel.lean), [Gram matrix inequality](Solution/SpinGram.lean), [weighted bound](Solution/SpinEnergy.lean) and [tail estimate](Solution/SpinTail.lean) are in Lean. The last one uses the scaled coefficient norm estimate below as a hypothesis and checks the decay for lengths $n=10m$. The sphere integral, duality and passage to probabilities in this section are on paper.

At $t=21/100$ the following works uniformly for all POVMs, even when the signed response to an effect is exponentially large. Use the continuous sphere ensemble in this argument. We can correct all spin moments involving at least $9n/10$ sites by a function bounded in absolute value by $r^n$ times the reference probability of that answer, with $r<1$. All lower moments of this correction are zero. Centering over the answers costs a factor two. Thus for any measurement whose nonconstant moments are confined to those high orders, all sufficiently long words have a strictly positive local model. More generally the correction can be added to any strictly positive model of the truncation with enough margin. Here are details of the two estimates behind this bound.

Index spin words $x$ by the alphabet $\{0,1,\ldots,5\}$ where zero denotes the identity. Put $\Gamma_x=\bigotimes_i\Gamma_{x_i}$, $k(x)=|\{i:x_i\ne0\}|$, and $v_x=\mathrm{Tr}(\sigma\Gamma_x)$ for any density matrix $\sigma$ on Alice. Then

$$
\sum_x 2^{k(x)}v_x^2\le5^n.
$$

To prove this, let $s_{ij}$ be $-1$ when the two letters are distinct and nonzero, and $1$ otherwise. Write $a=(1,\sqrt2,\ldots,\sqrt2)^T$. Let $C$ be the orthogonal projection onto the subspace with zero initial coordinate and zero sum, and put $U=aa^T+(5/3)C$, $V_{ij}=s_{ij} U_{ij}$. On that four-dimensional subspace $V$ acts by five. On its orthogonal complement, in the basis of the initial coordinate and normalized remaining sum, its matrix is

$$
\begin{pmatrix}1&\sqrt{10}\\ \sqrt{10}&-10/3\end{pmatrix}.
$$

Its eigenvalues lie in $[-5,5]$. Use the real Hilbert space of complex matrices with inner product $\mathrm{Re}\,\mathrm{Tr}(A^*B)$. Put $p_x=2^{k(x)/2}v_x\Gamma_x\sqrt\sigma$. Anticommuting words have orthogonal $p_x,p_y$. Thus the quadratic forms of $U^{\otimes n}$ and $V^{\otimes n}$ on this array agree. The former dominates the quadratic form of $(aa^T)^{\otimes n}$, which is at least $(\sum_x 2^{k(x)}v_x^2)^2$ by projection onto $\sqrt\sigma$. The latter is bounded by $5^n\sum_x\|p_x\|^2$. This proves the claim.

For a multiaffine scalar test $h(z)=\sum_x c_x z^x$ on the product of spheres, use $z_{i0}=1$ and $z^x=\prod_i z_{ix_i}$. Then

$$
\left(\sum_x 4^{-k(x)} c_x^2\right)^{1/2} \le (4/3)^n \mathbb E|h|.
$$

At one site this says $\sqrt{a^2+\|b\|^2/4}\le(4/3)\mathbb E|a+b\cdot z|$. Normalize to $\|b\|=1$ and $a\ge0$. For $0\le a\le1$ the expectation is $(3+6a^2-a^4)/8$ by the density $3(1-u^2)/4$ of a coordinate. Squaring reduces to $a^4(30-12a^2+a^4)\ge0$. For $a\ge1$ the expectation is $a$. The tensor estimate follows by induction. Apply the one-site inequality at each fixed value of the other sites and use the triangle inequality in Euclidean space to put the integral outside the weighted coefficient norm on those other sites.

By Cauchy-Schwarz,

$$
\left|\sum_{k(x)\ge 9n/10} t^{k(x)} v_x c_x\right|
\le 5^{n/2}(2t^2)^{9n/20}(4/3)^n\mathbb E|h|
=r^n\mathbb E|h|,
\qquad
r^{20}=(80/9)^{10}(441/5000)^9<1.
$$

Hahn–Banach and $L^1$ duality produce a scalar function $d_\sigma$ bounded by $r^n$ with exactly those high moments and zeros elsewhere. For each nonzero POVM effect $A_a$ take $\sigma_a=A_a/\mathrm{Tr}(A_a)$ and $w_a=\mathrm{Tr}(A_a)/4^n$. The correction $w_a(d_{\sigma_a}-\sum_b w_b d_{\sigma_b})$ has the required moments because $\sum_b w_b\sigma_b=I/4^n$. Its sum vanishes pointwise. If the lower orders already have a model of the truncated targets bounded below by $\beta_n w_a$ with $\beta_n>2r^n$, this gives the desired full model. If all nonconstant lower orders vanish, use $\beta_n=1$.

For any finite menu use the same sphere law, taking the union of the null exceptions. The finite set of integrals of the responses times Bob's matrix entries is in the convex hull of their actual simultaneous values on this full-measure set. Indeed a supporting hyperplane through the mean must contain almost every value, so reduction to the affine hull and relative interior proves the assertion in finite dimension. Preserve these integrals and the prior expectation of Bob's matrix with a finite ensemble. Strictly positive rows on it allow the exponential tilt described earlier.

The remaining issue is not controlled by the estimate. Arbitrary joint POVMs can have substantial low-order coefficients on many different subsets. A constant response plus this correction would then omit observable terms.

## Can correlated hidden quantum states avoid the product prior?

**Paper.** At the spin state, if every power has a local hidden state model from Alice to Bob for all finite menus, then for every fixed block and Alice POVM the uniform independent sphere prior already admits exact stochastic responses. In this paragraph a local hidden state model means one probability law on possibly entangled density matrices on Bob's entire lab, together with Alice responses to her settings, giving the exact conditional matrices. The hidden law can change with the length and the menu. The argument does not apply to general local tables on Bob.

First, for any density matrix on $N$ identical registers and fixed $k$, there exists a mixture of lists of one-register states $\tau_1,\ldots,\tau_N$ whose product marginals approximate the given $k$-register marginals in trace norm, averaged over ordered samples of distinct positions. The error goes to zero uniformly over the input. To see this, imagine measuring one fixed informationally complete finite POVM with $m$ outcomes at all positions, producing a joint law of $X_1,\ldots,X_N$. For a uniform random permutation $\pi$ put

$$
h_j=\mathbb E_\pi H(X_{\pi(j+1)}\mid X_{\pi(1)},\ldots,X_{\pi(j)}).
$$

These numbers are decreasing and lie in $[0,\log m]$. Choose a random prefix length $j$ uniformly in $\{0,\ldots,L-1\}$ and expose that prefix and its outcomes. At every remaining site take the conditional one-site quantum state, and fill the prefix with arbitrary states. For a random ordered $k$-tuple of the remaining sites the average relative entropy of its conditional outcome law from the product of its conditional marginals is

$$
L^{-1}\sum_{j=0}^{L-1}\sum_{i=0}^{k-1}(h_j-h_{j+i})
\le k(k-1)\log m/(2L).
$$

The chain rule gives the equality and telescoping gives the bound. Pinsker's inequality and the bounded inverse of the fixed $k$-fold tomographic measurement on its range give vanishing mean trace distance. Averaging over the prefix outcomes recovers the original quantum marginal on the remaining sites. For an independent sample of $k$ sites, the probability of hitting the prefix is at most $k L/N$, so take $L=\lfloor\sqrt N\rfloor$ at large $N$. This proof gives a single mixture for the random sample, without knowing which positions will be requested.

Now fix Alice's block measurement. At length $N$ request it on every ordered sample, acting as identity elsewhere. Include also independently rotated versions of it at the $k$ selected positions, using any fixed finite list of rotations. The Clifford rotations on a ququart induce all of $SO(5)$, since $\exp(\theta\Gamma_i\Gamma_j/2)$ gives a plane rotation by anticommutation. Equal rotations on the two sides fix the state. Take the hidden ensemble for this finite menu and apply the preceding approximation to each hidden state. A finite ensemble suffices by convexity and compactness. A given Alice response is in $[0,1]$, so the norm error averaged over samples still vanishes, also when the response depends arbitrarily on the sample and rotation. Undo the corresponding rotation on the selected Bob registers.

Project each approximating factor to $Q_x$ with $x_i=\mathrm{Tr}(\tau\Gamma_i)$. This preserves positivity on each factor by the spin ball bound. The linear projection preserves the target, and its tensor power on the fixed block has bounded norm. No positivity on entangled inputs is being used here. Split each $x$ in the ball into unit vectors with mean $x$. Use this split before undoing the rotations, which gives the same moments by covariance. The resulting label distribution, before rotation, is independent of the settings. The Alice response can keep all her previous information.

Average the settings over increasingly fine finite approximations to independent Haar rotations. For each continuous test of the $k$ sphere labels the rotational average converges uniformly over all initial lists of unit vectors, by uniform continuity on compact spaces. Thus the rotated labels converge weakly to independent uniform points, regardless of the joint law of the initial lists. Taking a subsequential weak limit of the joint laws of labels and answer gives the required conditional matrices, since the entries of the product of the $Q_z$ are continuous. Conditioning the finite answer on the labels gives a stochastic row. The converse follows directly by using that same prior for each of the finitely many settings.

In particular the positive-moment test on the sphere is an obligation even for a scheme allowed to use entangled hidden quantum states. The reduction only supplies stochastic rows. It gives no strict positivity assertion at an endpoint, and no obstruction to Bob using other response rules.

### The overlap test with arbitrary quantum states on Bob

The same limit holds if the models only aim at the [subexponential overlap above](#what-the-overlap-test-changes), provided Bob still measures the prescribed POVMs on a hidden density matrix. Here that matrix can be entangled across all repetitions. Only a single fixed informationally complete measurement on each block is needed.

Indeed suppose a finite Alice assemblage on one block has no local hidden state model. The available assemblages form the convex hull of a compact set of deterministic Alice tables and Bob states. Separate strictly and write the separating matrices as real linear combinations of the effects of Bob's informationally complete POVM. With uniform Alice questions $\pi$, this yields a bounded score $g(x,a,b)$ with mean $\mu$ on the target and mean at most $\omega<\mu$ for every deterministic Alice response and every Bob state.

Repeat $N$ times and require an average score at least $(\omega+\mu)/2$. Failure is exponentially rare on the target. Fix an arbitrary simulated hidden draw and deterministic full-string Alice response, so the question and Bob-output law is $P=\pi^{\otimes N}\otimes q$. Bob's possibly entangled hidden state gives the law $q$ of the product measurement. Let $R$ be $P$ conditioned on passing and $D=-\log P(\mathrm{pass})$. A zero passing probability already suffices. Three chain rule bounds are

$$
\begin{aligned}
\sum_i I_R(X^N;B_i\mid B_{<i})&\le D,\\
\sum_i\mathbb E_R D_{\rm KL}(R_{X_i\mid B_{<i}}\Vert\pi)&\le D,\\
\sum_i\mathbb E_R D_{\rm KL}(R_{B_i\mid B_{<i}}\Vert q_{B_i\mid B_{<i}})&\le D.
\end{aligned}
$$

The first sum is the mutual information between the two strings, the second is bounded by $\mathbb E_R D_{\rm KL}(R_{X^N\mid B^N}\Vert\pi^{\otimes N})$, and the third is the divergence of the Bob marginal. Each is bounded by $D=D_{\rm KL}(R\Vert P)$. At each fixed Bob prefix, first make $B_i$ independent of the questions and Alice answer by replacing the conditional joint law by the product of its marginals. Then replace the question marginal by $\pi$, keeping the conditional response to $X_i$. Replace the Bob marginal by $q_{B_i\mid B_{<i}}$. This last distribution is a Born distribution for a one-block state obtained by measuring the prefix. The modified score is at most $\omega$. Pinsker and Cauchy-Schwarz bound the total change of the *average* score by $3\|g\|_\infty\sqrt{2D/N}$. Thus $D$ is at least a fixed positive multiple of $N$, uniformly over hidden draws and responses. Averaging over them and adding the target failure probability bounds the overlap exponentially.

It follows that passing the subexponential test with this freedom on Bob implies exact hidden state models for every block, hence exact independent-sphere rows by the preceding argument. For the spin family this even supplies strict exponential tilts at **every** slightly smaller positive strength $t'<t$. In the row for $k$ copies independently replace each incoming label by a fresh uniform label with probability $1-t'/t$ and average over the replacements. Each moment of order $j$ is multiplied by $(t'/t)^j$. The new row is bounded below by $(1-t'/t)^k w_a$ from replacing every label. The finite-ensemble and entropy arguments apply. If $t>1/5$, the smaller strength can still be entangled. Bob's quantum response is essential to the conditional-law step. Arbitrary classical responses to the full measurement do not satisfy it.

## Cost of a polynomial or smooth dependence on one input effect

**Paper, using the signed variation theorem.** Even lifting one outcome at a time imposes a growth requirement. Fix an entangled state with maximally mixed Alice marginal in dimension $d$. At length $n$ put $D=d^n$ and let $T(\sigma)$ be the conditional Bob state obtained by testing the tensor power against $D\sigma$ on Alice. This is a positive trace-preserving linear map on Hermitian matrices. A factor $D\sigma$ need not be an effect. The corresponding normalized conditional state is unchanged if the test is scaled down to be an effect.

Suppose for each density matrix $\sigma$ we have a probability law $p_\sigma$ on a common set of Bob states $Q_z$ such that $\int Q_z\,dp_\sigma(z)=T(\sigma)$. There is no normalization across *different* inputs. Assume the map to measures is differentiable in total variation at $\eta=I/D$. Put
$$
L_\sigma=p_\eta+Dp_\eta[\sigma-\eta].
$$
This is an affine signed lift of the same moments. For the two fixed informationally complete POVMs supplied by [the barrier](Solution/Barrier.lean), use the product effects $M_x$ on Alice. Write $w_x=\mathrm{Tr}(M_x)/D$ and $\sigma_x=M_x/\mathrm{Tr}(M_x)$, ignoring zero effects. The measures $w_x L_{\sigma_x}$ are linear in $M_x$ and reproduce the probability table with Bob reading out his product effects on $Q_z$. Therefore for some $b>1$ independent of $n$,
$$
\sum_x w_x \|L_{\sigma_x}\|_{\mathrm{TV}}\ge b^n,\qquad
\sup_\sigma\|Dp_\eta[\sigma-\eta]\|_{\mathrm{TV}}\ge b^n-1,
$$
using the full variation norm. To see the first inequality for general measures, dominate the finitely many signed measures by the sum of their variations. Their densities obey the finitely many linear slice relations almost everywhere, since one may use bases of the relation spaces. Integrate the pointwise argument of the signed variation theorem. For finite labels this is exactly its finite version.

If the measure-valued lift is polynomial of total degree $r$ in the real coordinates of the normalized input, apply Markov's inequality for polynomials on $[0,1]$ to
$$
s\longmapsto\int g\,dp_{(1-s)\eta+s\sigma}
$$
for any real $|g|\le1$. This polynomial has absolute value at most one, so the absolute derivative at zero is at most $2r^2$. Taking the supremum over $g$ gives $2r^2\ge b^n-1$. In particular a protocol using $r$ copies of the input density matrix and a fixed measurement with no conditioning has this obstruction. It applies even to a fresh polynomial at every length and even if Bob's hidden states are entangled. A construction specified only on pure inputs may have no such polynomial extension to mixed inputs. Dependence on the whole POVM and exponential dependence on its data are still available.

## A limit on factoring the spin state through PPT channels

**Paper.** Even with an arbitrary shared input state, applying two PPT channels with ququart outputs cannot prepare $\rho_t$ for $t>1/5$. Thus the impossibility of detecting a composition of two PPT channels by filtered realignment does not provide that protection for this candidate.

For a PPT channel let $L$ be its adjoint. It is unital and completely positive and $L\circ T$ is completely positive, where $T$ denotes transpose. Replace $L$ by the average with $A\mapsto L(JA^TJ)$. This is still unital and completely positive because conjugation by $J$ commutes with transpose as a map. The involution $A\mapsto JA^TJ$ fixes each $\Gamma_i$ and negates $\Gamma_i\Gamma_j$ for $i\ne j$. Write $B_i=L(\Gamma_i)$. The replacement keeps all the $B_i$. Apply it entrywise to the positive block Gram matrix of $I,\Gamma_1,\ldots,\Gamma_5$. The result is
$$
\begin{pmatrix}
I & B_1 & \cdots & B_5\\
B_1&I&&0\\
\vdots&&\ddots&\\
B_5&0&&I
\end{pmatrix}\succeq0,
\qquad \sum_i B_i^2\preceq I
$$
by taking the Schur complement. For two such channels with operators $B_i,C_i$, sum $(B_i\otimes I-I\otimes C_i)^2\succeq0$. It follows that $\sum_i B_i\otimes C_i\preceq I$. This bounds the output spin score by one on every input, including mixtures of these protocols. The actual score is $5t$.

The same argument permits completely positive local maps that are not trace preserving as long as their partial transposes are also completely positive. Normalize each adjoint on the support of $L(I)$ by conjugating with its inverse square root there. Complete positivity implies the original range lies in that support by order domination of Hermitian inputs. Undoing the normalizations bounds the pulled back spin score by $L(I)\otimes L'(I)$. The obstruction therefore also applies after conditioning on joint success, including the usual link through a maximally entangled input.
## Why a physical residual measurement can fail even for product effects

**Paper.** Fix $t>1/5$. Suppose a decoder uses a spin label $z$ in the unit ball on the first register and must output an ordinary POVM on an untouched auxiliary space for each $z$. It must preserve the constant and spin moments of each effect on that auxiliary space. Restricting the input to PPT effects or even to individual product effects still does not suffice. The following example allows any distribution of $z$.

Take finitely many unit vectors $v_a$ in $\mathbb R^5$ with $\max_a |v_a\cdot u|\ge c\|u\|$ for every $u$, where $1/(5t)<c<1$. Such a net exists by compactness. Repeat each vector three times, with distinct indices. On the index set of size $m$ put
$$
V=\{g\in\mathbb C^m:\sum_a v_a g_a=0\}.
$$
Use both signs $s=\pm1$ for each index. In $\mathbb C^{2m}$ let $H$ be the span of the constant vector and all vectors with entries $s g_a$ for $g\in V$. Let $X_{a,s}$ be the compression of the corresponding coordinate projector to $H$. They are rank one since the constant vector is present, and they sum to $I_H$.

The full set of real linear relations is
$$
\sum_{a,s} h_{a,s}X_{a,s}=0
\quad\Longleftrightarrow\quad
h_{a,s}=s\,v_a\cdot u\quad\text{for some }u\in\mathbb R^5.
$$
Indeed for each $a$ let $b,d$ be its two other copies. The vectors $e_a-e_b$ and $e_a-e_d$ lie in $V$. Testing the compression between the associated signed vectors gives $h_{a,+}+h_{a,-}=0$. Testing between a signed vector and the constant then gives the stated relation by orthogonal complementation. Conversely these conditions kill all three types of matrix entries on $H$.

Now take the joint POVM with effects
$$
M_{a,s}=(I+s\,v_a\cdot\Gamma)\otimes X_{a,s}.
$$
Positivity follows from the spin norm and the relations give the sum. A residual POVM $D_{a,s}(z)$ would satisfy
$$
\mathbb E D_{a,s}=X_{a,s},\qquad
\mathbb E z_i D_{a,s}=t\,s\,v_{ai} X_{a,s}.
$$
The rank-one mean and positivity force $D_{a,s}(z)=p_{a,s}(z)X_{a,s}$ almost surely by testing on the orthogonal complement. Normalization gives $p_{a,s}=1+s v_a\cdot u(z)$ for a uniquely determined measurable vector $u(z)$. Thus $\|u(z)\|\le1/c$ by nonnegativity of all the answers. The moment equations and spanning imply $\mathbb E z_i u_j=t\delta_{ij}$. This forces $5t=\mathbb E z\cdot u\le1/c$, a contradiction.

The auxiliary space may be embedded in a sufficiently large collection of ququarts, adding a complementary effect and compressing back for the contradiction. The requirement of a residual physical POVM is crucial. The example poses no problem if the auxiliary registers are measured on given hidden quantum states first and only the spin answer is corrected. The resulting conditional spin POVM can then depend on all those states.

## Whole words of binary spin tests

**Paper.** Write $P_{j,s}=(I+s u_j\cdot\Gamma)/2$ for a unit direction and a sign. At each site the directions may be different. Consider effects
$$
M_a=w_a\bigotimes_{i=1}^n(I+s_{ai}u_{i,j_{ai}}\cdot\Gamma),\qquad w_a\ge0 .
$$
A sufficient condition at any $0\le t<3/8$ is the polynomial identity
$$
\sum_a w_a\prod_i(1+s_{ai}x_{i,j_{ai}})=1
$$
in independent scalar indeterminates, one per site and direction. The usual POVM identity gives this if at every site the listed directions are linearly independent. In fact one can then choose a vector with arbitrary dot products against the listed directions, and take the trace of the POVM identity against the tensor product of the corresponding trace-one spin matrices. Positivity of those test matrices is unnecessary.

In general it suffices to check the identity on the cube vertices, by separate affinity. Replace $x_{ij}$ by $\tanh(\lambda u_{ij}\cdot z_i)$ for the binary multiplier at strength $t$. The identity gives normalization for every sphere word. Independence gives the desired matrix moments term by term. Every nonzero answer has positive probability. One can use a common finite ensemble and then the entropy construction above for any finite menu. In particular, at $t=21/100$ this gives a whole-measurement tilt even when the observed answer is a stochastic function of the word.

Here is a cyclic example. Index the answers by bits $b_i$ on three sites, and use $w_b=1/8$, $s_{bi}=(-1)^{b_i}$, $j_{bi}=(1-b_{i+1})b_{i+2}$ with indices modulo three. No site has a fixed direction across all eight words when both directions differ there. At a cube vertex the identity claims that exactly one word has $s_{bi}=x_{i,j_{bi}}$ at all three sites. Equivalently define arbitrary bit functions $f_i$ by $(-1)^{f_i(j)}=x_{ij}$. If one is constant, its output bit is fixed. A fixed zero makes the preceding question equal the following bit and the following question zero, and a fixed one makes the preceding question zero and fixes the following question from the preceding bit. In either case the other two bits are uniquely determined. If none are constant, put $c_i=f_i(0)$ so $b_i=c_i\mathbin{\mathrm{xor}} j_{bi}$. For a constant word $b$ all three questions vanish. For any nonconstant word exactly one question is one, at the site whose next two bits are $0,1$. Flipping just that bit leaves the same site selected. Thus $b\mapsto b\mathbin{\mathrm{xor}}j_b$ is an involution, giving exactly one solution for every $c$.

Ordinary POVM normalization does not imply this polynomial identity. Already three unit directions in a plane at $120^\circ$ with weights $1/3$ and positive signs give a POVM. With three independent indeterminates the sum has a nonzero linear part. Even a common binary tilt fails to normalize there. At the first direction the sum of the three hyperbolic tangents is $\tanh\lambda-2\tanh(\lambda/2)<0$ when $\lambda>0$. This failure concerns the binary substitution, not general exponential tilts.

## A dimension-independent derivative bound and its limitation

**Paper.** Take an arbitrary joint POVM. For $0<s<1$ the uncorrected row
$$
q_a(z)=4^{-n}\mathrm{Tr}\left(M_a \bigotimes_i R_i\right),
\qquad R_i=I+s z_i\cdot\Gamma
$$
is strictly positive on nonzero answers. Let $z_i$ move along sphere geodesics with initial tangents $h_i$, simultaneously. Write $R=\bigotimes R_i$ and $\sigma_a=R^{1/2}M_a R^{1/2}/\mathrm{Tr}(M_aR)$. At the initial point put $X_i=R_i^{-1/2} R'_i R_i^{-1/2}$ and $Y_i=R_i^{-1/2} R''_i R_i^{-1/2}$, acting on the indicated tensor legs. Then
$$
(\log q_a)''=\mathrm{Var}_{\sigma_a}\left(\sum_i X_i\right)+
\sum_i \mathrm{Tr}\big(\sigma_a (Y_i-X_i^2)\big).
$$
This follows by expanding the first and second derivatives of the product, including the two equal mixed terms per pair. The tangent spin anticommutes with $z_i\cdot\Gamma$, so $X_i^2=s^2\|h_i\|^2 I/(1-s^2)$. The second derivative uses $z_i''=-\|h_i\|^2z_i$, giving $Y_i\ge -s\|h_i\|^2 I/(1+s)$. In particular the log Hessian is bounded below by $-s/(1-s^2)$ times the product metric. Averaging the identity and using $\sum q_a=1$ gives the sharper Fisher bound
$$
\sum_a q_a ((\log q_a)')^2\le \frac{s^2}{1-s^2}\sum_i\|h_i\|^2 ,
$$
because $\sum q_a\sigma_a=R/4^n$ and all the averaged $Y_i$ terms are zero. For any bounded real numbers $g_a$ this implies by Cauchy–Schwarz
$$
\sum_i\left\|\sum_a q_a g_a\nabla_i\log q_a\right\|^2
 \le \frac{s^2}{1-s^2}\mathrm{Var}_{q}(g).
$$
The variance is at the fixed label word. For product effects one can see the cancellation directly. Distinct site scores have zero cross moment because their product times $q_a$ is the corresponding mixed derivative of $q_a$ and the sum is constant.

The derivative control is averaged over answers. A single product answer may have squared gradient growing linearly in the length, for instance if each measured direction is perpendicular to the corresponding label. Also, extending the affine formula by increasing $s$ past one fails on a single opposite cap. So a flow that only rescales the first harmonics does not reach entangled strengths. A simultaneous redistribution maintaining the row sum and positivity would need further estimates.

## GHZ rules out the upper part of the spin interval

**Paper.** [The product-sphere score](HONEST.md) shows failure at $t=331/1000$ on six registers and at **every** fixed $t>3\pi/32$ for some length. It uses the first qubit of each register and two of the five spin axes. By the prior reduction this also rules out all-length models with arbitrary hidden quantum states on Bob at those strengths. There is no implication for unrestricted Bell responses. The explicit strength $21/100$ remains open. The same note gives the two-, three- and four-register optimization results.

**Stronger paper result.** [Random active-qubit measurements](LIMIT.md) bring the upper bound for honest Bob down to $0.25478075484$ with no restriction on length beyond being sufficiently large.
