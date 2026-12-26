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

**Numerical check.** I also fitted the tilt with a uniform distribution on the 16 sign vectors of positive parity at each site. Those vectors still have identity second moment before scaling. For a rank-one joint basis measurement of dimension $D=4^n$, let $v_a$ be the columns of the basis. Let $B$ have one row per sign word and one column per multi-index in $\{0,\ldots,5\}^n$. Its entries are the corresponding sign monomials with at most one letter per site. The target is
$A_{\alpha a}=(\sqrt5t)^{|\mathrm{supp}(\alpha)|}v_a^*(\bigotimes_i\Gamma_{\alpha_i})v_a$.
I used L-BFGS on $D\,\mathrm{mean}_\omega\log\sum_a \exp((BH)_{\omega a})-\langle H,A\rangle$, monitoring the maximum entrywise residual of $D B^T p/16^n-A$. At $t=0.21$ on three registers it fell below $2\cdot 10^{-7}$ for two entangled perturbations of a product eigenbasis of $\sum_j\Gamma_j$ and a random basis. For each of those tests $BA/D$ has negative entries. This is a diagnostic only. In particular the discrete design has limits. For one site aligned with a vertex, $x=z\cdot u$ has masses $1,10,5$ out of 16 at $1,1/5,-3/5$. The largest possible binary moment with balanced signs is $3/10$, attained by assigning the top half of these values the plus sign. The design cannot cover $t=1/3$ even though the continuous binary tilt can.

## What the overlap test changes

**Paper.** Page 2 of *Can we restore the pairing?* (Checkpoint 30, 20 December 2026) allows a common mass $\exp(-o(N))$ with a local law for repeated fixed experiments. Uniform independent questions suffice. For the product-ensemble tilt with the Born rule on Bob there is a useful limitation, even with arbitrary interaction terms across repetitions.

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

**Paper.** At $t=21/100$ the following works uniformly for all POVMs, even when the signed response to an effect is exponentially large. Use the continuous sphere ensemble in this argument. We can correct all spin moments involving at least $9n/10$ sites by a function bounded in absolute value by $r^n$ times the reference probability of that answer, with $r<1$. All lower moments of this correction are zero. Centering over the answers costs a factor two. Thus for any measurement whose nonconstant moments are confined to those high orders, all sufficiently long words have a strictly positive local model. More generally the correction can be added to any strictly positive model of the truncation with enough margin. Here are details of the two estimates behind this bound.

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
