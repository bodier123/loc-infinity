# Normalizing a table of word weights over a measurement

**Paper theorem.** For every entangled state there is one finite experiment with exponentially small overlap for the following rule. On each side the hidden draw supplies an arbitrary nonnegative weight for each possible word of rays. Multiply by the weights of the effects in the requested measurement, and normalize over the actual answer words. The weights of the rays can have arbitrary interactions across the word. They can change with both menus and the word length. They can vanish or differ by any factor.

In fact, even choosing from $\exp(o(N))$ such tables per hidden draw using the whole local question word still costs exponentially in the overlap of the **visible records alone**. Thus normalizing over the measurement is insufficient menu dependence for this rule. Arbitrary Bell responses remain open.

## Control

For ordinary correlated bits, first sample the whole string of bit pairs with the prescribed law, before the questions. For each bit pair the first sign is fair and the second agrees with it with probability $(1+t)/2$. If either lab can choose between two independent pairs, include both. At a lab holding a classical basis string $s$ use the weight
$$
 w_s(a^N)=\prod_i d\,|\langle a_i|s_i\rangle|^2
$$
for rays in dimension $d$. An effect with ray $a$ and trace $d\pi_{xa}$ has probability $d\pi_{xa}|\langle a|s_i\rangle|^2$. Completeness makes the normalizer exactly one. This covers reading either bit by refining the measurement to basis outcomes and forgetting the unused bit. It gives overlap one, including after classical processing. For separable states the same calculation works with shared pairs of local pure states.

## The experiment

On each side choose a finite spanning list of rank-one projectors $P_a$ and a finite set of settings $x$ with strictly positive numbers $\pi_{xa}$ satisfying
$$
 \sum_a \pi_{xa} P_a=I/d .
$$
Here spanning means real linear span of all Hermitian matrices. Each row is a probability vector. The effects are $d\pi_{xa}P_a$. Require the differences of the rows to span the kernel of $c\mapsto\sum_a c_aP_a$. Such lists can be made by taking a union of bases, assigning strictly positive weights via their uniform mixture, and adding small multiples of each vector of a kernel basis. Denote the corresponding objects for Bob by $Q_b,\tau_{yb},e$. Use independent uniform questions with laws $\beta,\gamma$. Write $P$ for the target record law, including the questions, and $U=(X,A),V=(Y,B)$.

Consider normalized responses of the form
$$
 p(x,a)=\beta_x\pi_{xa} r_a,\qquad
 r\ge0,\qquad \sum_a\pi_{xa}r_a=1\quad\text{for every }x, \tag{1}
$$
and the analogous form on Bob. For suitable finite lists the target $P$ lies **outside** the convex hull of products of (1). Indeed the kernel condition makes $r_a=d\operatorname{Tr}(R P_a)$ for a unique Hermitian trace-one $R$. Its expectations on all listed rays must be nonnegative. An analogous matrix $S$ exists on Bob. Tomography would then give $\rho=\mathbb E R\otimes S$. Choose increasing lists containing a fixed spanning list and with dense union of rays. The matrices are uniformly bounded by the fixed list, since any constituent basis gives nonnegative entries summing to one. Every limit along the increasing lists is positive semidefinite. If all the decompositions existed, taking a subsequence of bounded-size convex combinations by Carathéodory would give a separable state. Fix lists excluding this possibility.

The word rule on Alice, conditional on the hidden draw, uses
$$
 p_w(a^N\mid x^N)=
 \frac{w(a^N)\prod_i\pi_{x_i a_i}}{Z(x^N)},\qquad
 Z(x^N)=\sum_{a^N}w(a^N)\prod_i\pi_{x_i a_i}. \tag{2}
$$
There is at least one positive weight. The two labs use independent private draws given their shared randomness. Private random choices of the tables before seeing the questions can be included in this randomness.

## Why overlap would force (1)

Suppose the overlap with $P^{\otimes N}$ is $\exp(-o(N))$ on a subsequence. Normalize the common part of the record laws, then use the simulator's posterior for the hidden draw given the records. Write $D$ for relative entropy and $Q$ for this extended law. By domination its divergence to the simulator and its record divergence to $P^{\otimes N}$ are both $o(N)$. We can take the initial shared draw to have finite support by convexity in the finite record space.

We can condition on a variable $L$ including the hidden draw and $o(N)$ extra bits such that
$$
 \begin{split}
 &I_Q(U_i;V_i\mid L)=o(1)\quad\text{uniformly in }i,\\
 &\mathbb E_L D\big(Q_{U^N\mid L}\,\Vert\,\beta^{\otimes N}p_{w_L}\big)=o(N) \tag{3}
 \end{split}
$$
and likewise on Bob. To see this, first include the two table indices if there are short lists. Recording the selected indices and comparing to independent uniform indices costs at most the log product of the list sizes in the divergence bound. The reference word laws conditional on the draw and indices are products between the labs. The chain rule therefore gives conditional mutual information $o(N)$ between the full records. While some coordinate has conditional mutual information above $\eta$, reveal both its records. The chain rule decreases the full conditional mutual information by at least $\eta$ each time. Choose $\eta\to0$ slowly enough to reveal $o(N)$ records. The cost of the additional conditioning in the second line of (3) is at most their entropy.

It remains to show that for a random coordinate and conditional draw in (3), the one-side law approaches (1). This step has to allow conditioning on events of probability $\exp(-o(N))$, so single-coordinate expectations under the original simulator would not suffice.

### Changing the weights of the effects

Put $\nu_a=\sum_x\beta_x\pi_{xa}$. Fix $L$ and any real arrays $f_{i,xa}$ bounded in absolute value by one, with $\sum_x\beta_x f_{i,xa}=0$ for each $i,a$. For small positive $\delta,h$ set
$$
 \pi'_{i,xa}=\pi_{xa}+\delta(\pi_{xa}-\nu_a)+h f_{i,xa}.
$$
Use these positive numbers only in the partition function and in a comparison conditional law like (2). They need not be physical measurement weights. Uniformly over all the choices,
$$
 \mathbb E_{\beta^{\otimes N}} \log (Z'/Z)\le C N h^2/\delta. \tag{4}
$$
For the proof replace one site at a time. Holding the other questions fixed, the old partition function is $R_x=\sum_a\pi_{xa} c_a$ for some nonzero $c\ge0$. Scale the coefficients to sum to one. Write $m=\mathbb E_\beta R_x$ and $S_x=\sum_a f_{i,xa}c_a$. By $\log(1+v)\le v$, the expected change is at most
$$
 \mathbb E_\beta \frac{\delta(R_x-m)+hS_x}{R_x}
 =\mathbb E_\beta \frac{-\delta(R_x-m)^2-h S_x(R_x-m)}{mR_x}
 \le C h^2/\delta.
$$
Here $\mathbb E_\beta S_x=0$ and $m,R_x$ are bounded below by the smallest original weight. This proves (4).

Replacing the question law in (4) by $Q_{X^N\mid L}$ and averaging in $L$ costs $o(N)$. Indeed changing one question changes either log partition by at most a fixed constant by positivity of the weights. The bounded differences exponential moment bound and the entropy inequality give an error at most $C'\sqrt{N\mathbb E_L D(Q_{X^N\mid L}\Vert\beta^{\otimes N})}$, which is $o(N)$ by (3). Comparing the conditional law in (3) to the version of (2) with $\pi'$ by nonnegativity of relative entropy now gives
$$
 \mathbb E_Q\sum_i \log\frac{\pi'_{i,X_i A_i}}{\pi_{X_i A_i}}
 \le C N h^2/\delta+o(N).
$$
The first-order term from $\delta$ has expectation $o(N)$ for fixed $\delta$. Indeed $P_{XA}(x,a)=\beta_x\pi_{xa} d\operatorname{Tr}(\rho_A P_a)$ makes the expectation of $(\pi_{xa}-\nu_a)/\pi_{xa}$ zero. The average of the coordinate laws under $Q$ tends to $P$ by the record divergence bound and Pinsker's inequality. Taylor expansion thus gives
$$
 \frac{h}{N}\sum_i\mathbb E_Q \frac{f_{i,X_i A_i}}{\pi_{X_i A_i}}
 \le C''(h^2/\delta+\delta^2+h^2)+o(1).
$$
Take $h=\delta^{3/2}$, divide by $h$, let $N$ tend to infinity and then let $\delta$ decrease to zero.

The arrays can be chosen separately for every $i,L$. Maximizing the linear expression over the centered arrays therefore shows that the conditional coordinate laws approach the subspace $\{\beta_x\pi_{xa}r_a\}$ on average. Indeed the maximum is nonnegative and vanishes precisely on this subspace by orthogonality. Their question marginals approach $\beta$ on average by (3), entropy subadditivity and Pinsker. Compactness of the finite probability simplex gives vanishing average distance to (1), including nonnegativity and normalization.

Apply the same argument on Bob. The first line of (3) lets us replace the joint conditional coordinate law by the product of its two marginals with vanishing error. Averaging over $i,L$ puts $P$ in the closed convex hull excluded above. This contradiction proves a strictly positive asymptotic loss rate.

**Scope.** This rules out (2) even if the aim is only overlap on the outputs. A model can still assign unrelated odds to the same two rays when the other effects in the measurement change. The experiment here by itself gives no Bell violation.

## An explicit spin control at $21/100$

Here the very same experiment admits an ordinary local model with **overlap one** at every repetition. Use all distinct directions $v$ obtained by normalizing nonzero lattice vectors in $[-6,6]^5$. Start with uniform weights on this symmetric list. Vary the weights by sufficiently small positive multiples of a basis of
$$
 \{c:\sum_v c_v=0,\ \sum_v c_v v=0\}.
$$
Include the original setting too. For direction $v$ use the effect $\pi_{xv}(I+v\cdot\Gamma)$ and split its rank-two range using a fixed orthonormal basis if rays are desired. Use the same menu in both labs. Upon forgetting the split, the conditional probabilities are
$$
 \pi_{xv}\pi_{yw}(1+t\,v\cdot w).
$$
Even with the split, the two weights within a direction are equal and the spin vector of each ray is $v$. Applying the argument up to (1) and then averaging within directions would give $r_v=1+u\cdot v$ by the chosen kernel, and similarly $1+u'\cdot w$ on Bob. Rounding six times a unit vector to the lattice gives distance at most $\sqrt5/2$. The angle to the resulting direction is acute and has sine at most $\sqrt5/12$. Nonnegativity on this symmetric net forces $\|u\|^2,\|u'\|^2\le144/139$. The observed bilinear coefficients would require
$$
 5t=\mathbb E(u\cdot u')\le144/139<21/20 ,
$$
which is impossible at $t=21/100$.

In contrast, [the one-register rule](SPIN.md#single-register-margin) uses the other effects in the measurement to change the odds and works up to $9/35$. Independent repetitions therefore give overlap one. All settings in this example can be made arbitrarily close to each other, with a fixed positive separation chosen before repeating. The exponent bound need not be uniform in that separation.
