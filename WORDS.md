# Whole-word reweighting and the correlated-bit test

**Paper results.** Both parties see their whole local question words. Neither needs a quantum state. I use independent questions with full support and the overlap
$$
 {\cal O}(P_N,L_N)=\sum_{\omega}\min(P_N(\omega),L_N(\omega))
$$
on records including the questions. A zero exponent means $-\log{\cal O}=o(N)$ along an unbounded sequence. The point of the test is that a multiplicative loss of four **once per word** is harmless, whereas a factor of $1.001$ on every letter is fatal.

For a control, take ordinary fair signs $A,B$ with $\mathbb E AB=t$, $0<t<1$. The direct simulation shares a fair sign, then Bob flips it with probability $(1-t)/2$. It has overlap one at every length. Measuring the same single spin axis in the two labs gives exactly this law.

## Reweighting answers after seeing all the questions

Start with any fixed single-experiment local sampler. The seed $z$ has law $\mu$. Write the response laws as $F_x(a\mid z)$ and $G_y(b\mid z)$, independent conditional on the seed, and the resulting behavior including questions as $R$. Assume it gets the individual answer marginals of the target $P$ right for each question. First take **strictly positive** response laws, with
$$
 B(z)=\max_{x,y,a,b}\{-\log F_x(a\mid z),-\log G_y(b\mid z)\},
 \qquad \mathbb E e^{c B}<\infty
$$
for some $c>0$. All question and answer sets are finite. Repeat with independent seeds, but give each side an arbitrary weight on entire answer words depending on its entire question word. For Alice the new response is
$$
 \frac{W_{\mathbf x}(\mathbf a)}{Z_{\mathbf x}(\mathbf z)}
       \prod_{i=1}^N F_{x_i}(a_i\mid z_i),\qquad
 Z_{\mathbf x}(\mathbf z)=\sum_{\mathbf a}W_{\mathbf x}(\mathbf a)
          \prod_{i=1}^N F_{x_i}(a_i\mid z_i). \tag{1}
$$
The weights are nonnegative, finite, with at least one positive weight per word. Bob can use different weights. There is no bound on the ratios, the degree of the interactions or their dependence on $N$.

**Claim.** If $P\ne R$, every such sampler has overlap at most $\exp(-\Omega(N))$ with $P^{\otimes N}$. The exponent is uniform over the weights. Even choosing from $\exp(o(N))$ such weight tables per side using the entire seed word cannot fix this.

**Proof.** For fixed $\mathbf x$, put $m_{\mathbf x}=\mathbb E\log Z_{\mathbf x}$. For every fixed $\varepsilon>0$,
$$
 \Pr(|\log Z_{\mathbf x}-m_{\mathbf x}|>\varepsilon N)
       \le 2\exp(-c_\varepsilon N). \tag{2}
$$
Changing one label from $z$ to $z'$ changes the log by at most $B(z)+B(z')$, by bounding each summand separately. In the martingale revealing the labels in order, each increment $D_i$ therefore satisfies $|D_i|\le B(z_i)+\mathbb E B$. The conditional exponential moment of $D_i$ is at most $\exp(C s^2)$ at argument $s$ near zero. Use the zero conditional mean and $e^u\le1+u+u^2e^{|u|}/2$. Iteration and the exponential Markov inequality give (2) with constants independent of the weights.

Under the **original** sampler $\mathbb E[W_{\mathbf x}(\mathbf A)/Z_{\mathbf x}(\mathbf z)\mid\mathbf z]=1$. By Markov and (2), the event
$$
 W_{\mathbf x}(\mathbf A)>\exp(m_{\mathbf x}+2\varepsilon N)
$$
has exponentially small probability. This event involves only the answers and questions, so the same bound holds under the **target** by equality of the one-party marginals. Under the **new** sampler the probability of $\log Z_{\mathbf x}<m_{\mathbf x}-\varepsilon N$ is exponentially small because the initial seed law has not changed.

Discard the first exceptional set on the target side and the second on the simulation side, also doing so for Bob. Each loss of overlap is exponentially small. On the remainder the new law is bounded above by $e^{6\varepsilon N}R^{\otimes N}$ after integrating out the seeds. Its overlap is at most
$$
 e^{3\varepsilon N}\left(\sum_\omega\sqrt{P(\omega)R(\omega)}\right)^N.
$$
Choose $\varepsilon$ small, since the affinity is strictly below one. For a list of possible weights the exceptional probabilities and the domination bound can all be summed over the list. This proves the claim.

The argument also works with different local weights on every trial. It uses that the only label dependence in (1) comes from the initial product rule and the choice from a short list. A general function of $(\mathbf a,\mathbf x,\mathbf z)$ has no such restriction.

## Gaussian logits calibrated before normalization

The first attempted bit rule shares $N$ independent standard normal variables $Z_i$. The answer word $\mathbf a\in\{\pm1\}^N$ gets probability proportional to
$$
 W(\mathbf a)e^{s\mathbf a\cdot Z}
$$
and Bob uses $V(\mathbf b)e^{r\mathbf b\cdot Z}$ with $s,r\ge0$. Integrating the **unnormalized** product of exponentials produces the factor $\exp(sr\,\mathbf a\cdot\mathbf b)$ times a constant. Thus $sr=\operatorname{atanh}(t)$ matches the desired bit odds before normalization.

With constant weights the actual correlation is
$$
 c(s,r)=\mathbb E[\tanh(sZ_1)\tanh(rZ_1)].
$$
For $U=\tanh(sZ_1)$, $U^2\le sZ_1 U$. Gaussian integration by parts gives $\mathbb E U^2\le s^2(1-\mathbb E U^2)$. Consequently
$$
 c(s,r)\le\frac{sr}{\sqrt{(1+s^2)(1+r^2)}}\le\frac{sr}{1+sr}<t
$$
at the proposed calibration, since $\operatorname{atanh}t<t/(1-t)$. The preceding result already gives exponential loss for every deterministic pair of word weights at fixed $s,r$.

**Control.** Uncalibrated Gaussian bits have no such problem. Choose $s=r$ by solving $\mathbb E\tanh^2(sZ_1)=t$. Continuity and strict increase from zero to one give a unique finite solution. With constant weights this reproduces the independent pairs exactly. It is the proposed calibration before normalization that fails.

## Allowing private random weights

Even independent private randomization over arbitrarily many weights cannot save the calibrated bit rule. Assume the weights are chosen independently of $Z$ and independently in the two labs. Conditional on these choices the two word draws are independent given $Z$. The gains can be unequal. Define
$$
 f(q)=(1+\sqrt q)\log(1+\sqrt q)+(1-\sqrt q)\log(1-\sqrt q)
$$
with the usual continuous endpoint convention.

**Necessary bound for zero exponent.** For fixed gains, zero exponent implies
$$
 sr\ge f(t)(1+f(t)). \tag{3}
$$
In particular $t=21/100$ needs $sr\ge 0.26559\ldots$ while $\operatorname{atanh}t=0.21317\ldots$. Throughout $0<t\le1/3$, $f(t)\ge t$ by its series and $\operatorname{atanh}t\le t+t^3/[3(1-t^2)]<t+t^2$. Thus calibration fails this control. The proof below also handles fixed-product gains varying with $N$.

### An information bound stable under subexponential conditioning

Write $\gamma$ for standard Gaussian measure on $\mathbb R^N$, $J$ for Alice's private choice, and $a$ for an entire sign word. Suppose a law $Q$ on $(J,Z,A)$ has relative entropy $o(N)$ to the rule
$$
 \nu(dj)\,\gamma(dz)\,p_j(a\mid z),\qquad
 p_j(a\mid z)\propto w_j(a)\exp(s a\cdot z)
$$
for $s$ bounded and nonnegative. Then
$$
 2I_Q(A;Z)\le N h(s)+o(N),\qquad
 h(s)=\frac{\sqrt{1+4s^2}-1}{2}. \tag{4}
$$
Here the $o(N)$ is along the assumed sequence. The result allows arbitrary interactions in each $w_j$, including zero weights.

First take a prescribed law $\alpha$ on words and exact Gaussian marginal for $Z$. Define
$$
 F_\alpha(s)=\max\{s\,\mathbb E[A\cdot Z]-I(A;Z):\
                         A\sim\alpha,\ Z\sim\gamma\}.
$$
This maximum is attained by a conditional softmax with some weights supported on the support of $\alpha$. Indeed minimize
$$
 \mathbb E_\gamma\log\sum_{a\in\operatorname{supp}\alpha} e^{b_a+s a\cdot Z}
                  -\sum_a\alpha_a b_a.
$$
After setting $\max b=0$ it tends to infinity as any coordinate tends to minus infinity. Differentiation at a minimizer gives the desired marginal. Nonnegativity of conditional relative entropy proves optimality, with value the displayed minimum minus the entropy of $\alpha$. This also gives measurable optimal values, by taking the infimum over rational offsets on each support.

For the optimizing law write $m(Z)=\mathbb E[A\mid Z]$ and $q=\mathbb E\|m(Z)\|^2/N$. Applying the Gaussian logarithmic Sobolev inequality to the conditional masses, whose log gradients are $s(a-m)$, and summing gives
$$
 2 I(A;Z)\le s^2 N(1-q).
$$
For clarity, the inequality used for a smooth positive function $p$ is
$\operatorname{Ent}_\gamma p\le \tfrac12\mathbb E_\gamma[\|\nabla p\|^2/p]$.
It follows by averaging $p(e^{-v}z+\sqrt{1-e^{-2v}}\,G)$ over an independent standard normal $G$. The derivative of entropy is minus the integral of squared gradient divided by the averaged function, by Gaussian integration by parts. Cauchy–Schwarz bounds that integral by $e^{-2v}\mathbb E\|\nabla p\|^2/p$. Integrate from zero to infinity. The softmax functions on the support are positive, bounded and have bounded log gradients.

Integration by parts on $m$ gives $sN(1-q)=\mathbb E[Z\cdot m]\le N\sqrt q$. Thus $s^2(1-q)\le h(s)$, proving (4) for this optimizer.

For the stability step let $\alpha_j$ be the law of $A$ given $J=j$ under $Q$, and put $F(s)=\mathbb E_{Q_J}F_{\alpha_j}(s)$, $M=\mathbb E_Q A\cdot Z$, $I=I_Q(A;Z\mid J)$. Then
$$
 sM-I\ge F(s)-o(N),\qquad
 s'M-I\le F(s')+o(N) \tag{5}
$$
for every bounded $s'\ge0$. To verify this, evaluate the conditional relative entropy to the softmax at slope $s$ with the actual weights. Its expectation is $o(N)$ by the chain rule. Expanding the logs gives
$$
 sM-I=\mathbb E_Q\log\sum_a w_J(a)e^{s a\cdot Z}
        -\mathbb E_Q\log w_J(A)-H_Q(A\mid J)-o(N).
$$
One can subtract the offsets conditionally on $J$ before integrating, which avoids any integrability issue for the private weights. Replacing the conditional $Z$ law by $\gamma$ in the log partition costs $o(N)$. The log partition is $s\sqrt N$-Lipschitz, so the error is at most $s\sqrt{2N\mathbb E_{Q_J}D(Q_{Z\mid J}\Vert\gamma)}$ by Gaussian concentration and the entropy inequality. The concentration bound follows by applying the same logarithmic Sobolev inequality to exponentials of the Lipschitz function and integrating the resulting log moment bound. Now minimize the offsets to get the first inequality. For the second, take the minimizing offsets at $s'$ and use nonnegativity of conditional relative entropy. Equivalently take the infimum pointwise over rational offsets after the uniform error bound.

Set $s'=(1+\varepsilon)s$ for fixed $\varepsilon>0$. Evaluating $F(s)$ on the optimizers at $s'$ gives
$$
 F(s')\le(1+\varepsilon)F(s)+\varepsilon N h(s')/2 .
$$
Combine with (5) to get $2I\le Nh(s')+o(N)$ for fixed $\varepsilon$. Also $I_Q(A;Z)\le I+I_Q(J;Z)$ and the last term is $o(N)$ by the assumed relative entropy. Let $\varepsilon$ tend to zero. This proves (4).

### Converting the bound into an overlap obstruction

Suppose the overlap is $\exp(-o(N))$ on a subsequence. Normalize the common part of the two laws and extend it to all simulation variables by the simulator's conditional law given the answers. Write $Q$ for this extension. Its divergence to the simulator and its answer divergence to the target are both $o(N)$ by domination. Thus $H_Q(A),H_Q(B)\ge N\log2-o(N)$, and $N^{-1}\sum_i\mathbb E_Q A_i B_i=t+o(1)$ by the target's exponential concentration. Also $I_Q(A;B\mid Z)=o(N)$ by conditional independence in the original simulator.

Reveal a list $S$ of $o(N)$ pairs of answer bits so that $\max_i I_Q(A_i;B_i\mid Z,S)=o(1)$. Indeed, while one of these conditional informations exceeds $\eta$, adjoin that pair of bits. The chain rule decreases the remaining full-word conditional mutual information by at least $\eta$. Take $\eta\to0$ slowly enough. The list of positions is deterministic and the revealed bits cost $H(S)=o(N)$.

Set $q_A=N^{-1}\sum_i\mathbb E_Q(\mathbb E_Q[A_i\mid Z,S])^2$ and similarly for $q_B$. Conditional Pinsker and Cauchy–Schwarz give $t\le\sqrt{q_A q_B}+o(1)$. Conditional entropy subadditivity and convexity of $f$ give
$$
 N f(q_A)\le 2I_Q(A;Z,S)+o(N)\le Nh(s)+o(N)
$$
and the corresponding inequality for Bob. A gain tending to zero is impossible by this one-sided bound alone. Thus for bounded gain product one may take subsequences with finite positive limiting gains. Now $h(s)(1+h(s))=s^2$. The function $g(q)=f(q)(1+f(q))$ has nonnegative power-series coefficients since
$f(q)=\sum_{k\ge1}q^k/[k(2k-1)]$.
In particular $g(\sqrt{uv})\le\sqrt{g(u)g(v)}$ by Cauchy–Schwarz, giving (3).

This is a failure for a specific family of rules. It says nothing against nonlinear use of the seed inside the word weights or an arbitrary shared table. The correlated-bit experiment has a perfect local model.
