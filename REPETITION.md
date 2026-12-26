# How much of a repeated experiment must a local model reproduce?

**Lean.** For a finite experiment $P(a,b\mid x,y)$ with nonempty alphabets, draw $N$ question pairs independently, uniformly on both sides. Let $P_N$ be the conditional product law. Alice and Bob can share randomness. Each sees their own question word and returns a whole answer word. Denote their conditional law by $L$. Put

$$
O_N(P,L)=\mathbb E_{x^N,y^N}\sum_{a^N,b^N}
 \min\{P_N(a^N,b^N\mid x^N,y^N),L(a^N,b^N\mid x^N,y^N)\}.
$$

Exactly one alternative holds.

* If $P$ is local, independent draws of its hidden tables give $O_N=1$ for every $N$.
* If $P$ is nonlocal, there is a **single** $0<r<1$ such that $O_N(P,L)\le 2r^N$ for **every** $N$ and every local $L$ on those words.

Thus it suffices to attain $O_N\ge q^N$ for arbitrarily large $N$ for each $0<q<1$. Both the subsequence and the model can change with $q$. This is the uniform-question version of the overlap criterion in Checkpoint 30, equation (1). The proof below uses finite rectangles and an elementary exponential moment bound. It makes no claim about the numerical exponent in equation (1a).

[Overlap.lean](Solution/Repetition/Overlap.lean) defines the two rates and proves the exponential bound. [Product.lean](Solution/Repetition/Product.lean) proves the converse. [Powers.lean](Solution/Repetition/Powers.lean) applies them to the original all-powers statements.

## The step that permits whole-word answers

[Separate](Solution/Repetition/Separation.lean) a nonlocal $P$ from the convex hull of deterministic one-trial tables and add a constant to get a nonnegative payoff $f(a,b,x,y)$. Let $v$ bound every deterministic mean and choose $t$ strictly between $v$ and the target mean. Fix any two deterministic word tables. Let $E$ be the set of input pairs where their total score is at least $Nt$. Write $p_R$ for the density of $E$ in a rectangle $R=S\times T$ of question words, with zero density on the empty set.

Set $c=(v+t)/2$ and choose a positive integer $m$ such that $\sum_{a,b,x,y} f(a,b,x,y)/m\le t-c$. Maximize

$$
 |R|p_R^m
$$

over all rectangles. Assume $E$ has positive probability. The maximizing rectangle has $p_R>0$ and occupies a fraction at least $\Pr(E)^m$ of the entire question space.

Every subrectangle $D$ satisfies $|D|(p_D/p_R)^m\le |R|$. Bernoulli's inequality gives

$$
 |D|p_D \le p_R\left(|D|+|R|/m\right).
$$

At position $j$, split $R$ by the local records $(x_j,a_j)$ and $(y_j,b_j)$. Each cell is a rectangle even if each answer is a function of the entire local word. Multiply the bound by the cell's payoff and sum. The resulting [conditioning estimate](Solution/Repetition/Rectangle.lean) is

$$
 \mathbb E_R[1_E f_j]\le p_R\left(\mathbb E_R f_j+\frac{\sum f}{m}\right).
$$

Summing over $j$ and dividing by $p_R$ gives $\mathbb E_R\sum_j f_j\ge Nc$. This is the **unconditioned** average on $R$. On $R$ the two local words are independent. At each position Alice can best respond to Bob using just $x_j$. Bob can then best respond to her new answer using just $y_j$. Neither change decreases the mean there. Call the resulting payoffs $h_j(x_j,y_j)$. Under the original uniform questions each has mean at most $v$.

## Why the rectangle is small

The [moment bound](Solution/Repetition/Moment.lean) gives $s>0$ and $0<q<1$ such that

$$
 \mathbb E_{x,y}\exp(s(h_j(x,y)-c))\le q
$$

simultaneously for all one-trial strategies. The proof uses $|e^u-1-u|\le u^2$ for $|u|\le1$. The unrestricted average of the product of these exponentials is at most $q^N$ by independence of the input pairs. Its average on $R$ is at least one by $e^u\ge1+u$ and the lower bound on the sum of the means. Therefore $\Pr(E)^m\le\Pr(R)\le q^N$. The [threshold bound](Solution/Repetition/Threshold.lean) holds uniformly over the original word tables. It carries over to arbitrary mixtures.

The [independent product law](Solution/Repetition/Payoff.lean) has exponentially small failure probability by the same moment argument with the opposite sign. Split the overlap at the threshold. Its contribution on success is bounded by the local success probability, and on failure by the target failure probability.

## What this settles for the spin state

* [The finite Bell obstruction](MATCHING.md#direct-finite-bell-game) and `spin_exponential` give a fixed experiment with exponential loss for every physical spin strength $t>385088920/1162261467$, including the full-rank PPT example at $83/250$. The experiment and its rate can depend on the state.
* `refute_any_of_slow` gives $\neg\mathrm{LocEqSep}$ if the slow-loss condition holds on **every** fixed finite joint experiment for one entangled state. The number of copies in that experiment is fixed before taking $N$ to infinity.
* **Open.** At $21/100$, `candidate_suffices` supplies the entanglement premise. The slow-loss premise is missing.
