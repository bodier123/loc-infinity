# Independent labels on the edges

**Paper theorem.** Suppose a finite-dimensional bipartite state is Bell local at every tensor power. Start with any **finite** lists of measurements for Alice and Bob. A measurement on the list has an ordered set of $k$ ports, where $k$ is any positive integer, and acts jointly on those $k$ systems. Different measurements can have different arities.

There are measurable stochastic responses
$$
 p_M(a\mid u_1,\ldots,u_k),\qquad q_L(b\mid u_1,\ldots,u_l)
$$
that work simultaneously on **every finite bipartite multigraph** built from those lists. Each edge carries its own independent uniform label in $[0,1]$. Each vertex uses only its measurement, its own ordered incident labels and private randomness. On the quantum side put a copy of the state on each edge, perform the indicated measurements and keep all the answers. The two joint answer laws agree. No additional common random seed is needed.

The same conclusion follows from subexponential overlap for every fixed repeated Bell experiment by the repetition test. It is important that the premise permits arbitrary word responses and a new law at every size. Independence of edge labels is a **conclusion**. The lists can still be chosen before constructing the responses.

**Bit control.** For ordinary fair bits of correlation $t$, put a fair sign and an independent flip of probability $(1-t)/2$ on each edge. The two endpoints use the original and the possibly flipped sign, respectively. Any classical processing of the incident signs now works on every graph with overlap one.

A consequence is that an obstruction on a finite collection of bipartite networks with independent edge sources suffices for an ordinary two-laboratory Bell violation on a finite power. It suffices to use **simple** graphs for the network test. This statement concerns the same source on every edge and the same response for every occurrence of a given ordered measurement. The vertices in a lab are not assumed to be separated in the original Bell problem.

## 1. Sampling a few groups from a lab

Let $X_1,\ldots,X_m$ be iid inputs from a finite law $\pi$, possibly with a huge alphabet. Let $Y_1,\ldots,Y_m$ be answers with a fixed alphabet of size $d$. The entire answer list can depend on the entire input list. Choose $k$ distinct positions in uniform random order independently of the records, and forget their positions.

The law of their records is within $o(1)$ in total variation of a mixture of iid lists of length $k$ of the form
$$
 X\sim\pi,\qquad Y\mid X\sim p(\cdot\mid X).
$$
Here $k,d$ are fixed, $m$ grows, and the error is **uniform in $\pi$ and the input alphabet**. In particular the mixture can be sampled independently of the $k$ new inputs.

Write $R_i=(X_i,Y_i)$ and take an independent uniform permutation $\sigma$. For $s<m$ put
$$
 C_s=(\sigma,R_{\sigma(1)},\ldots,R_{\sigma(s)}),\qquad
 h_s=H(R_{\sigma(s+1)}\mid C_s)-H(\pi).
$$
These numbers decrease by conditioning and exchangeability of the unused positions in the random order. Also
$$
 \log d\ \ge h_s\ \ge -\frac{s\log d}{m-s}.
$$
In fact the conditional entropy of the remaining inputs given the permutation and the prefix is at least $(m-s)H(\pi)-s\log d$. The input prefix was independent of the rest, and its answers cost at most $s\log d$. Apply entropy subadditivity and average over the next position. This also bounds the mean divergence of the next input's conditional law to $\pi$ by $s\log d/(m-s)$.

Given $C_s$, approximate the next $k$ records by independent ones. At each indicated position take a fresh input from $\pi$ and the true conditional law of the answer given that input and $C_s$. The mean relative entropy to this approximation is at most
$$
 \sum_{j=0}^{k-1}(h_s-h_{s+j})+\frac{k s\log d}{m-s}.
$$
The first term is the total correlation of the records given the prefix, by the entropy chain rule. The second is the cost of replacing the individual input laws by $\pi$. For $s$ uniform from zero through $\lfloor\sqrt m\rfloor$ the first term tends to zero by telescoping, and the second does too. Pinsker gives the total variation estimate.

Finally, conditional on the prefix positions and records, the remaining order is uniform. Each kernel depends on its own position and the prefix, with no dependence on the unused order. Sampling positions with replacement changes total variation by at most $\binom{k}{2}/(m-s)$. Averaging the resulting independent positions gives the **same** kernel at each of the $k$ draws. The prefix and $s$ give the mixture. This proves the assertion.

## 2. Hiding a simple graph among unrelated measurements

Pad the descriptions of the measurements to a common maximum number $D$ of input indices, ignoring unused indices. A lab's input is a list of $m$ groups. Each group specifies a measurement from its list and an ordered $D$-tuple of indices in $[n]$. If any index repeats within the lab use a fixed fallback. Otherwise perform the disjoint measurements. These are ordinary finite Bell menus on $n$ copies. Use an arbitrary law of deterministic local tables given by the hypothesis. In particular a table can coordinate **all** the groups within a lab.

Fix a simple bipartite graph with prescribed measurements. Pick uniformly ordered distinct positions for its vertices on each side, independently between the labs. Use independent uniform indices for its edges, placing the same index at both ends of each edge. Fill spare positions, spare ports and dummy groups with fresh independent indices. Dummy measurements are independent uniform choices from the corresponding finite list. Take $n/m^2\to\infty$, for example $n=m^3$. Except with probability $O(D^2m^2/n)$ all indices not intentionally shared are distinct. On this event the selected quantum answers have exactly the desired graph law. The labs get no marks indicating which groups were selected.

For a fixed draw of the deterministic tables, apply section 1 to each lab separately. Use as $\pi$ the uniform measurement choice and $D$ independent uniform indices. Condition the sampled groups on the prescribed measurement choices. This costs at most a fixed factor in the error since the lists and graph are fixed. Thus on either side the approximation holds for the answer kernel **averaged over independent uniform tuples of active indices**. The original kernel here already averages over the random selected positions and the other inputs.

The tuples on one side retain this marginal law when we identify the two ends of each graph edge. Conditional on the active tuples and the fixed tables, the two labs' remaining random positions and dummy inputs are independent. Consequently the error in the joint answer law is at most the sum of the two one-sided errors. There is no conditioning of an error bound on a rare matching event across the labs.

After also averaging the initial hidden draw we have, up to $o(1)$, a mixture of network strategies. A strategy in the mixture uses independent uniform labels in $[n]$ on the edges and one kernel for every measurement on each side. Spare ports can be averaged out locally. The law of the strategy is independent of the graph. In applying section 1 one can use the same random-prefix construction for every fixed sample size.

For any graph and answer event let $Z$ be its probability under one such strategy and let $p$ be the quantum probability. We have $\mathbb E Z\to p$. Apply the argument to two disjoint copies of the same graph and event. Conditional on the chosen kernels these use independent labels, so $\mathbb E Z^2\to p^2$. For any finite collection of tests, a single pair of kernels therefore has vanishing total squared error. Enumerating the tests gives a sequence converging on all finite simple graphs.

## 3. Passing to a limit of kernels

View the finite kernels as step functions on powers of $[0,1]$. For an $r$-variable function define
$$
 \|F\|_\square=\sup_{S_1,\ldots,S_r}
     \left|\int F(u)\prod_i 1_{S_i}(u_i)\,du\right|.
$$
For responses in $[0,1]$ changing one vertex changes a simple graph probability by at most the corresponding cut norm. Freeze the edges away from this vertex. The neighbors are distinct, each contributing a function of just one incident label. Integrating their level sets gives the bound. Sum over vertices to compare two families.

Here is the compactness argument for the finite family of functions. Given any finite partition of the label interval, replace each function by its mean on product cells. If an error has cut norm above $\varepsilon$, refine the common partition by the sets witnessing it. The sum of squared $L^2$ norms of all the cell means increases by at least $\varepsilon^2$ by orthogonal projection and Cauchy–Schwarz. It is bounded by the number of functions, and each refinement multiplies the atom count by at most $2^D$.

Use successive accuracies $1/j$, keeping the partitions nested. At each fixed level the number of atoms is uniformly bounded. Pad with empty atoms and pass to a subsequence on which all atom sizes and integrals on product cells converge, at all levels. Realize the limiting partition tree by nested intervals of the prescribed lengths. The limiting cell means form bounded martingales, hence have $L^2$ limits, still stochastic since the cell means were. Zero-volume cells may be ignored. At fixed level every graph probability for the cell means converges by finite summation, since terms using vanishing atoms have vanishing mass. The cut estimate followed by $j\to\infty$ proves exact agreement on all simple graphs.

## 4. Recovering parallel edges

Fix a graph and its answers. Its probability is a contraction of vertex tensors. The classical leg space is $L^2[0,1]$. For the quantum tensors take any real factorization $\rho=\sum_i R_i\otimes S_i$ into Hermitian matrices. At an Alice vertex insert the tensor with entries $\operatorname{Tr}(M_a\bigotimes R_{i_j})$, and use the $S_i$ at Bob. The quantum leg space is finite dimensional.

Induct on the maximum edge multiplicity. From **each** parallel class of size at least two cut one edge, collecting all cut ports. Take $l\ge2$ copies of the graph and wire each cut Alice port to the corresponding Bob port in the next copy cyclically. The maximum multiplicity drops. The original graph corresponds to $l=1$.

Multiplying the Alice tensors in a single copy gives a kernel $A(u,w)$ on the cut and uncut edge variables. Similarly write $B(v,w)$ for Bob. These are Hilbert–Schmidt kernels. Let $T=AB^*$, a trace-class operator. The probability on the cyclic construction is $\operatorname{Tr}(T^l)$, also for $l=1$ by the Hilbert–Schmidt pairing. This holds separately for the classical and quantum representations.

Traces agree for every $l\ge2$ by induction. For trace-class operators these traces determine the trace at $l=1$. For instance
$$
 \sum_{l\ge2} z^{l-2}\operatorname{Tr}(T^l)
       =\sum_{\lambda\ne0}\frac{\lambda^2}{1-z\lambda}
$$
near zero, with eigenvalues counted with algebraic multiplicity by Lidskii's theorem. The right side is meromorphic with poles determining the nonzero eigenvalues and their multiplicities. The eigenvalues are absolutely summable. Summing them recovers the trace. This proves the multigraph assertion.

In particular two vertices with many parallel edges recover the original arbitrary joint measurement experiment. The construction used no compatibility of the initial local tables between different sizes or menus.

## Finite sampling bound in Lean

**Lean.** [Table.replacement and Table.both](Solution/Matching/Coupling.lean) verify the two-lab bound used for the [direct game](MATCHING.md#direct-finite-bell-game). This version selects the positions **with replacement**. At a repeated position a fixed one of its proposed inputs is used and the corresponding answer is read each time. Changing this convention or sampling without replacement costs at most the collision probability times the score range in each lab.

Fix a finite answer alphabet, sample length $r$, score bound $C$ and $\varepsilon>0$. There is a list length threshold $m_0$ independent of the input alphabet and coupling of the active inputs. Take $m\ge m_0$. The joint draw may identify any indices between the labs as long as the active inputs on each side separately are uniform iid. Fill other positions independently. If all pairs of one-group stochastic kernels with independent answer draws given the inputs have mean score at most $B$, then **every** pair of deterministic full-list tables has mean at most $B+2\varepsilon$. This also bounds any mixture by linearity. The general infinite-kernel theorem is on paper.

Here is the proof used in Lean. Treat the entire random list of inputs and its deterministic answers as the latent variable. Given this variable a sample with replacement is iid from the empirical distribution. Reveal a random prefix of those records and predict the next answer given its input.

* [Predict](Solution/Matching/Predict.lean) measures progress by the expected sum of squared conditional answer probabilities. The mean squared change in the predictor is exactly the growth of this quantity, which stays in $[0,1]$. Some block of $r$ steps therefore has small total change. [Prefix](Solution/Matching/Prefix.lean) replaces the conditional laws one step at a time, using this bound and the change in the input law.
* For a prefix of length $j$, [Empirical](Solution/Matching/Empirical.lean) bounds the expected input $\ell_1$ error by $d^j(2j/m+1/\sqrt m)$ where $d$ is the number of answers. Test the empirical frequencies with signs chosen from the exposed records. First sum the absolute errors over all $d^j$ possibilities for the answer prefix. With those answers fixed, the test depends on only the exposed inputs. [Uniform](Solution/Matching/Uniform.lean) resamples these positions to make the test independent, paying $2j/m$. The variance of the independent empirical average gives the rest. Choose the number of blocks before $m$, so even the factor $d^j$ is harmless.
* [Plant](Solution/Matching/Plant.lean) swaps the designated positions with fresh inputs. On distinct positions this is an involution of the joint uniform space. Its error in mean score on the remaining lists is at most $2Cr^2/m$. Finally [Coupling](Solution/Matching/Coupling.lean) conditions the full score on one lab's active inputs. The other table is included inside this test. Apply the one-sided bound, then repeat on the other side.
