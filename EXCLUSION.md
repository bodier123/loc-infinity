# A Bell violation from one-sided exclusions

**Lean result.** [Program.blocks](Solution/Blocked.lean) shows that some finite power fails the full local-table test below. [Program.nonlocal](Solution/ExclusionBell.lean) proves the corresponding negation of `localPowersOn` for a QuantumLib state. The two laboratories can have different dimensions. The proof allows a different law on tables for every number of copies and every pair of menus. The result applies even if the available sets of vectors are arbitrarily ill-conditioned.

## Criterion

Let $\rho$ be a density matrix on $H\otimes K$ and let $\rho_B$ be its reduced state on $K$. Fix finite nonempty sets $Y,Z$. For each question $y\in Y$ let $Q_y$ be an orthogonal projection on $K$. Specify vector sets $X_{yz}\subseteq\operatorname{ran}Q_y$ such that $\bigcup_z X_{yz}$ spans $\operatorname{ran}Q_y$. Write

$$
q_y=\operatorname{Tr}(\rho_B(I-Q_y)).
$$

Call $y$ **available** for $v\ne0$ in $H$ if for every $z\in Z$ there exists $u$ satisfying both

$$
\langle v,u\rangle\ne0,\qquad
\rho(u\otimes x)=0\quad\text{for every } x\in X_{yz}.
$$

The vector $u$ can depend on all three of $v,y,z$. Suppose some integer $r$ satisfies

$$
\sum_y q_y < r \le \min_{v\ne0} |\{y\mid y\text{ is available for }v\}|.
\tag{1}
$$

**Then some positive tensor power of $\rho$ violates a Bell inequality.** There are finite menus of joint POVMs, with every outcome retained, whose probabilities have no common distribution on pairs of deterministic answer tables. The probabilities at the end of the proof give a finite inequality explicitly.

The case $r=1$ with each $X_{yz}$ a singleton has exactly the strict gap in [Correia and Faisal, Lemma 7](https://arxiv.org/html/2612.27195v1#S4). Their conclusion there is entanglement. Here we get many-copy Bell nonlocality. Repeating programs permits integer weights in (1). The special case $q_y=0$ for all $y$ includes the product-kernel criterion of [Huff](https://hexagonmath.org/abs/2612.02235v1). Indeed, given a finite list of forbidden product vectors with no nonzero product vector orthogonal to the whole list, each $v\ne0$ picks out a spanning set on Bob's side, using the forbidden vectors whose first factor is not orthogonal to $v$. Take the distinct such sets as programs, repeating vectors as needed to give them equal lengths.

The conversion of signed resolutions into POVMs builds on the proof of Huff's criterion in [Kuprel, §9.4](https://github.com/Kuprel/oqm-n12/blob/ab96b8b7c286f709bd407e6b0fcf12d43830f0ee/N12.tex). Two additional ingredients address positive $q_y$. We select a short list of words that handles adaptive choices on Alice's side. We then use an asymmetric game that charges failures only on Bob's side.

## 1. Selecting the questions

Use $k$ copies per block. Write $m=|Y|$ and $s=|Z|$. There are functions $g_y,h_y$ on $\{0,1\}$ with values at least $1/2$ and a common $0\le\theta<1$ with the following properties.

* If $b\le a$, then $g_y(a)h_y(b)\ge1$.
* $q_y g_y(1)+(1-q_y)g_y(0)\le\theta$.
* For $|S|\ge r$, the mean of $h_y(1_{y\in S})$ for uniform $y$ is at most $\theta$.

For [the construction](Solution/Tilt.lean), choose $0<\gamma\le1$ with $3m\gamma\le r-\sum_y q_y$. Set $d=\gamma/8$ and $\theta=1-d\gamma$. With $a'=a-q_y-\gamma$, use
$$
g_y(a)=1+d a',\qquad h_y(a)=1-d a'+8d^2.
$$
Indeed $-2\le a'\le1$, and $g_y(a)h_y(a)=1+d^2(8g_y(a)-(a')^2)\ge1$. Increasing the first argument preserves this bound. The two mean estimates follow by substitution.

Bob's question in a block is a word $w\in Y^k$. At each position $i$ take the two projections $Q_{w_i}$ and $I-Q_{w_i}$. A mask $F$ lists the missed positions. Keep the masks satisfying
$$
\prod_i g_{w_i}(1_{i\in F}) < 1 .
\tag{2}
$$
The sum $P_w$ of their mutually orthogonal product projections is a projection. The product in (2) has expectation at most $\theta^k$, so the total discarded probability is at most $\theta^k$ for every word. See [Masks](Solution/Masks.lean).

A history consists of at most three triples $(i,w_i,z)$. Pad with empty entries to obtain $D=(1+kms)^3$ potential histories. A rule specifies, at each history and each site $i$, a set $S_i\subseteq Y$ of size at least $r$. There are at most $2^{mkD}$ such rules. For a fixed rule and history, a uniform independent word satisfies
$$
\mathbb E\prod_i h_{w_i}(1_{w_i\in S_i})\le\theta^k .
$$
Choose $k>0$ large enough that $128D\theta^k<1$ and $L\theta^k<1$, where $L=mkD+1$. With probability greater than $1/2$ a uniform word gives a product less than $1/64$ at **every** history of the fixed rule. For $L$ independent words the chance of missing any rule is at most $2^{mkD}2^{-L}<1$. Hence fix a list of $L$ words, one of which works at all histories of each rule. See [Sampling](Solution/Sampling.lean) and [Coverage](Solution/Coverage.lean).

For that word and any kept mask, more than three sites satisfy both $i\notin F$ and $w_i\in S_i$. Otherwise multiplying the two products would give at least $(1/4)^3$, since all other factors contribute at least one. The actual product is less than $1/64$. This is why the rule can keep up with replies that depend on the **whole** word.

## 2. Signed resolutions in one block

Bob's label is $(F,a,b)$ with $a,b\in Z^k$. For a kept mask, take the span of the product vectors using $X_{w_i,a_i}$ at **all** successful positions or using $X_{w_i,b_i}$ at **all** successful positions. At missed positions allow arbitrary factors from the range of $I-Q_{w_i}$. For a discarded mask take the zero space.

The projection $P_w$ belongs to the complex span of rank-one positive operators supported on these labeled spaces. In fact each mask projection is a sum of outer products of its columns with themselves. The columns lie in the span of the indicated elementary product vectors as the strings vary. For every ordered pair of elementary vectors in this mask some label contains both. Polarization gives their dyad from the four rank-one matrices built from $u,v,u+v,u+iv$. Taking Hermitian parts produces a signed resolution. See [Products](Solution/Products.lean), [Dyads](Solution/Dyads.lean) and [Bob](Solution/Bob.lean).

Alice's allowed space for that word and kept label is the span of the product vectors with a factor excluding the first string at some successful position and a factor excluding the second string at some successful position. For a discarded label allow the whole space. Every allowed product between these labs has zero probability. For elementary vectors at least one site forces a zero factor. Positivity of the density matrix puts their products in the kernel, and linearity then gives the claim on the spans.

Assign one label per list entry, arbitrarily. **Alice's identity has a signed resolution over the resulting spaces.** To see this, let $\ell$ be any complex linear functional on Alice's matrices with $\ell(I)\ne0$. Start with product vectors $u,v$ such that $\ell(uv^*)\ne0$, using a diagonal entry in a product basis. Freezing every factor except one in $u$ leaves a nonzero linear functional of that factor. Conjugate the result when varying a factor of $v$. By (1) at least $r$ questions allow us, whatever the individual reply $z$, to replace this factor with an excluding vector while keeping the matrix element nonzero.

Fix these choices at each possible history of the first three updates. This gives a rule, so the fixed list has a word that works throughout. If its assigned mask was discarded we are done. Otherwise carry out four updates, two in $u$ for the two strings and two in $v$ for the two strings. Use fresh sites within each vector. At every step the previous section guarantees a site, and the update can use the actual reply from the string. Now $u,v$ are in the same allowed space with $\ell(uv^*)\ne0$. Polarization rules out any separating functional that vanishes on all allowed rank-one effects. See [Four](Solution/Four.lean) and [Alice](Solution/Alice.lean).

## 3. Positive measurements from the signed resolutions

Write a signed resolution of a projection $P$ as $\sum_j(U_j-V_j)=P$ with $U_j,V_j$ positive and supported on $P$ and in the allowed space for label $j$. Choose an integer $R\ge2$ such that $\sum_j U_j\le RP$, uniformly over the finitely many questions in that lab. Set
$$
C=\frac{\sum_j V_j}{R-1},\qquad D=P-C .
$$
Both are positive. The low effects $V_j/(R-1)$ sum to $C$ and the high effects $U_j/R$ sum to $C+D/R$. See [Signed](Solution/Signed.lean).

On $s'\ge R$ designated blocks, the product of their projections can be split into positive effects, each of which designates one block and carries a valid label there. Expand $\bigotimes_i(C_i+D_i)$. For any term with at least two $C$ factors split one of them with its low effects. To each singleton term add $1/s'$ of the all-$D$ term, giving $C_i+D_i/s'$ at the designated factor. This is a convex combination of the low and high sums. See [Resolution](Solution/Resolution.lean) and [Select](Solution/Select.lean).

## 4. A finite Bell test

Use $R_A$ rows and $n$ columns of blocks, with the two labs' respective thresholds $R_A,R_B$. Alice receives a column and an assignment of labels to the $L$ list entries for each row. She outputs a row and a list index, thereby specifying a block and a label. Her projections are all identities, so the previous splitting gives a POVM. Bob receives one row and a list index for every column of that row. He outputs a column and a label, or a recorded failure.

Bob expands the row into projections $P_w$ and their complements. He uses the splitting on every pattern with at least $R_B$ successes. For fewer successes he reports failure. If $0<z\le1$, the probability of failure is at most
$$
z^{-R_B}(z+\theta^k)^n .
$$
Indeed, on the failure event $z^{\#\mathrm{successes}}\ge z^{R_B}$, and the mean of this random variable factors. A collision means both sides selected the same block, index and label. All collision probabilities vanish by the zero property in §2, including after summing the product effects. See [Drop](Solution/Drop.lean) and [Exclusion](Solution/Exclusion.lean).

For a deterministic classical strategy, mark every combination of block, index and label Alice can ever return. Some row has the property that in every column there is an index with **all** labels marked. Otherwise in each row take a bad column and assign to every index a missing label. Asking Alice this question makes her reply impossible. Give Bob the good row and its indices. He must either fail or give a marked reply. In the latter case some Alice question produces a collision. This argument charges arbitrary complete tables, including strategies that use all components of a question jointly.

Thus the sum of the failure probabilities over Bob's questions, plus the sum of the collision probabilities over all question pairs, is at least one for every local behavior. The failure term may use any one fixed Alice question. There are $R_A L^n$ Bob questions. Choose $z$ with $L(z+\theta^k)<1$, then choose $n$ so that
$$
R_A z^{-R_B}\big[L(z+\theta^k)\big]^n<1.
$$
Quantum play violates the inequality. [Choices](Solution/Choices.lean) proves the classical bound in the zero-collision case used here. [Blocked](Solution/Blocked.lean) flattens all the registers into one ordinary word in each lab. No estimate on $R_A$ or $R_B$ was needed.


## Application to long chains of PPT channels

**Paper consequence using an external construction.** For every $k\ge1$ there is a single PPT channel $\Phi$ such that the normalized Choi state of $\Phi^k$ is many-copy Bell nonlocal, whereas $\Phi^{k+1}$ is entanglement breaking. The channel can be chosen with positive definite Choi matrix and positive definite partial transpose. The Lean theorem supplies the exclusion implication. This section uses [Correia and Faisal, Lemma 10, v1](https://arxiv.org/html/2612.27195v1#Sx1) and additional arguments on channels.

First consider maps that need only be completely positive. For the given $k$, Lemma 10 supplies dimensions and cardinalities $m,s$, all independent of $\epsilon>0$, and for every $\epsilon$ a chain $\Theta_1,\ldots,\Theta_k$ of PPT maps. The normalized Choi state of their nonzero composition $G$ has $m$ programs of $s$ vectors each satisfying the availability condition with $r=1$ and $q_y\le\epsilon$. Thus (1) applies as soon as $m\epsilon<1$.

To get trace preservation, let $d$ be the input dimension and let $\mathcal U$ be the finite group of signed permutation matrices on this space. Choose $\epsilon$ even smaller, with $m^{|\mathcal U|}\epsilon<1$. Write $a=\operatorname{Tr}J_G>0$ for the trace of the unnormalized Choi matrix. Replace the first map by
$$
\Xi_1(A)=\frac{d}{|\mathcal U|a}\bigoplus_{U\in\mathcal U}
   \Theta_1(UAU^*).
$$
Subsequent maps $\Xi_i$ discard the off-diagonal blocks and apply $\Theta_i$ on every diagonal block, keeping the flag $U$. These are PPT maps. The composite is trace preserving since the average of $UAU^*$ is $\operatorname{Tr}(A)I/d$.

Its normalized Choi state is a uniform direct sum on Bob's side of copies of the original normalized Choi state, conjugated on Alice's side by $U^T$. Take every tuple of one program per flag. A tuple's projection is the direct sum of those projections. Its vector list contains each selected vector embedded in its own flag block. The missed probability is at most $\epsilon$. For any nonzero $v$ pick a program available for $Uv$ separately in each flag. The corresponding tuple works for $v$ since a certifying $u$ in the original test becomes $U^T u$. This proves (1) with at most $m^{|\mathcal U|}$ programs. In particular there is no conditioning on Bob's private flag in this argument.

To normalize the intermediate maps, put $B_k=I$ and $B_{i-1}=\Xi_i^*(B_i)$, so $B_0=I$. Restrict the intermediate spaces to $\operatorname{supp}B_i$, with inverses below taken on the supports. The maps
$$
\Phi_i(A)=B_i^{1/2}\,\Xi_i(B_{i-1}^{-1/2} A B_{i-1}^{-1/2})\, B_i^{1/2}
$$
are trace preserving by the adjoint relation, and still PPT by local conjugation of their Choi matrices. They have the same composite. Indeed, for every Kraus operator $V$ of $\Xi_i$, the operator $B_i^{1/2}V$ vanishes on $\ker B_{i-1}$, since $B_{i-1}$ is the sum of the positive matrices $V^*B_i V$. Thus each support projection inserted when multiplying the new Kraus operators can be removed.

Finally use the direct sum of these $k+1$ spaces. Pinch into the summands, apply $\Phi_i$ from stage $i-1$ to $i$, and send the last summand to a fixed state in the first with the same trace. This gives a single PPT channel $\Phi$. Every path of $k+1$ steps passes through the reset, so that power is entanglement breaking. In the normalized Choi state after $k$ steps, Alice's input stage and Bob's output stage are perfectly related by a cyclic shift. The input stage zero occurs with positive probability, and its block gives the preceding nonlocal example.

For clarity, append the local stage strings to the outcomes for **every** question of the finite violating experiment, using arbitrary complete measurements in the other blocks. In any deterministic strategy of positive weight, the stage strings must be related by that shift for every question pair, hence must be fixed across both menus. Restricting such a hypothetical classical law to the positive-weight all-zero input string would give a classical law for the violating experiment. Thus the full flagged experiment is nonlocal with every outcome included.

One may now replace $\Phi$ by $(1-\delta)\Phi+\delta\mathcal D$ with the completely depolarizing channel $\mathcal D$ and sufficiently small $\delta>0$. The fixed finite violating experiment persists by continuity and closedness of the local polytope. The $(k+1)$st power is still entanglement breaking since every word containing $\mathcal D$ is entanglement breaking. Every positive power has strictly positive Choi matrix and strictly positive partial transpose by the term with depolarization in the last step.

This constructs some bad examples at each depth. It gives no test for arbitrary full-rank states and no verdict for every channel of a given depth.
