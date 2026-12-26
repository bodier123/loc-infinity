# Trying to construct the joint response at $t=21/100$

**Paper analysis.** An exact response for arbitrary joint measurements at this strength remains open. I use the [moment formulation](HONEST.md#what-is-being-optimized). Alice sees her whole POVM. The labels are uniform independent $z_i\in S^4$. For a product of Bob states $Q_{z_i}=(I+z_i\cdot\Gamma)/4$ it suffices to reproduce the moments against all spin words, including the identity at any subset of sites.

## How far a matrix estimate would go

The [filter bound](FILTERS.md) suggested keeping a matrix for a remaining site. There is more room at the last site than the polynomial response gave. The optimal single-site constant is $r=3/8$. Here is a direct proof for arbitrary many outcomes.

For any $p_a\ge0$ summing to one and vectors $v_a$ in the unit ball with $\sum p_a v_a=0$, there exist probabilities $q_a(z)$ summing to one with
$$
\mathbb E q_a=p_a,\qquad \mathbb E z q_a=r p_a v_a .
$$
By separation it suffices that for all scalar and vector coefficients $c_a,b_a$,
$$
\mathbb E\max_a(c_a+b_a\cdot z)\ \ge\
\min_x\max_a(c_a+r\|b_a-x\|).
\tag{1}
$$
The right hand side dominates $\sum p_a(c_a+r b_a\cdot v_a)$ by subtracting $x$. Let $x$ be a minimizer, which exists by coercivity. Write $L$ for the minimum. If any active $b_a=x$, its constant term is $L$ so (1) holds. Otherwise the active unit vectors $u_a=(b_a-x)/\|b_a-x\|$ contain zero in their convex hull. A direction strictly positive on all of them would decrease the maximum. Duplicate directions among active terms can be dropped.

Partition the sphere into the Voronoi cells on which $u_a\cdot z$ is maximal. Each cell lies in the hemisphere centered at $u_a$. On each meridian starting at $u_a$ the cell is an initial interval of that hemisphere, since each constraint $(u_a-u_b)\cdot z\ge0$ has this property. Thus the cell average of $u_a\cdot z$ is at least the hemisphere average, using the same radial measure $\sin^3\theta\,d\theta$ along each meridian and the decreasing function $\cos\theta$. The hemisphere average is $3/8$. On this cell
$$
c_a+(b_a-x)\cdot z=L+\|b_a-x\|(u_a\cdot z-r)
$$
has average at least $L$. The common shift $x\cdot z$ has mean zero. This proves (1), with sharpness from the two opposite vectors and equiprobable answers.

## Finishing the last site

Suppose $n-1$ sites have been assigned labels $y$ and one site is left. For a whole POVM $M_a$ on this site and the other registers, consider Hermitian matrices $V_a(y)$ with the following moments for all words $x$ on the other sites.
$$
\mathbb E y^x V_a(y)=4^{-n} t^{k(x)}
 \operatorname{Tr}_{\rm others}\big(M_a(I\otimes\Gamma_x)\big).
$$
Only the traces and the five spin coefficients of these identities are needed. Write $p_a=\operatorname{Tr}V_a$ and $b_a=\operatorname{Tr}(\Gamma V_a)$. The pointwise conditions
$$
\sum_a p_a=1,\qquad \sum_a b_a=0,\qquad
\|V_a\|_{\rm HS}\le p_a
\tag{2}
$$
suffice. Indeed the six orthogonal matrices $I,\Gamma_1,\ldots,\Gamma_5$ have Hilbert–Schmidt norm two. Bessel gives $p_a^2+\|b_a\|^2\le4p_a^2$. Therefore
$$
t\|b_a\|\le (21/100)\sqrt3\, p_a < (3/8)p_a \qquad(p_a>0).
$$
Use (1) with $v_a=t b_a/(r p_a)$ and drop zero masses. The response has conditional mean $p_a$ and conditional first moment $t b_a$. Multiplying by $y^x$ and integrating gives every required moment. Positivity of the matrices is unnecessary. In fact any $\|b_a\|\le(25/14)p_a$ works, since $r/t=25/14$.

For continuous labels the choice can be made measurably. For instance, use probabilities on $S^4$ times the finite answer set with fixed first marginal. This space is compact metrizable, and its continuous moment map admits a Borel section on its image. To obtain one, start with the whole space, cover each compact set by finitely many compact subsets of half its diameter, and choose the first whose moment image contains the target. The nested sets shrink to one point. Disintegrating the resulting joint law gives the row.

## What fails to iterate

The filtered proof with a list of instruments gives a bound on a **sum** of Hilbert–Schmidt norms. Condition (2) uses the trace of each individual matrix and requires the five first coefficients to cancel at every label. Averaging these cancellations would be insufficient.

Even requiring only the Hilbert–Schmidt version of positivity on an arbitrary untouched auxiliary space runs into the [product-effect obstruction](SPIN.md#why-a-physical-residual-measurement-can-fail-even-for-product-effects). For an outcome whose mean matrix $X$ is rank one, $\|X\|_{\rm HS}=\operatorname{Tr}X$. Thus equality holds throughout
$$
\|\mathbb E V\|_{\rm HS}\le\mathbb E\|V\|_{\rm HS}\le\mathbb E\operatorname{Tr}V.
$$
Equality in the first inequality forces $V$ to be a nonnegative scalar multiple of $X$ almost everywhere. The linear relations in that example then give the same contradiction if the full auxiliary identity must be preserved. This argument uses an arbitrarily large auxiliary space and all its matrix entries. It leaves open the five projected cancellation conditions at the last site.

## One auxiliary qubit would suffice

**Paper.** There is a useful saving from choosing the last label *inside* a random three-dimensional subspace. The auxiliary space drops to a single qubit, and the decoder can lose $30\%$ of its polarization.

Set $q=7/10$ and let $\Delta_q(X)=qX+(1-q)(\operatorname{Tr} X)I_2/2$. The intermediate task at length $m$ is the following. Given a whole POVM $D_a$ on a qubit and $m$ ququarts, seek a qubit POVM $U_a(y)$ for each tuple of independent sphere labels $y$, such that
$$
\mathbb E y^x U_a(y)=
 \Delta_q\left(4^{-m}\operatorname{Tr}_{\rm registers}
       [D_a(I\otimes\Gamma_x)]\right)t^{k(x)}. \tag{3}
$$
The qubit is an auxiliary system inside Alice's lab. The task does not assume an arbitrary untouched quantum memory.

If (3) can be solved on $m$ registers then the original scalar response exists for every measurement on $m+1$ registers at $t=21/100$. To see this, choose an oriented triple of orthonormal vectors $e_j$ uniformly in $\mathbb R^5$, and write $P$ for the projection onto their span. The three associated spin matrices preserve each of the two spectator sectors defined by the omitted pair. In either sector they are an orthonormal Pauli frame for the normalized trace on a qubit. Indeed they are traceless anticommuting Hermitian involutions there. The two frames may have opposite orientation. This makes no difference to the ball of expectations.

Choose one of the sectors uniformly and compress the entire input POVM to it. Apply (3) to this qubit and the other $m$ registers. At each $y$ put $p_a=\operatorname{Tr}U_a/2$ and $b_{aj}=\operatorname{Tr}(U_a\sigma_j)/2$ in the selected Pauli frame. Positivity gives $\|b_a\|\le p_a$, and normalization gives $\sum p_a=1,\ \sum b_a=0$. Use the Voronoi construction (1) on the unit sphere in **three** dimensions, with the vectors $b_a/p_a$. The proof there applies with meridian density $\sin\theta$ and hemisphere mean $1/2$. It produces an answer with mean $p_a$ and first moment $b_a/2$ on $S^2$.

Map that sphere into the chosen triple, so the new label is $z=\sum_j u_j e_j$ for uniform $u\in S^2$. Its unconditional law is uniform on $S^4$ and independent of $y$. Let $B$ be the five-vector of normalized traces of the original effect against $\Gamma_i\otimes\Gamma_x$. Averaging the two sectors restores the normalized trace because the three active generators are block diagonal in them. With the triple still fixed, the required moment in the last variable is now
$$
\mathbb E[y^x z\,1_{\rm answer=a}\mid (e_j)]=\tfrac12 q\, t^{k(x)} P B.
$$
The constant moment is unchanged. The average projection is $3I_5/5$. Thus the last strength is exactly $3q/10=21/100$. Condition on the final label tuple to get the row. Measurable choices in (3) as a function of the compressed POVM can be made by the same compact selection argument as above, using tuples of positive matrix measures summing to the fixed scalar prior times $I_2$.

## An explicit correction with the qubit present

One step of (3) works with room to spare. This construction combines a linear readout of the traceless part with a nonlinear correction to the scalar mass. Here $m=1$. Put
$$
V_a(z)=\tfrac14 \operatorname{Tr}_{\rm register}
 [D_a(I_2\otimes(I_4+5t z\cdot\Gamma))],\qquad X_a=\mathbb E V_a .
$$
Write $V_a=p_a I_2+b_a\cdot\sigma,\ w_a=\operatorname{Tr}X_a/2$. The $p_a$ may have signs. We have $\sum p_a=1,\ \sum b_a=0$ and $V_a\ge-\delta X_a$ for $\delta=5t-1=1/20$ by testing on each qubit vector. Since $0\le X_a\le2w_a I_2$,
$$
\|b_a\|\le p_a+2\delta w_a.
$$
Let $v_a$ be the ordinary spin expectation of the register in $D_a/\operatorname{Tr}D_a$, zero for a null effect. Thus $p_a=w_a(1+5t v_a\cdot z)$, with $\|v_a\|\le1,\ \sum w_a v_a=0$. Define
$$
\beta=1-q(1+2\delta)=23/100,\qquad
t'=\frac{(1-q)t}{\beta}=\frac{63}{230}<\frac38 .
$$
Use (1) on $S^4$ to get a stochastic row $r_a(z)$ with mass $w_a$ and first moment $t'w_av_a$. Take
$$
U_a(z)=\big(q(p_a+2\delta w_a)+\beta r_a\big)I_2+q b_a\cdot\sigma.
$$
The displayed bound on $\|b_a\|$ gives positivity pointwise. The totals give the identity, the scalar mass is $w_a$, and its first moment is $(qt+\beta t')w_a v_a=tw_av_a$. The traceless part has exactly the prescribed attenuation. Thus (3) holds. In a second application directly to the same qubit, the two depolarizations would multiply. The last-site calculation needs a fixed $q$ as $m$ grows.

## Why a fixed qubit update cannot keep the gain

Here is a limit on iterating this intermediate construction using only its moment guarantee. The new qubit row is allowed to depend nonlinearly on the whole old qubit POVM. Assume the *mean* and the five *first moments* of each new effect are fixed linear functions of the corresponding old effect. This is an extra assumption. It is what allows the update to use (3) alone without knowing how the old row varies with $y$.

More precisely, work in the state picture for the adjoints of these six linear maps. In branch $e$ let the mean map $L_e$ from qubit to qubit be completely positive and let the five moment maps be Hermiticity preserving $L_{ej}$. Let $R_e$ be an arbitrary completely positive map from the old qubit to the qubit and one new register, used for compressing measurements by its adjoint. Allow finite sums of branches. A positive update of each row requires for every unit vector $u\in\mathbb R^5$
$$
L_e\pm\sum_j u_j L_{ej}\quad\text{positive}. \tag{4}
$$
Indeed $1\pm u\cdot z\ge0$ pointwise, and one can include any effect with its complement. Only ordinary positivity of the indicated sums is used. To keep the same $q$ and add a site at strength $t$, the desired identities for arbitrary inputs $X$ are
$$
\begin{aligned}
\sum_e R_e\Delta_q L_e(X)&=\Delta_q(X)\otimes I_4/4,\\
\sum_e R_e\Delta_q L_{ej}(X)&=\Delta_q(X)\otimes t\Gamma_j/4.
\end{aligned} \tag{5}
$$
In particular these are the requirements for a fixed update valid on all test effects. The maps apply from right to left.

**Claim.** If $1/3<q<1$ then (4) and (5) force $5t\le1$.

Here is a direct fidelity calculation. The normalized Choi matrix of $\Delta_q$ is $D=q\Phi+(1-q)I_4/4$, with $\Phi$ the normalized maximally entangled qubit projector. For two $2\times2$ matrices $A,B$ set $D'=(A\otimes B)D(A\otimes B)^*$, $p=\operatorname{Tr}D'$ and $d=|\det A\det B|$. Then
$$
\operatorname{Tr}(\Phi D')-\tfrac12 p
\ \le\ \tfrac{3q-1}{4}d \ \le\ \tfrac{3q-1}{4}p. \tag{6}
$$
For the second inequality the pure part has mass $\|AB^T\|_{\rm HS}^2/2\ge d$, and the mixed part has mass $\|A\|_{\rm HS}^2\|B\|_{\rm HS}^2/4\ge d$, by the arithmetic and geometric means of squared singular values. For the first, partially transpose the second qubit. The left hand side becomes $-\langle v,D^{T_2}v\rangle$, where $v=(A^*\otimes B^T)\psi_-$ and $\psi_-$ is the normalized antisymmetric vector. Since $D^{T_2}=(1+q)I/4-q|\psi_-\rangle\langle\psi_-|$, this is
$$
q|\langle\psi_-,v\rangle|^2-(1+q)\|v\|^2/4.
$$
The coefficient matrix of $v$ has determinant of modulus $d/2$, so $\|v\|^2\ge d$ and the squared overlap with any maximally entangled vector is at most $(\|v\|^2+d)/2$ by its two singular values. This proves (6). For a nonzero term equality throughout forces both $A,B$ proportional to unitaries from the mixed mass. The pure part must then preserve $\Phi$, so $B$ is proportional to $\overline A$.

In the first equation of (5), trace out the register and take normalized Choi matrices. Each pair of Kraus operators gives exactly such a term $D'$, with $A$ the transpose of a Kraus operator of $L_e$ and $B$ an output slice of a Kraus operator of $R_e$. These terms sum to $D$, which attains equality in (6). Every nonzero pair must attain equality. Discard zero branches, which contribute nothing by (4). For a fixed nonzero $B$, all the $A$ in its branch must therefore be proportional to the same unitary. Thus $L_e$ is a positive scalar times a unitary conjugation.

By (4), each $L_{ej}$ now acts on every rank-one projector proportionally to $L_e$. Conjugate back and divide out the scalar. A linear map taking every rank-one projector to a multiple of itself is scalar. For example, summing the values on opposite Bloch directions shows the value at $I$ belongs to every diagonal algebra and hence is scalar. Comparing in each basis fixes the same multiplier on both projections. We get $L_{ej}=m_{ej}L_e$, with $\|m_e\|\le1$ by (4).

Evaluate (5) at $I_2/2$, trace out the qubit and write $S_e\ge0$ for the branch outputs on the register. Then $\sum_e S_e=I_4/4$, $\sum_e m_{ej}S_e=t\Gamma_j/4$. Pair with $\Gamma_j$ and sum. This gives
$$
5t=\sum_e\operatorname{Tr}((m_e\cdot\Gamma)S_e)\le \sum_e\operatorname{Tr} S_e=1.
$$
The fixed update fails at $21/100$. This proof uses the equality of the old and new qubit visibilities. It does not prohibit building all the qubit rows at once for the given measurement, letting the six moment maps depend on that measurement, or using correlations beyond the six moments.

## Allowing more memory in such an update

There is a dimension bound that removes the complete positivity assumption on the mean in this last argument. It also applies if the memory changes at each step. It uses the [signed variation theorem](RESEARCH.md#an-obstruction-even-if-both-hidden-operators-have-signs).

For an entangled state take the finite pair of probe POVMs, legal subspaces $E,F$, outcome matrix $P$ and constant $b>1$ from that theorem. Suppose
$$
P^{\otimes n}=\sum_e T_e
$$
where each $T_e$ is entrywise nonnegative and obeys the linear relations on both sides in each separate coordinate. No independence across coordinates in a branch is assumed. Write $p_e$ for the total mass in branch $e$. Then
$$
\sum_e p_e\,\operatorname{rank}_{\mathbb R} T_e\ \ge\ b^n. \tag{6a}
$$
Indeed for one branch of rank $r>0$, choose a basis $v_i$ for the column span with $\|v_i\|_1=1$ and coordinate functionals of dual norm one. To see existence, maximize the absolute determinant in any reference coordinates over $r$ vectors in the closed unit ball. The maximum is positive. Replacing one column shows the corresponding coordinate functional has norm at most one, and its value on that column gives equality. Apply the functionals to each column of $T_e$ to get row vectors $w_i$. They belong to the row span by extending each functional linearly to the ambient space. Each $\|w_i\|_1\le p_e$ by nonnegativity. Thus $T_e=\sum_i v_i w_i^T$ has a signed representation with both sets of slice relations and cost at most $r p_e$. Summing these representations and applying the variation lower bound proves (6a).

For the spin task the probes may be restricted to spin effects. Take a finite sign- and permutation-symmetric set of unit vectors $u$ with $\max_u u\cdot v\ge c\|v\|$ and $c>1/\sqrt{5t}$. Compactness gives such a net. In each lab use the effects $(I+u\cdot\Gamma)/m$ where $m$ is the net size. A legal probability vector is $(1+u\cdot v)/m$ with $\|v\|\le1/c$. The estimator $5u$ has expectation $v$ since the second moment of the uniform net is $I/5$. The dot product of the two estimators has expected value $5t$ on the target and at most $1/c^2$ on legal products. This gives the strict separation used by the variation proof.

In particular consider fixed updates of the form (5), with general matrix dimensions, even allowing different linear maps at every step and positive mean maps. Assume (4), completely positive $R_e$, and a positive final memory map. Start with a fixed input density giving a trace-one output under the initial memory map. After composing the identities for all $n$ sites, test both sides with the spin probes. For fixed branch history the Bob probe at each step replaces $L_e$ by the positive map
$$
(L_e+\textstyle\sum_j u_j L_{ej})/m.
$$
The product of these maps on the input is positive. It passes through the final memory and the maps $R_e$ in reverse order. Testing their output with Alice's probes gives nonnegative entries with all the required slice relations. The history's table factors linearly through the real space of Hermitian matrices at the intermediate cut after the last $L_e$, of dimension $d_e^2$ for a memory of size $d_e$. Thus $\sum p_e d_e^2\ge b^n$. A bounded or even uniformly subexponential memory cannot suffice in that scheme. This proof needs the probe relations within each history. A general response chosen for the actual menu can violate them in every hidden draw.

## How much of the four-dimensional space must survive

**Paper.** I tried revealing some coordinates of the label, compressing the remaining measurement to qubits and solving the problem on the qubits all at once. There is a general obstruction. It applies even to compressions of rank **three** with arbitrary joint measurement rules after compression.

Here is the precise bound. A branch has a finite-dimensional intermediate space $H$, labels $\omega$, and a vector $v(\omega)\in\mathbb R^5$ of length at most one, the label that will go to Bob. Let $L$ be linear on the real span of $1,v_1,\ldots,v_5$, Hermitian valued and unital. The hypothesis on the intermediate problem is only that for all $N$, $L^{\otimes N}$ takes every pointwise nonnegative function in the tensor span to a positive matrix. Any exact rule for arbitrary joint measurements on $H^{\otimes N}$ suffices. Indeed a negative eigenvalue would give a contradiction by measuring its projector and scoring that answer by the nonnegative function. The rule can depend on the entire measurement and the length. Neither the prior on labels nor any symmetry of the branch is needed for the bound.

Write $D_i=L(v_i)$. For every matrix $K:H\to\mathbb C^4$ we have
$$
\sum_i\operatorname{Tr}(\Gamma_i K D_i K^*)\le
\begin{cases}
\operatorname{Tr}(KK^*) & \operatorname{rank}K\le 3,\\[2mm]
\dfrac{5}{1+2\sqrt2}\operatorname{Tr}(KK^*) & \text{always}.
\end{cases} \tag{7}
$$
Thus suppose a model first uses compressions $M_a\mapsto K_e^* M_a K_e$ of Alice's measurement, then intermediate responses as above. The branch can use its own space and its own $L_e$. Absorb weights in $K_e$. Even allowing a general sum of such contributions, the single-site identities
$$
\sum_e K_e K_e^*=I_4,\qquad
\sum_e K_e D_{ei}K_e^*=t\Gamma_i
$$
force $t\le1/5$ if the compressions all have rank at most three. At $t=21/100$ the total weight $\sum_{\operatorname{rank}K_e=4}\operatorname{Tr}(K_e K_e^*)/4$ must be at least
$$
\frac{1/20}{5/(1+2\sqrt2)-1}>0.16.
$$
This follows by multiplying the identities by the spin matrices and summing (7). Integrals of branches give the same conclusion. Non-unital constant moments can be absorbed into $K_e$ by a square root on the support. In that case the other moments vanish off the support by positivity of $1\pm v_i$ and the unitalized maps still have the required positivity on powers by congruence.

### Proof of (7)

Use the [complex sum of squares inequality](SQUARES.md#complex-coefficients-give-a-stronger-test) for $L$. Its amplification proof uses only the stated positivity on tensor powers and works on the present label space. In particular whenever $a,c\ge 0$ and $|b_1|^2+|b_2|^2\le ac$ in the pointwise sense, with the entries in the complexified function space, the following matrix is positive after applying $L$ to its entries.
$$
\begin{pmatrix}
 a&0&b_1\\
 0&a&b_2\\
 \overline{b_1}&\overline{b_2}&c
\end{pmatrix} \tag{8}
$$
Use the Schur complement, adding a positive constant to $a$ and taking a limit if necessary. This also works for $L'(f)=L(f)^T$ since transposing the whole output preserves positivity.

Consider
$$
W=I_4\otimes I_H-\sum_i\Gamma_i\otimes D_i^T .
$$
We claim that **every compression to a hyperplane on the first factor is positive**. Let $e$ be a unit normal to the hyperplane and put $u_i=e^*\Gamma_i e$. Then $\|u\|=1$ by the [ququart identity](FILTERS.md#why-filters-acting-on-separate-registers-have-a-floor), so $G=u\cdot\Gamma$ fixes $e$. The two eigenspaces of $G$ have dimension two. The hyperplane is the whole negative eigenspace together with one unit vector $e'$ from the positive eigenspace. With the negative space listed first, compress $I-v\cdot\Gamma$ to the hyperplane. It takes the form (8) with $a=1+u\cdot v,\ c=1-u\cdot v$. In fact $(v-(u\cdot v)u)\cdot\Gamma$ exchanges the two eigenspaces by anticommutation. Its action on $e'$ gives the off-diagonal column up to sign, with squared length $\|v\|^2-(u\cdot v)^2\le ac$. Applying $L'$ proves the claim. The vector with coordinates $K_{ij}$ in the product basis lies in such a hyperplane tensored with $H$ if $K$ has rank at most three. Its quadratic form against $W$ gives the first bound.

For arbitrary $K$, fix a unit $u$ and use both dimensions of the positive eigenspace. In these coordinates
$$
W=\begin{pmatrix} I_2\otimes A&B\\ B^*&I_2\otimes C\end{pmatrix},
\qquad A=I+(u\cdot D)^T,\quad C=I-(u\cdot D)^T.
$$
For each of the two block columns $B_j$ of $B$ the preceding hyperplane bound gives
$B_j^*(I_2\otimes(A+\delta I))^{-1} B_j\preceq C$ for every $\delta>0$. Using the squared norm bound for the sum of two vectors gives the same inequality for $B$ with right side $2I_2\otimes C$. Thus replacing $B$ by $B/\sqrt2$ and the opposite block by its adjoint makes $W$ positive, by the Schur complement and passage to the limit. In the original basis this leaves the longitudinal term in direction $u$ unchanged and multiplies the four transverse terms by $1/\sqrt2$. Average over the five coordinate choices of $u$ to obtain
$$
I_4\otimes I_H-\frac{1+2\sqrt2}{5}\sum_i\Gamma_i\otimes D_i^T\succeq 0 .
$$
Testing on the vector of entries of $K$ proves the second bound.

### Example of the loss

For independent sign labels divided by $\sqrt5$ the five desired unscaled sign moments have coefficient $\eta=\sqrt5\,t$. A natural shortcut first reads two signs with the four effects $(I+\eta(s_1\Gamma_1+s_2\Gamma_2))/4$ and uses the square roots of those effects as filters. Each transverse generator anticommutes with $s_1\Gamma_1+s_2\Gamma_2$. Summing its four conjugations by the square roots multiplies it by $\sqrt{1-2\eta^2}$. Keeping only the remaining triple and its spectator sectors would require a qubit rule with sign coefficient
$$
\frac{\eta}{\sqrt{1-2\eta^2}}=\sqrt{\frac{441}{1118}}=0.628\ldots .
$$
The ceiling for three signs on a qubit is $1/\sqrt3$. To see this apply the one-column version of (8) to $I-\sum_{j=1}^3 s_j\sigma_j^T/\sqrt3$, pointwise positive by the Pauli relations. If the signs are sent to $\lambda\sigma_j$ the expectation on a maximally entangled vector after substitution is $1-\sqrt3\,\lambda$. The ceiling is attained by the linear positive readout. The shortcut fails, even with an arbitrary joint rule on the remaining qubits.

The obstruction in (7) concerns a fixed compression followed by a rule valid for **every** intermediate POVM. The last-site qubit argument earlier in this note asks for one noisy auxiliary qubit alongside all the other ququarts. It does not compress every site. The result also leaves open a compression selected using the actual measurement, or one which only needs to work on the particular image of that measurement.

## How fast a whole-measurement rule must change

**Paper.** The [variation bound on one input](SPIN.md#cost-of-a-polynomial-or-smooth-dependence-on-one-input-effect) actually constrains a rule defined only on **rank-one POVMs**, even if it uses all the other answers in choosing each probability. One extra ququart suffices. There is no need for a polynomial extension to mixed effects. The following cost occurs near a fixed reference measurement, which can even be a product basis measurement with repeated, rescaled outcomes.

Use $n+1$ registers and set $D=4^{n+1}$. Take all $D^2$ tensor Paulis $U_j$ modulo scalar phases on Alice. For a unit vector $\psi$ the entire POVM is
$$
M_j(\psi)=D^{-1} U_j |\psi\rangle\langle\psi| U_j^* .
$$
Averaging the Pauli conjugations kills every nonidentity Pauli, so the sum is the identity. Take any exact response $p_j(\psi,z)$ under the product sphere prior for this POVM at $t=21/100$. Each Pauli conjugation flips signs on the spin generators. Denote the corresponding product of sign changes of the labels by $R_j$. Form the probability law $\mu_\psi$ by sampling $z$, answering $j$, changing the labels by $R_j$, and discarding the last label. For every spin word $x$ on the first $n$ sites,
$$
\int y^x\,d\mu_\psi(y)=t^{k(x)}\langle\psi,(\Gamma_x\otimes I)\psi\rangle .
$$
Indeed the sign from the label change cancels the sign in the moment of $M_j$ and each of the $D^2$ equal contributions carries the factor $D^{-2}$. Thus $\mu_\psi$ lifts the reduced density of $\psi$ on the first $n$ sites. Only this postprocessing of the whole row was used.

Fix a unit vector $a$ on $n$ sites and use two orthogonal flags on the last ququart. For unit $\phi$ on $n$ sites put
$$
\psi_\phi(\theta)=\cos\theta\,a\otimes|0\rangle+\sin\theta\,\phi\otimes|1\rangle .
$$
Assume the rule along these paths comes from a twice differentiable map on the unit sphere near $a\otimes|0\rangle$, with the row measured in the norm $\int\sum_j |p_j|$. Write primes for derivatives at zero along the path. Let $b>1$ be the length-independent [variation constant](RESEARCH.md#an-obstruction-even-if-both-hidden-operators-have-signs) for the state. Then
$$
\sup_\phi \int \sum_j |p_j''| \ \ge\ 2(b^n-1). \tag{9}
$$

To see this, put $\mu_0=\mu_{a\otimes|0\rangle}$. The signed law
$$
L_\phi=\mu_0+\tfrac14\left(\mu_{\psi_\phi}''+\mu_{\psi_{\,\mathrm i\phi}}''\right)
$$
has exactly the required moments for $|\phi\rangle\langle\phi|$. The reduced input is $\cos^2\theta\,|a\rangle\langle a|+\sin^2\theta\,|\phi\rangle\langle\phi|$ on both paths. Moreover $L_\phi$ is affine in $|\phi\rangle\langle\phi|$. In the chart $h\mapsto \sqrt{1-\|h\|^2}\,a\otimes |0\rangle+h\otimes |1\rangle$, the second derivative along the first path is a real quadratic form in $\phi$. The second path cancels the terms with two unconjugated entries of $\phi$ or two conjugated entries. The surviving terms are linear in the entries of $|\phi\rangle\langle\phi|$. Extend this affine formula to densities by convex combination. Its variation is at most $1+\frac12\sup_\phi\int\sum_j |p_j''|$ since the postprocessing contracts variation. The bound for affine signed lifts is at least $b^n$. This proves (9).

Two consequences for construction are worth distinguishing.

* If the whole row is polynomial of degree $r$ in the entries of all effects, composing with the displayed paths and averaging over $\theta$ and $-\theta$ produces a polynomial of degree at most $r$ in $s=\sin^2\theta$. Indeed odd powers of $\sin\theta\cos\theta$ cancel and its square is $s(1-s)$. Pair the row with any bounded functions of answer and label of absolute value at most one. The resulting polynomial is bounded by one on $[0,1]$, so Markov's inequality bounds its derivative at zero by $2r^2$. The second derivative in $\theta$ is twice this derivative in $s$. Taking the supremum over the functions and using (9) gives $2r^2\ge b^n-1$. This applies to polynomials on the rank-one family alone.
* If the row uses logits $\ell_j$ depending on the whole measurement, define $\overline{d}=\sum_j p_j d_j$ at each label. Differentiation gives
  $$
  p_j''=p_j\left[(\ell_j'-\overline{\ell'})^2-\operatorname{Var}_{p}(\ell')
                  +\ell_j''-\overline{\ell''}\right].
  $$
  When the displayed derivatives of the row exist in the stated norm and agree with the pointwise formula, (9) requires
  $$
  \sup_\phi \int\left(\operatorname{Var}_p(\ell')+
       \tfrac12\sum_j p_j|\ell_j''-\overline{\ell''}|\right)\ge b^n-1 .
  $$
  This bound ignores any common additive change of the logits. A uniformly gentle adjustment fails even locally. The exponential family with unrestricted multipliers is still available. Large derivatives need not imply large changes over a fixed interval, since their range of validity can shrink with the length.

### An explicit rate for the logits and for the polynomial degree

A direct calculation gives substantially larger rates than (9) for these two applications. Use $s=5t=21/20$, let $X_i$ be independent first coordinates of uniform sphere points, and put
$$
Z=\prod_{i=1}^n(1+sX_i),\qquad q_v(y)=\prod_i(1+s v_i\cdot y_i),
\qquad Q=(s-1)(1+s)^{n-1}.
$$
The essential minimum of $Z$ is $-Q$. Choose independent uniform $v_i\in S^4$ and a random product unit vector $\phi$ with conditional mean projector $\bigotimes_i(I+v_i\cdot\Gamma)/4$ (take a random unit vector in each positive eigenspace).

For every bounded measurable $H$ the affine lift just proved satisfies
$$
\mathbb E_{v,\phi}\int H(q_v(y))\,dL_\phi(y)=\mathbb E[Z H(Z)]. \tag{10}
$$
Indeed the conditional mean of $L_\phi$ has a multiaffine expansion $\sum_x v^x\lambda_x$ in signed measures. The moments of $L_\phi$ force $\int y^w d\lambda_x=t^{k(w)}1_{w=x}$, by uniqueness of the coefficients. For each $y$, condition on $X_i=v_i\cdot y_i$. The mean of $v_i$ is $X_i y_i$ conditionally, so averaging $H(q_v)v^x$ gives $y^x\mathbb E[H(Z)\prod_{i:x_i\ne0}X_i]$. Integrate against $\lambda_x$ and sum. Each occupied site has five coordinate choices, giving the factor $s$. This proves (10). Taking $H$ to be the sign gives the explicit choice
$$
b=\mathbb E|1+sX_1|=1+\frac{(s-1)^3(3s+1)}{8s^3}
$$
in (9), by integration against the density $3(1-x^2)/4$.

Suppose the row curvature satisfies $p_j''\ge -C p_j(0)$ almost everywhere for all answers along all the product directions $\phi$ and $\mathrm i\phi$ above. Then $L_\phi\ge(1-C/2)\mu_0$. Taking $H$ to be the indicator of $Z\le-h$ for $0<h<Q$ gives
$$
(1-C/2)\Pr(Z\le-h)\le\mathbb E[Z\,1_{Z\le-h}]\le-h\Pr(Z\le-h).
$$
Here averaging a fixed law $\mu_0$ against the test simply gives the probability, and this probability is strictly positive. Send $h$ up to $Q$. In particular, if $L_1,L_2$ bound the absolute values of the **centered** first and second logit derivatives at the reference measurement, the differentiated softmax formula requires
$$
L_1^2+L_2\ \ge\ 2(1+Q)=2+\tfrac1{10}(41/20)^{n-1}. \tag{11}
$$
The large negative relative curvature can occur on rare sets. This explains the different rates in (9) and (11).

For the polynomial question let $F_h(u)$ be the mean probability of the same event $q_v\le-h$ under the law from the path with $u=\sin^2\theta$, averaging over $v,\phi$, the two phase choices and the two signs of $\theta$. A rule of degree $r\ge1$ makes $F_h$ a polynomial of degree at most $r$ on $[0,1]$, between zero and one. By (10)
$$
F_h(0)=\Pr(Z\le-h),\qquad F_h(0)+F_h'(0)=\mathbb E[Z\,1_{Z\le-h}].
$$
Indeed the derivative in $u$ of the even part is half the second derivative in $\theta$ at zero. Thus $d=-F_h'(0)\ge(1+h)F_h(0)$. Applying Markov's inequality twice gives $d\le 2r^2$ and $|F_h''|\le4r^4$. Put $u=d/(4r^4)\le1$. Then
$$
0\le F_h(u)\le F_h(0)-d^2/(8r^4),\qquad F_h(0)\le\frac{8r^4}{(1+h)^2}.
$$
Integrating this tail bound gives
$$
16r^4\log(1+Q)\ge\mathbb E (Z_-)^2=
\frac{(1+5t^2)^n-(\mathbb E[(1+sX_1)|1+sX_1|])^n}{2}.
$$
The second base is strictly smaller in absolute value than the first because $1+sX_1$ takes both signs. Consequently a sequence of such whole-measurement polynomials at lengths $n+1$ must have
$$
\liminf_{n\to\infty}r_{n+1}^{1/n}\ge (1+5t^2)^{1/4}=(2441/2000)^{1/4}>1.05 .
$$
This uses ordinary positivity of the probabilities even on the small caps where the relative curvature is large. The unrestricted response problem imposes no regularity in the measurement.
