# What changes when Bob can use his setting

**Paper theorem.** Give each lab any finite menu of joint POVMs on $n$ ququarts. At each register each setting may use a different three-dimensional subspace of the five spin directions. The subspaces may rotate freely and need not agree between the labs. Under the precise support condition below the spin state has an exact local model for every $n$ at
$$
0\le t\le t_{\rm ctx}=\frac{21}{92}\sqrt{\frac75}=0.2700819\ldots .
$$
If all the subspaces are coordinate triples in a common frame, the model goes all the way to $1/3$.

This is a separation on the [measurements that beat GHZ](LIMIT.md). In particular take $t=27/100$. The all-length honest model fails even when Alice uses only rotated triples. The two-sided construction works for all those measurements in both labs at once. We can include the separate spin observables on Bob needed for every moment in the test. A single density matrix per hidden draw on Bob cannot supply all the required answers. The proof below lets the response depend on the setting.

To see why even entanglement between Bob's hidden registers would not rescue the quantum response, use the [random marginal reduction](SPIN.md#can-correlated-hidden-quantum-states-avoid-the-product-prior). Alice's rotated settings on sampled sites, padded with identity on the rest, are still allowed. On Bob we only need to match the spin words, since the reduction projects to their span before taking the limit. Each word is tested by the two effects $(I\pm\Gamma_x)/2$, allowed here. The auxiliary informationally complete measurement in the entropy argument is applied mathematically to a proposed hidden state. It need not be one of the requested settings.

## Which measurements are covered

For each setting choose an orthogonal projection $P_i$ of rank three on $\mathbb R^5$ at each site. For every effect $M_a$ require its spin polynomial
$$
F_a(v_1,\ldots,v_n)=4^{-n}\operatorname{Tr}\left[M_a \bigotimes_i(I+v_i\cdot\Gamma)\right]
$$
to be unchanged when each $v_i$ is replaced by $P_i v_i$. The non-spin matrix entries are unrestricted. Bob uses the same condition for $G_b$ with his own projections $Q_i$. The condition holds for arbitrary joint measurements on the active qubits with the spectator signs recorded, and for the [finite sign measurements](Solution/SpinMeasure.lean). At a site, both omitted spins anticommute with the spectator observable and therefore compress to zero in either of its eigenspaces.

At each site use shared randomness to get two vectors $f_P,g_Q$ of norm at most one, using only the respective local projection as input. They should have zero mean and
$$
\mathbb E f_P g_Q^T=t PQ. \tag{1}
$$
Use independent draws across the sites. Answer with probabilities $F_a(f_{P_1},\ldots,f_{P_n})$ and $G_b(g_{Q_1},\ldots,g_{Q_n})$, using private coins. Positivity follows from $(v\cdot\Gamma)^2=\|v\|^2 I$ and normalization from the POVM identity. The product of the two polynomials uses each site's random vectors only to degree one on each side. Consequently the average pairs the constant terms and contracts the spin coefficients by $t P_i Q_i$ at that site. By the support condition this is precisely contraction by $t I$, the expansion of the desired joint Born table. This verifies every outcome, including mixed orders, with no product restriction on the active measurement. Scaling one vector by a constant in $[0,1]$ lowers the strength.

The construction uses a different effective state when the projection changes. There is one common law of the randomness across all settings. For a finite menu, independently sample the private coins for all settings to obtain a distribution on a finite set of complete deterministic tables.

## Coordinate triples

Share five independent fair signs $\epsilon$ on each register. Take
$$
f_P=P\epsilon/\sqrt3,\qquad g_Q=Q\epsilon/\sqrt3 .
$$
Both have norm one and the cross moment is $PQ/3$. This includes the five cyclic triples in [the Lean obstruction](Solution/SpinLimit.lean). For any one hidden draw, readings on all five individual axes would have sum of squares $5/3$, impossible for a fixed ququart density matrix.

## Arbitrary rotations

For each site share one uniform $z\in S^4$. The two rules are different. Put $r_*=\sqrt{5/7}$ and
$$
f_P(z)=\left(\frac{3}{2r_*}-\frac{\|Pz\|^2}{2r_*^3}\right)Pz,\qquad
g_Q(z)=k(\|Qz\|)\frac{Qz}{\|Qz\|},\qquad
k(r)=\begin{cases}
-9/23 & r\le1/2,\\
1 & r>1/2 .
\end{cases}
$$
Set $g_Q=0$ at radius zero. Both rules are odd. The first has length $(3u-u^3)/2$ for $u=\|Pz\|/r_*$. This is nonnegative and at most one over $0\le u\le\sqrt{7/5}$, with maximum at $u=1$. The second rule plainly has norm at most one.

For any fixed triple the projected radius $R$ has density $3r^2$ on $[0,1]$, by the independent Gaussian representation of the uniform sphere. In particular $\mathbb ER^2=3/5$, $\mathbb ER^4=3/7$. By symmetry,
$$
\mathbb E f_P z^T=\frac{1}{3}\mathbb E\left(\frac{3R^2}{2r_*}-\frac{R^4}{2r_*^3}\right)P
=\frac{1}{5r_*}P,\qquad
\mathbb E g_Q z^T=\frac{1}{3}\mathbb E[Rk(R)]\,Q=\frac{21}{92}Q .
$$

The key is to cancel the cubic term for **every relative orientation**. With $R=\|Qz\|$ direct integration gives
$$
\mathbb E[Rk(R)]=\frac34\left(1-\frac{32}{23}\,2^{-4}\right)=\frac{63}{92},\qquad
\mathbb E[R^3 k(R)]=\frac12\left(1-\frac{32}{23}\,2^{-6}\right)=\frac{45}{92}.
$$
Their ratio is $5/7$, the same as $\mathbb ER^4/\mathbb ER^2$. Thus $g_Q(z)-(105/92)Qz$ is orthogonal in expectation to all linear and cubic polynomials of $z$. To verify this, work in coordinates adapted to $Q$ and condition on $R$. Write the two parts of $z$ as $R u$ and $\sqrt{1-R^2}\,v$ with independent uniform unit directions. A linear monomial contributes only the radial factor $R$ after angular averaging against $u$. A cubic monomial contributes only $R^3$ or $R(1-R^2)$, since odd powers of $v$ integrate to zero. Both radial identities above agree exactly with replacing $k(R)$ by $(105/92)R$.

Since $f_P$ uses only linear and cubic terms, this proves
$$
\mathbb E f_P g_Q^T
=\frac{105}{92}\mathbb E f_P z^T Q
=\frac{21}{92r_*} P Q .
$$
All constants are explicit. Squaring verifies $t_{\rm ctx}>27/100$.

## Why unrestricted measurements are still open

Even if the vector given to a lab can depend arbitrarily on its whole measurement, a response that reads every outcome by evaluating its polynomial on the **same tuple** of vectors cannot solve the full problem. Include a tomographically complete POVM in each lab. At this pair of settings the simulated law would be a mixture of products of quantum states, and the tomographic probabilities would identify the entangled state with that mixture.

The same problem already occurs with a POVM consisting of the ten effects $(I\pm\Gamma_j)/10$. Recover the vector by multiplying the probability differences by five. Simultaneously doing so for both parties, the sum of the recovered correlations is $5t$ on the target but at most one on a mixture of vector pairs. At $21/100$ the required sum is $21/20$. A general classical answer can violate the per-draw vector bound. A full solution needs this freedom even inside a single measurement.

## In Lean, the same table passes one test and fails the other

[SpinTwo](Solution/SpinTwo.lean), [SpinCuts](Solution/SpinCuts.lean) and [SpinSeparation](Solution/SpinSeparation.lean) use a common finite law. Denote the 16 even-parity sign lists by $\epsilon$ and put $s=\sqrt{5t}$. Both parties start with the signed readout matrix
$$
H_\epsilon=\tfrac14(I+\sqrt{t}\,\epsilon\cdot\Gamma).
$$
The average of $H_\epsilon\otimes H_\epsilon$ is the target state. The product of $n$ such matrices gives the exact signed table on all settings and has trace one. The three active coordinates have squared length $3t\le1$. Inside a spectator sector the two omitted generators vanish under compression. Hence every effect supported in that sector receives a nonnegative probability. The same holds for every effect commuting with the sector projections by summing the compressions. The full signed matrix has a negative eigenvalue at $5t>1$.

* `Werner.Spin.Two.probe_bell` proves QuantumLib Bell locality at every length with both menus consisting of all the [finite sign probes](Solution/SpinMeasure.lean). Both laboratories can measure jointly across the entire word.
* `Werner.Spin.Two.separation` puts the probes on Alice and the binary measurements $(I\pm\Gamma_x)/2$ on Bob. Their probability differences are exactly the profile separated in [SpinLimit](Solution/SpinLimit.lean), by `Two.extract`. For $0\le t\le1/3$ and $15t^2>1$ this same table is Bell local for every $n$, yet the differences are outside the closed convex hull of product-state responses for all sufficiently large $n$. The theorem uses a different question for each tested spin word. Each binary probability on either output enters the Bell table.
* `Werner.Spin.Two.at_endpoint` instantiates both conclusions on the physical state at $1/3$. The Lean distinction here is between Bell locality and a product hidden state at the given length. The stronger conclusion above about entangled hidden states uses the separate paper argument across lengths.

The rotated construction at $0.27$ uses the continuous sphere and is on paper. Neither result establishes Bell locality for unrestricted joint POVMs.
