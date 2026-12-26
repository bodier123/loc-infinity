# The alternating marginal map

Use
$$
 \Lambda_{p,d}(X)=\operatorname{Tr}(X)I_d-pX,\qquad
 L_{p,d}(X)=\frac{\operatorname{Tr}(X)I_d-pX^T}{d-p}.
$$
The second map is a quantum channel for $0\le p\le1$, $d\ge2$. Its Choi matrix is $(I-pF)/(d-p)$, with $F$ the swap. Applying the first map to every register is equivalent to applying the second to the full transpose of the input and multiplying by a positive number. The question is whether **one fixed** $p>0$ sends every positive input to a fully separable output, for all numbers of registers and all dimensions.

**Paper theorem.** Take $p_0=1/181$. At any $0\le p\le p_0$, every such output is separable across **each single register versus all the rest**, for arbitrary joint input and any number of registers. The same holds for the original $W$ in dimension eight, where the coefficient in the map is $3/23$. The product decomposition can depend on the cut. This difference from full separability is important.

## Which strength is which?

Write $W_{\alpha,d}=(I-\alpha F)/(d(d-\alpha))$. Here the subscript denotes the coefficient of the swap, **different** from the parameter used in the [judge](Merge/State.lean). We use $s$ for the latter convention:
$$
 s=-\operatorname{Tr}(F W_{\alpha,d})=\frac{d\alpha-1}{d-\alpha},\qquad
 \alpha=\frac{1+ds}{d+s}.
$$
In particular, $W=(23I-3F)/1448$ has $\alpha=3/23$ and $s=1/181$. The dimension-independent parameter we take from $W$ is $s$.

For the full separability question it suffices to find one $d$ and one $\alpha>1/d$ for which all powers work. Here are details of the reduction for full separability. Use the unnormalized conditional map of the state, proportional to $\Lambda_{\alpha,d}$. Embed both systems isometrically into dimension $D\ge d$ and average over common unitary rotations. The new conditional map averages maps of the form
$$
 X \longmapsto V \Lambda_{\alpha,d}(V^* X V)V^*
$$
up to a common scalar, where $V$ is an isometry. Each term in a tensor power of the mixture uses one isometry per site. Compression preserves input positivity, and the output embeddings preserve product decompositions. The average gives $W_{\alpha_D,D}$ with unchanged $s$, so $\alpha_D=(1+Ds)/(D+s)>s$. Compressing to any smaller dimension on both sides preserves the coefficient, up to the overall positive normalization. One can let $D$ tend to infinity using closedness of the fully separable cone, or mix with the completely depolarizing channel. For the menu version, compressions on the untrusted input need a failure outcome if the compression is trace decreasing on the state. The limiting argument for *states* with whole menus only needs arbitrarily large dimensions and the [isometric embedding](Solution/Steering/Physical.lean). Discarding a failure on the untrusted side would generally be invalid.

In the other direction any fixed $p>0$ working for all dimensions gives a finite entangled example by choosing $d>1/p$. For $p>1$ even positivity fails on a pure state. Thus the two formulations of the **full separability** question are equivalent. [The steering theorem](STEERING.md) shows why a negative answer proves $\mathrm{LocEqSep}$. An affirmative answer still needs a common ensemble for whole measurement menus to disprove $\mathrm{LocEqSep}$.

## One qubit left untouched

The input from [Faisal](https://arxiv.org/abs/2611.34921v2) is all-power undistillability of $W$. [The one-copy certificate](REALIGNMENT.md#checking-the-input-for-w) has an independent integer check here. We use the consequence that the partial transpose of every power is nonnegative on vectors of Schmidt rank at most two. This consequence also follows from the filtered realignment bound and the standard two-qubit distillation theorem.

It holds jointly for any collection of states obtained by local operations on independent copies of $W$, with shared randomness, local filtering and normalization. A rank-two test pulls back along each product Kraus operator to another test of Schmidt rank at most two. In particular it holds for all $W_{p,d}$ with $0\le p\le p_0$ simultaneously. Embed $W$ to any dimension at least $\max(d,8)$ and twirl as above, then filter down to $d$ and mix with the maximally mixed state to reach the desired coefficient. These are operations for a matrix inequality. There is no assertion that postselection preserves Bell locality.

Let $B$ be the product of the corresponding channels $L$ on any number of sites. For **every** positive $X$ on a qubit and the inputs to $B$,
$$
 Z=(\mathrm{id}_2\otimes B)(X)
$$
is positive and PPT across the qubit. Indeed, for a rank-one input write its vector as $(A\otimes I)\sum_j |j,j\rangle$ where $A$ maps the total input space to the qubit. The output is the Choi matrix of $B$ filtered by $A$ on the first side. The partial transpose is positive by the rank-two tests. Sum over rank-one inputs.

## A separable decomposition with a qubit

For every such PPT matrix $Z$ the output $(D_q\otimes\mathrm{id})(Z)$ is separable across the qubit for
$$
 D_q(H)=qH+(1-q)(\operatorname{Tr}H)I_2/2,\qquad 0\le q\le2/3.
$$
To see this, average $Z$ with its qubit transpose. In the chosen basis the result is positive and has blocks
$$
 \begin{pmatrix}A&C\\C&B\end{pmatrix},\qquad C=C^*.
$$
For invertible $A$, diagonalize $A^{-1/2} C A^{-1/2}=\sum_j t_j P_j$. A separable decomposition is
$$
 \sum_j
 \begin{pmatrix}1&t_j\\t_j&t_j^2\end{pmatrix}\otimes A^{1/2}P_j A^{1/2}
 \ +\ |1\rangle\langle1|\otimes(B-CA^{-1}C).
$$
The last factor is positive by the Schur complement. For singular $A$ add $\epsilon I$ to it and use closedness. The transpose average drops one Pauli direction and keeps the other two. In three choices of basis drop each direction once. Averaging gives $D_{2/3}$, and further mixing with $D_0$ gives every stated $q$.

## Put back the singled-out register

The channel for a singled-out state with swap expectation $-s$ is a mixture, with a positive overall scaling, of maps
$$
 H\longmapsto V L_{\beta,2}(V^T H\bar V)\,V^*,\qquad
 \beta=(1+2s)/(2+s)
$$
for isometries $V:\mathbb C^2\to\mathbb C^d$. Indeed this is the common isometric embedding and twirl of the two-qubit Werner state with the same swap expectation. The transpose in the compression is due to the input index of the Choi matrix. A coefficient $0\le\alpha\le1$ has $s\ge-1/2$. For $s\le1/2$ we have
$$
 q=\frac{\beta}{2-\beta}=\frac{1+2s}{3}\le\frac23 .
$$
The qubit channel $L_{\beta,2}$ is $D_q$ followed by conjugation by the Pauli $Y$, since $Y H Y^*=(\operatorname{Tr}H)I-H^T$.

In each term, first compress that input to a qubit. Apply the other channels $B$. The preceding two sections give separability after the qubit channel. Output embeddings and averaging preserve it. This proves the theorem and even permits the singled-out coefficient to be stronger, up to $s=1/2$, when the remaining channels come from $W$ as above.

## The gap

Different cuts need not share a decomposition. For example the four orthonormal product vectors
$$
 |0,1,+\rangle,\quad |1,+,0\rangle,\quad |+,0,1\rangle,\quad |-,-,-\rangle
$$
use the real qubit states $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2$. The projector onto their joint orthogonal complement is unchanged by every single-qubit transpose. The block construction above shows separability across each single qubit. It cannot be fully separable. Each nonzero qubit factor is orthogonal to at most one of the four distinct local rays at that position, so no nonzero product vector is orthogonal to all four displayed vectors.

This projector is an illustration of the logical gap. It is singular, whereas for $p<1$ every nonzero positive input has output at least $(1-p)^n\operatorname{Tr}(X)I$. To see this expand each map into $(1-p)\Lambda_{0,d}+p\Lambda_{1,d}$, whose terms are completely copositive. In the block decomposition the matrices $A^{1/2}P_j A^{1/2}$ on the remaining registers may themselves be entangled. In particular there is no reason for them to be images under $B$ of positive inputs. An iteration based only on that decomposition stops here.
