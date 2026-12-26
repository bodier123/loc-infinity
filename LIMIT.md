# A family beating the GHZ limit for honest Bob

**Paper theorem.** The proposed cutoff $3\pi/32$ is false. For every fixed physical $t$ above
$$
t_{\rm orb}=\min_{s>0}\frac{\sqrt2\,\mathbb E\sqrt{1+s^2R^2}-1}{3s},
\qquad \Pr(R\le r)=r^3\quad(0\le r\le 1),
\tag{1}
$$
there is a joint Alice measurement breaking the independent-sphere inequality at every sufficiently large length. In particular
$$
0.25478075482<t_{\rm orb}<0.25478075484<1/\sqrt{15}<3\pi/32.
$$
The construction can use a projective measurement. No assumption about a response being an exponential tilt is needed. By the [reduction to the product prior](SPIN.md#can-correlated-hidden-quantum-states-avoid-the-product-prior) this rules out all-length models with arbitrary hidden quantum states on Bob's side at those strengths, even with the overlap relaxation. It does not rule out Bell locality with arbitrary responses on Bob. The threshold in (1) is an upper bound for the all-length sphere problem. This proof supplies no lower bound beyond the separable point.

## The measurement and its scores

Take $D=2^n$, so the full Alice dimension is $D^2$. Use the spin frame
$$
\Gamma_1=XI,\quad\Gamma_2=YI,\quad\Gamma_3=ZX,\quad
\Gamma_4=ZY,\quad\Gamma_5=ZZ .
$$
Group the first qubits as the active register and the second qubits as spectators. On the fixed spectator vector $|+\rangle_X^{\otimes n}$, the first three spin coordinates compress to the usual $X,Y,Z$ on the active register. Let $P_x$ denote the Pauli word on the active register with letters $0,1,2,3$ indexing $I,X,Y,Z$. Put $k(x)$ equal to the number of nonidentity letters.

Choose a unit vector $\psi$ on the active register and set $v_x=\langle\psi,P_x\psi\rangle$. Use the complete orbit of $\psi\otimes|+\rangle_X^{\otimes n}$ under tensor Paulis $U$ on the $2n$ qubits, ignoring scalar phases. For each $U$ take the corresponding rank-one projector divided by $D^2$. There are $D^4$ labels and these effects sum to the identity by Pauli averaging. Repeated projectors are harmless. Let $\epsilon_{U,x}=\pm1$ be the conjugation sign of $\Gamma_x$. For $s>0$ use the real scores
$$
f_U(z)=\sum_x s^{k(x)} v_x \epsilon_{U,x} z^x .
$$
Only the first three sphere coordinates are used, but **all orders** of monomials occur in the formula. In the [sphere inequality](HONEST.md#what-is-being-optimized), the measurement moment on label $U$ contributes the same sign and the same $v_x$. Thus the left side is
$$
L(\psi)=\sum_x (st)^{k(x)} v_x^2 .
$$

Choose $\psi$ temporarily uniformly from the complex unit sphere. For nonidentity $P_x$ the second moment of $v_x$ is $1/(D+1)$, by $\mathbb E(|\psi\rangle\langle\psi|)^{\otimes 2}=(I+\mathrm{Swap})/(D(D+1))$. This identity follows from unitary invariance on the symmetric square and trace one. Equivalently it follows by expanding independent complex Gaussians and dividing by the fourth moment of their norm. We obtain
$$
\mathbb E_\psi L=1+\frac{(1+3st)^n-1}{D+1}.
\tag{2}
$$

## The maximum over all answers

At a fixed word of labels $z$ every score has the form $\langle\psi,A_U(z)\psi\rangle$ with
$$
A_U=\bigotimes_{i=1}^n\left(I+s\sum_{j=1}^3 \epsilon_{U,ij} z_{ij}\sigma_j\right),
$$
where $\sigma_j$ are the three Pauli matrices and the signs are the corresponding one-site conjugation signs. These matrices may be indefinite. Write $R_i^2=\sum_{j=1}^3 z_{ij}^2$. Independently of the signs,
$$
\mathrm{Tr}A_U=D,\qquad
B(z)^2=\mathrm{Tr}(A_U^2)=2^n\prod_i(1+s^2R_i^2).
$$
This common squared norm is why the maximum over the very large orbit costs only a linear factor in $n$.

For completeness take $g$ a vector of independent standard complex Gaussians with $\mathbb E|g_i|^2=1$. For $\lambda=1/(2B)$ and eigenvalues $d_j$ of any $A_U$, the logarithm of the exponential moment of $\lambda(g^*A_Ug-D)$ equals
$$
\sum_j[-\lambda d_j-\log(1-\lambda d_j)]\le\sum_j(\lambda d_j)^2=1/4 .
$$
Diagonalize, use the exponential distribution of $|g_j|^2$ and the power series for $-\log(1-u)-u$ at $|u|\le1/2$. Taking the exponential of the maximum, bounding by the sum, and using Jensen gives
$$
\mathbb E_g \max_U g^*A_Ug \le D + 2B(\log D^4+1/4).
$$
Independence of radius and direction gives exactly $D\,\mathbb E_\psi\max_U f_U(z)$ on the left. No independence between scores is needed.

On the sphere $R_i^2$ has distribution $\mathrm{Beta}(3/2,1)$, by normalizing five independent real Gaussians. The $R_i$ are independent. Consequently with $h(s)=\mathbb E\sqrt{1+s^2R^2}/\sqrt2$ we have
$$
\mathbb E_\psi\mathbb E_z\max_U f_U(z)
\le 1+2(4n\log 2+1/4)\, h(s)^n .
\tag{3}
$$

### Fixing the seed

When $b=(1+3st)/2>h(s)$ the positive excess in (2) eventually beats that in (3), since it equals $(b^n-2^{-n})/(1+2^{-n})$. Thus for each sufficiently large $n$ at least one **fixed** $\psi$ breaks the inequality. Neither the measurement nor its scores are chosen after seeing the sphere labels. The argument permits a different response for every measurement.

One simple choice is $s=5t$. Jensen gives $h(s)^2\le(1+3s^2/5)/2=b$. Hence $t>1/\sqrt{15}$ suffices without any integral evaluation.

### Projective version

Use a Haar-random orthonormal basis of the active register and measure the spectators in their $X$ bases. For outcome $(j,\eta)$ use $v_x$ of the $j$-th basis vector and replace $\epsilon_{U,x}$ by $\prod_{i:x_i=3}\eta_i$. The expectation of the left side is again (2), now averaged over the basis. Each score uses one uniform unit vector. To use the Gaussian estimate for the maximum, multiply **all** the basis vectors by the same independent radius with the distribution of $\|g\|$. Each scaled vector is individually standard complex Gaussian. The exponential-moment argument never used independence over labels, so (3) holds even with $\log D^2$ in place of $\log D^4$. Some fixed basis therefore works.

## Optimizing the exponent

Put $I(s)=\mathbb E\sqrt{1+s^2R^2}$ and $J(s)=\mathbb E(1+s^2R^2)^{-1/2}$. The derivative of the expression in (1) has sign $1-\sqrt2 J(s)$ because $I-sI'=J$. The continuous $J$ decreases strictly from one to zero, giving a unique minimizer. Integrating with density $3r^2$ gives
$$
I(s)=\frac{3}{8s^3}\left[s\sqrt{1+s^2}(1+2s^2)-\mathrm{arsinh}(s)\right],\qquad
J(s)=\frac{3}{2s^3}\left[s\sqrt{1+s^2}-\mathrm{arsinh}(s)\right].
$$
The minimizer lies in $(1.349105399034,1.349105399035)$. The [rational bracket script](scripts/spin_limit.py) checks both intervals with integer square roots and a bounded positive series for the logarithm. Run it with `python3 scripts/spin_limit.py`. The rigorous conclusion that the GHZ limit is too high uses only (2), (3) and Jensen.
