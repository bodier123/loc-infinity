"""Numerical diagnostics for the exponential family in SPIN.md.

Run with OPENBLAS_NUM_THREADS=1 python3 scripts/spin_tilt.py.
The default run checks three three-register bases. Pass --sweep for the
additional strength scan. Finite optimization is not a feasibility proof.
"""

import argparse
import itertools
from functools import reduce

import numpy as np
import scipy.linalg as la
import scipy.optimize as so
from scipy.special import logsumexp


def kron(*arrays):
    return reduce(np.kron, arrays)


# The equivalent Clifford frame described in RESEARCH.md.
identity = np.eye(2)
x = np.array([[0.0, 1], [1, 0]])
y = np.array([[0.0, -1j], [1j, 0]])
z = np.diag([1.0, -1.0])
gamma = np.array([np.eye(4), kron(x, identity), kron(y, identity),
                  kron(z, x), kron(z, y), kron(z, z)])
signs = np.array([[1, *a] for a in itertools.product([1.0, -1.0], repeat=5)
                  if np.prod(a) > 0])


def features(n):
    basis = kron(*([signs] * n))
    order = np.array([np.count_nonzero(a)
                      for a in itertools.product(range(6), repeat=n)])
    words = np.array([kron(*a) for a in itertools.product(gamma, repeat=n)])
    return basis, order, words


def moments(measurement, strength, data):
    _, order, words = data
    rotated = measurement.conj().T[None, :, :] @ words @ measurement[None, :, :]
    values = rotated.diagonal(0, 1, 2).real
    return (strength * np.sqrt(5)) ** order[:, None] * values


def fit(target, basis, initial=None):
    count, dim = basis.shape
    answers = target.shape[1]

    def objective(flat):
        params = flat.reshape(dim, answers)
        logits = basis @ params
        norm = logsumexp(logits, axis=1)
        rows = np.exp(logits - norm[:, None])
        value = answers * norm.mean() - (params * target).sum()
        gradient = basis.T @ rows * (answers / count) - target
        return value, gradient.ravel()

    if initial is None:
        initial = target - target.mean(axis=1, keepdims=True)
    result = so.minimize(objective, initial.ravel(), jac=True, method="L-BFGS-B",
                         options={"ftol": 1e-15, "gtol": 5e-10,
                                  "maxiter": 800, "maxcor": 24})
    return result.x.reshape(target.shape), result


def random_basis(dim, seed):
    rng = np.random.default_rng(seed)
    return np.linalg.qr(rng.standard_normal((dim, dim)) +
                        1j * rng.standard_normal((dim, dim)))[0]


def spin_basis():
    # Use a deterministic perturbation within the degenerate eigenspaces.
    v = gamma[1:].sum(axis=0) / np.sqrt(5)
    plus, minus = (np.eye(4) + v) / 2, (np.eye(4) - v) / 2
    diag = np.diag(range(4))
    return la.eigh(v + 0.06 * (plus @ diag @ plus + minus @ diag @ minus))[1]


def evolve(n, eps):
    h = random_basis(4**n, 7)
    return la.expm(eps * (h - h.conj().T)) @ kron(*([spin_basis()] * n))


def check(n, strengths, perturbations):
    data = features(n)
    basis, order, _ = data
    for eps in perturbations:
        measurement = evolve(n, eps) if eps is not None else random_basis(4**n, 13)
        initial = None
        for t in strengths:
            target = moments(measurement, t, data)
            linear = basis @ target
            params, result = fit(target, basis, initial)
            initial = params
            logits = basis @ params
            rows = np.exp(logits - logsumexp(logits, axis=1, keepdims=True))
            error = basis.T @ rows * (rows.shape[1] / rows.shape[0]) - target
            norms = [la.norm(params[order == j]) / 2**n for j in range(n + 1)]
            print(f"n={n} eps={eps} t={t:.5f} iterations={result.nit} "
                  f"max_moment_error={np.abs(error).max():.2e} "
                  f"min_probability={rows.min():.2e} "
                  f"min_scaled_linear={linear.min():.3g} "
                  f"logit_norm_by_order={','.join(f'{v:.3f}' for v in norms)}",
                  flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sweep", action="store_true", help="scan nearby strengths")
    args = parser.parse_args()
    if args.sweep:
        check(2, [0.201, 0.21, 0.25, 0.3, 1/3], [0, 0.05, 0.2, 0.5, 1, None])
    check(3, [0.21, 0.25] if args.sweep else [0.21], [0.1, 0.5, None])
