#!/usr/bin/env python3
"""Independent finite checks, not proofs, for the factorial spectral calculations."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from collections import Counter
from math import sqrt, pi, isclose
import numpy as np
from sympy import primitive_root


def close(a, b, tol=1e-9):
    assert np.allclose(a, b, rtol=tol, atol=tol), (a, b)


def field_data(p):
    q = p - 1
    g = int(primitive_root(p))
    logs = np.zeros(p, dtype=np.int64)
    x = 1
    for k in range(q):
        logs[x] = k
        x = (x * g) % p
    assert x == 1 and len(set(logs[1:])) == q
    chi = np.exp(2j * pi * np.outer(np.arange(q), logs) / q)
    chi[:, 0] = 0
    fact = np.ones(q + 1, dtype=np.int64)
    for n in range(1, q + 1):
        fact[n] = fact[n - 1] * n % p
    return q, logs, chi, fact


def matrices(p):
    q, logs, chi, fact = field_data(p)
    xs = np.arange(1, p)
    matrices = []
    for h in range(1, p):
        ys = (xs + h) % p
        keep = ys != 0
        # This check uses the numeric modular Costas word itself.
        diff = (logs[ys[keep]] - logs[xs[keep]]) % q
        assert sorted(diff.tolist()) == list(range(1, q))
        M = chi[1:, xs[keep]] @ chi[1:, ys[keep]].conj().T / q
        diag = np.diag(M)
        close(diag, -np.ones(q - 1) / q)
        off = ~np.eye(q - 1, dtype=bool)
        close(np.abs(M[off]), sqrt(p) / q)
        sv = np.linalg.svd(M, compute_uv=False)
        close(sv[:-1], np.ones(q - 2))
        close(sv[-1], 1 / q)
        matrices.append(M)
    matrices = np.asarray(matrices)
    # Unmarked lag operators for any other permutation are simultaneously conjugate.
    rng = np.random.default_rng(99*p)
    w = rng.permutation(q)
    F = chi[:, 1:] / sqrt(q)
    Fw = np.exp(2j*pi*np.outer(np.arange(q), w)/q) / sqrt(q)
    U = Fw[1:] @ F[1:].conj().T
    close(U.conj().T @ U, np.eye(q-1))
    for h in range(1, p):
        ys = (xs+h)%p
        keep = ys != 0
        Mw = q * Fw[1:, xs[keep]-1] @ Fw[1:, ys[keep]-1].conj().T / q
        close(Mw, U @ matrices[h-1] @ U.conj().T)
    # Exact sparse-block Frobenius norm and flat additive-character extremizer.
    Aset = np.array([1, 2])
    Bset = np.array([2, 3])
    sub = matrices[0][np.ix_(Aset-1, Bset-1)]
    pred = (p*len(Aset)*len(Bset) - q*len(set(Aset)&set(Bset))) / q**2
    close(np.sum(abs(sub)**2), pred)
    assert np.linalg.svd(sub, compute_uv=False)[0]**2 <= min(1, pred) + 1e-9
    for tt in [1, max(1, q//2)]:
        u = np.exp(2j*pi*tt*xs/p) + 1/q
        close(sum(u), 0)
        unorm = np.linalg.norm(u)
        fourier_coords = chi[1:, 1:] @ u / (sqrt(q)*unorm)
        close(abs(fourier_coords), np.ones(q-1)/sqrt(q-1))
        for h in range(1, p):
            ys = (xs+h)%p
            shifted = np.zeros(q, dtype=complex)
            keep = ys != 0
            shifted[keep] = u[ys[keep]-1]
            val = np.vdot(u, shifted) / unorm**2
            pred = (q-2)/(q-1)*np.exp(2j*pi*tt*h/p)-1/(q*(q-1))
            close(val, pred)
    # Exact defect formula after averaging all field translations.
    defect_sum = sum(M.conj().T @ M for M in matrices)
    close(defect_sum, (q - 1 - 1/q) * np.eye(q - 1))
    close(sum(matrices), -np.eye(q - 1))

    rng = np.random.default_rng(p)
    weight_sets = [np.ones(q, dtype=complex), rng.standard_normal(q) + 1j*rng.standard_normal(q)]
    for H in [1, max(1, q // 5), max(1, q // 2)]:
        weights = np.zeros(q, dtype=complex)
        weights[:H] = np.arange(1, H + 1) / H
        weight_sets.append(weights)
    h = np.arange(1, p)
    t = np.arange(1, p)
    fourier = np.exp(2j*pi*np.outer(t, h)/p)
    for c in weight_sets:
        A = np.tensordot(c, matrices, axes=(0, 0))
        op = np.linalg.svd(A, compute_uv=False)[0]
        W = sum(c)
        B = max(abs(fourier @ c))
        lo = (q - 2) / (q - 1) * B - abs(W) / (q * (q - 1))
        assert lo <= op + 1e-8 and op <= B + 1e-8, (p, lo, op, B)
        predicted = ((q-1)*abs(W)**2 + p*(q-2)*(q*sum(abs(c)**2)-abs(W)**2))/q**2
        close(np.sum(abs(A)**2), predicted)

    # Any k partial-translation products have >= (q-1-k) singular values 1.
    A = np.eye(q - 1, dtype=complex)
    for k in range(1, q - 1):
        h = (3*k*k + 2*k + 1) % q
        A = matrices[h] @ A
        sv = np.linalg.svd(A, compute_uv=False)
        close(sv[:q-1-k], np.ones(q-1-k), tol=2e-9)
    print('Costas/Jacobi, weighted and transfer checks passed:', p)


def multilinear(p):
    q, logs, chi, _ = field_data(p)
    rng = np.random.default_rng(p + 1000)
    for r in range(2, 6):
        shifts = np.arange(r)
        domain = np.array([x for x in range(p) if all((x + a) % p for a in shifts)])
        x0 = 1
        assert x0 in domain
        ys = (x0 + shifts) % p
        aa = [np.conj(chi[1:, y]) / sqrt(q-1) for y in ys]
        fs = [a @ chi[1:, (domain + h) % p] for a, h in zip(aa, shifts)]
        val = sum(np.prod(np.array(fs), axis=0)) / q
        exact = ((q-1)**(r/2) + (q-r)*(-1)**r*(q-1)**(-r/2)) / q
        close(val, exact)
        assert abs(val) <= (q-1)**((r-2)/2) + 1e-9
        # Test the Weil basis bound and sparse coefficient bound.
        for _ in range(10):
            ks = rng.integers(1, q, size=r)
            prod = np.ones(len(domain), dtype=complex)
            for k, h in zip(ks, shifts):
                prod *= chi[k, (domain + h) % p]
            basis = sum(prod) / q
            assert abs(basis) <= r*sqrt(p)/q + 1e-8
            coeff = []
            for i in range(r):
                a = np.zeros(q-1, dtype=complex)
                inds = rng.choice(q-1, size=2, replace=False)
                a[inds] = rng.standard_normal(2) + 1j*rng.standard_normal(2)
                coeff.append(a)
            prod = np.ones(len(domain), dtype=complex)
            for a, h in zip(coeff, shifts):
                prod *= a @ chi[1:, (domain + h) % p]
            bound = (r*sqrt(p)/q) * (2**(r/2)) * np.prod([np.linalg.norm(a) for a in coeff])
            assert abs(sum(prod)/q) <= bound + 1e-8
    print('Multilinear Weil and dense-delta checks passed:', p)


def gap_matrix(p, full_tests=True):
    q, logs, chi, f = field_data(p)
    R = np.zeros((q, q-1), dtype=np.int64)
    ratios = [None]
    for d in range(1, q):
        vals = (logs[f[1+d:q+1]] - logs[f[1:q+1-d]]) % q
        R[:, d-1] = np.bincount(vals, minlength=q)
        ratios.append(vals)
    T = np.fft.ifft(R, axis=0)[1:] * q  # + sign convention for chi
    D = q - np.arange(1, q)
    c = R[0]
    C2 = int(sum(c))
    occ = Counter(f[1:])
    assert C2 == sum(v*(v-1)//2 for v in occ.values())
    close(np.sum(T, axis=0)/q, c-D/q)
    close(np.sum(T)/q, C2-(q-1)/2)
    close(np.sum(abs(T)**2), q*np.sum(R**2)-np.sum(D**2))
    assert np.sum(abs(T)**2) >= q*(q*q-1)/6 - 1e-8*q**3
    assert all(c[d-1] <= d for d in range(1, q))
    for H in range(1, q+1):
        W = sum((H-d)*c[d-1] for d in range(1, H))
        assert (q+2*C2)*H**2 <= (q+H-1)*(q*H+2*W)
        N = q*(q-1)//2
        assert 3*H*int(np.sum(R**2)) <= (q+H-1)*(3*N+(q-1)*(H-1)*(H-2))
    # Odd characters indexed by odd k, and odd gaps, reflection identity.
    rows = np.arange(1, q, 2)
    ds = np.arange(1, q, 2)
    block = T[np.ix_(rows-1, ds-1)]
    predicted = -chi[np.ix_(rows, f[ds])]
    close(block, predicted)
    ro = Counter(f[ds])
    mm = max(ro[a]+ro[(-a)%p] for a in range(1,p))
    block_norm = np.linalg.svd(block, compute_uv=False)[0]
    close(block_norm**2, q*mm/2)
    close(block.sum()/q, -(ro[1]-ro[p-1])/2)
    S = np.sum(chi[:, f[1:]], axis=1)
    even_ds = np.arange(2, q, 2)
    remainder = T[np.ix_(rows-1, even_ds-1)].sum()
    close(np.sum(abs(S[rows])**2), q*q/2-q*(ro[1]-ro[p-1])+2*remainder.real)
    if full_tests:
        # Exact gap-root pair alignment, over all targets and all gaps.
        for h in range(1,q):
            pairs = sum(sum(vals[n] == vals[n+h] for n in range(len(vals)-h))
                        for vals in ratios[1:] if len(vals) > h)
            assert pairs <= (q-1)*(h-1), (p,h,pairs)
    op = np.linalg.svd(T, compute_uv=False)[0]
    assert op + 1e-8 >= sqrt(q*(q+1)/6)
    assert op <= np.linalg.norm(T) + 1e-8
    print(f'factorial p={p}: range={len(occ)}, C2={C2}, ||T||/q={op/q:.6f}, ||T||F/q^1.5={np.linalg.norm(T)/q**1.5:.6f}')

if __name__ == '__main__':
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        matrices(p)
    for p in (11, 17, 31):
        multilinear(p)
    for p in (5, 7, 11, 17, 31, 53, 101, 197, 401, 1009):
        gap_matrix(p, full_tests=p<=53)
    print('All finite spectral tests passed (not an asymptotic proof).')
