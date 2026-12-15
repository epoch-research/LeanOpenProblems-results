#!/usr/bin/env python3
"""Finite checks for HigherSchattenFactorial478.md; not asymptotic proofs.

All arithmetic identities are checked with integers.  Eigenvalue calculations
are only numerical illustrations.  Run with OPENBLAS_NUM_THREADS=1.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from itertools import permutations, product
from math import gcd, prod, sqrt

import numpy as np
from sympy import primerange, primitive_root


def dot_int(a, b):
    return sum(int(x) * int(y) for x, y in zip(np.ravel(a), np.ravel(b)))


def gap_data(p):
    """Build actual nonwrapping gap histograms directly from ordered factors."""
    q = p - 1
    a = np.zeros((q, q - 1), dtype=np.int64)
    starts = [[] for _ in range(q - 1)]
    # Multiply directly, independently of a factorial/inverse implementation.
    for n in range(1, q):
        value = 1
        for d in range(1, q - n + 1):
            value = value * (n + d) % p
            a[value - 1, d - 1] += 1
            starts[d - 1].append(value)
    L = np.arange(q - 1, 0, -1, dtype=np.int64)
    assert np.array_equal(a.sum(axis=0), L)
    return q, a, L, starts


def conv(a, b):
    """Exact cyclic convolution, coordinates being discrete logarithms."""
    q = len(a)
    z = np.convolve(a, b)
    out = z[:q].copy()
    out[:q - 1] += z[q:]
    return out


def log_order(p):
    q = p - 1
    g = int(primitive_root(p))
    x = 1
    vals = []
    for _ in range(q):
        vals.append(x - 1)
        x = x * g % p
    assert x == 1 and len(set(vals)) == q
    return vals


def check_costas_and_fibres(p, a, L, starts):
    q = p - 1
    for h in range(1, q):
        ratios = [((n + h) * pow(n, -1, p)) % p
                  for n in range(1, q - h + 1)]
        assert len(ratios) == len(set(ratios)) and 1 not in ratios
        if p <= 37:  # Complete-field form, including wrap, excluding zero.
            full = [((n + h) * pow(n, -1, p)) % p
                    for n in range(1, p) if (n + h) % p]
            assert set(full) == set(range(2, p))
    for d, v in enumerate(starts, 1):
        ell = int(L[d - 1])
        assert len(v) == ell
        assert int(a[:, d - 1].max()) <= min(d, (ell + 1) // 2)
        assert all(v[i] != v[i + 1] for i in range(len(v) - 1))
        energy = dot_int(a[:, d - 1], a[:, d - 1])
        assert 9 * energy * energy <= 64 * ell ** 3  # E_d <= (8/3)L^(3/2)
        if d % 2 == 0:
            assert energy >= 2 * ell - 2
        if p <= 47:
            for h in range(1, ell):
                assert sum(v[i] == v[i + h] for i in range(ell - h)) <= h - 1


def check_trace_six(p, a, L):
    q = p - 1
    N = a.T @ a
    G = q * N - np.outer(L, L)
    # These matrix products fit int64 for the tested range; the final dot
    # products are explicitly evaluated with arbitrary-precision Python ints.
    N2 = N @ N
    G2 = G @ G
    trN3 = dot_int(N, N2)
    trG3 = dot_int(G, G2)
    M = dot_int(L, L)
    GL = G @ L
    # The actual gap-one column is the negative all-ones character vector.
    assert np.array_equal(G[0, :], L - q * a[0, :])
    assert int(G[0, 0]) == q - 1
    assert int(G[0, :].sum()) == q * (q - 1) // 2 - q * int(a[0, :].sum())
    assert trG3 * (q - 1) ** 3 >= dot_int(G[0, :], G[0, :]) ** 3
    if p <= 101:
        # Independently form the nonprincipal-character matrix and check (1).
        alog = a[log_order(p), :]
        chars = np.exp(2j * np.pi * np.outer(np.arange(1, q), np.arange(q)) / q)
        T = chars @ alog
        np.testing.assert_allclose(T[:, 0], -1, rtol=1e-10, atol=1e-9)
        np.testing.assert_allclose(T.conj().T @ T, G, rtol=1e-9, atol=1e-7)
        delta = int(a[0, :].sum()) - (q - 1) / 2
        np.testing.assert_allclose(T.sum() / q, delta, rtol=1e-9, atol=1e-8)
    assert trG3 >= 0 and dot_int(L, GL) >= 0
    E = np.sum(a * a, axis=0)
    Emax = int(E.max())
    R = np.sum(a, axis=1)
    S = dot_int(R, R)
    assert 4 * S >= q * (q - 1) ** 2 and Emax >= q - 1
    assert dot_int(N, N) <= Emax * S
    for d in range(q - 1):
        assert int(np.sum(N[d, :])) ** 2 <= int(E[d]) * S
    assert trG3 ** 2 <= q ** 6 * (Emax * S) ** 3
    assert q ** 3 * trN3 == (trG3 + 3 * dot_int(GL, GL)
                              + 3 * M * dot_int(L, GL) + M ** 3)
    assert M == (q - 1) * q * (2 * q - 1) // 6
    assert 32 * M >= 7 * q ** 3
    assert int(np.trace(G)) * 12 >= q * (5 * q * q - 18 * q + 22)
    assert trG3 * (q - 1) ** 2 >= int(np.trace(G)) ** 3
    ev = np.maximum(np.linalg.eigvalsh(G.astype(float)), 0)
    assert abs(float(np.sum(ev ** 3)) - trG3) <= 1e-7 * max(1, trG3)
    H = int(p ** (2 / 5))
    Mtail = int(p ** (3 / 4))
    eshort = np.maximum(np.linalg.eigvalsh(G[:H, :H].astype(float)), 0)
    etail = np.maximum(np.linalg.eigvalsh(G[q - Mtail - 1:, q - Mtail - 1:].astype(float)), 0)
    s6short = float(np.sum(eshort ** 3)) ** (1 / 6)
    s6tail = float(np.sum(etail ** 3)) ** (1 / 6)
    assert sqrt(eshort[-1]) <= sqrt(2) * p * H ** (3 / 4) + 2 * p ** (3 / 4) * H ** (3 / 2) + 1e-8
    assert s6short <= (2 + sqrt(2)) ** (2 / 3) * p ** (41 / 30) + 1e-8
    assert s6tail <= sqrt(8 / 3) * p ** (23 / 16) + 1e-8
    for alpha in (1 / 4, 1 / 3, 2 / 5, 0.49):
        width = int(p ** alpha)
        eprefix = np.maximum(np.linalg.eigvalsh(G[:width, :width].astype(float)), 0)
        for k in (2, 3, 4):
            sk = float(np.sum(eprefix ** k)) ** (1 / (2 * k))
            exponent = (1 + alpha * (3 / 4 + 1 / (4 * k)) if alpha <= 1 / 3
                        else 3 / 4 + 3 * alpha / 2 + (1 - 2 * alpha) / (4 * k))
            assert sk <= (2 + sqrt(2)) ** (1 - 1 / k) * p ** exponent + 1e-8
    return sqrt(ev[-1]) / q, trG3 / q ** 7


def check_product_relaxation(p, a, L):
    q = p - 1
    order = log_order(p)
    alog = a[order, :]
    N = a.T @ a
    h = q // 2
    for k in (2, 3, 4, 5):
        total = 0
        for ds in product(range(1, h + 1), repeat=k):
            f = alog[:, ds[0] - 1].copy()
            for d in ds[1:]:
                f = conv(f, alog[:, d - 1])
            m = dot_int(f, f)
            cycle = prod(int(N[ds[j] - 1, ds[(j + 1) % k] - 1])
                         for j in range(k))
            assert cycle <= m
            assert q * m >= prod(int(L[d - 1]) for d in ds) ** 2
            total += m
        # q^k total >= 2^(-3k) q^(4k-1), with no fractions.
        assert (2 ** (3 * k)) * (q ** k) * total >= q ** (4 * k - 1)

    H = min(q // 2, 5)
    v = alog[:, :H].sum(axis=1)
    f = conv(conv(v, v), v)
    total_mass = int(v.sum())
    # log coordinate 0 is the actual singleton target 1.
    assert int(f[0]) >= int(v[0]) ** 3
    assert q * dot_int(f, f) >= total_mass ** 6
    assert 2 * total_mass >= H * q


def check_six_variable_counts(p, a, L):
    q = p - 1
    alog = a[log_order(p), :]
    H = min(5, q // 2)
    cases = [((1, 2, 2), (1, 2, 3)), ((2, 2, 3), (1, 3, 3)),
             ((1, 1, 1), (H, H, H))]
    for left, right in cases:
        if max(left + right) > H:
            continue
        f = conv(conv(alog[:, left[0] - 1], alog[:, left[1] - 1]),
                 alog[:, left[2] - 1])
        g = conv(conv(alog[:, right[0] - 1], alog[:, right[1] - 1]),
                 alog[:, right[2] - 1])
        actual = dot_int(f, g)
        main_num = prod(int(L[d - 1]) for d in left + right)
        bound = p ** 3 * prod(left + right)
        assert abs(q * actual - main_num) <= q * bound


def polynomial_table(p, H):
    x = np.arange(p, dtype=np.int64)
    polys = [np.ones(p, dtype=np.int64)]
    for d in range(1, H + 1):
        polys.append(polys[-1] * ((x + d) % p) % p)
    return polys


def check_curves_and_degenerate_triples(p):
    q = p - 1
    H = min(q // 2, 12)
    polys = polynomial_table(p, H)
    if H >= 4:
        for left, right in [((1, 1, 2), (1, 2, 2)),
                            ((1, 2, 2), (1, 2, 3)),
                            ((1, 2, 3), (1, 3, 3))]:
            D = max(left + right)
            aa, bb = sum(left), sum(right)
            f = np.ones(p, dtype=np.int64)
            g = np.ones(p, dtype=np.int64)
            for d in left:
                f = f * polys[d] % p
            for d in right:
                g = g * polys[d] % p
            hist_f = np.bincount(f, minlength=p)
            hist_g = np.bincount(g, minlength=p)
            full = dot_int(hist_f, hist_g)
            assert full <= gcd(aa, bb) * p + 4 * max(aa, bb) ** 2 * sqrt(p) + 1e-8
            if gcd(aa, bb) == 1:
                # Nonzero and x,y != 0 is precisely the actual start range.
                xx = f[1:q - max(left) + 1]
                yy = g[1:q - max(right) + 1]
                actual = dot_int(np.bincount(xx, minlength=p),
                                 np.bincount(yy, minlength=p))
                assert abs(actual - p) <= 34 * D * D * sqrt(p) + 1e-8

    # Genuine reflected triples, with all three gap lengths distinct and even.
    evens = list(range(2, H + 1, 2))
    forced = 0
    for ds in permutations(evens, 3):
        D = max(ds)
        ell = q - D
        assert ell % 2 == 0
        got = 0
        for x in range(1, ell):
            y = ell - x
            if x == y:
                continue
            for d in ds:
                s = (D - d) // 2
                assert 1 <= x + s <= q - d
                assert 1 <= y + s <= q - d
                assert polys[d][x + s] == polys[d][y + s]
                assert abs(y - x) >= 2 and (y - x) % 2 == 0
            got += 1
        assert got == ell - 2
        forced += got
    if len(evens) >= 3:
        assert forced >= len(evens) * (len(evens) - 1) * (len(evens) - 2) * (q - H - 2)

    # Quadratic-character sixth-order exceptional families (d,d,h)/(e,e,h).
    eta = np.zeros(p, dtype=np.int64)
    for x in range(1, p):
        eta[x] = 1 if pow(x, q // 2, p) == 1 else -1
    H2 = min(H, 6)
    for d, e, h in product(range(1, H2 + 1), repeat=3):
        if d == e:
            continue
        left = eta[(polys[d] * polys[d] % p) * polys[h] % p]
        right = eta[(polys[e] * polys[e] % p) * polys[h] % p]
        assert int(np.dot(left, right)) == p - max(d, e, h)
        assert int(np.dot(left[1:q - H2 + 1], right[1:q - H2 + 1])) == q - H2


def check_legendre_curve(p):
    q = p - 1
    eta = np.zeros(p, dtype=np.int64)
    for x in range(1, p):
        eta[x] = 1 if pow(x, q // 2, p) == 1 else -1
    partial = np.zeros(p, dtype=np.int64)
    partial[1:] = np.cumsum(eta[1:])
    assert partial[0] == partial[q] == 0
    assert all(partial[q - d] == -eta[q] * partial[d] for d in range(q + 1))
    total = int(partial.sum())
    assert p * dot_int(partial, partial) == p * ((p * p - 1) // 12) + total * total
    m = int(np.max(np.abs(partial[1:q // 2 + 1])))
    assert 12 * (p - 2) * m * m >= p * p - 1
    x = np.arange(p, dtype=np.int64)
    f = np.ones(p, dtype=np.int64)
    for d in range(1, q):
        f = f * ((x + d) % p) % p
        rhs = (f * f % p) * ((x + d + 1) % p) % p
        charsum = int(eta[rhs].sum())
        assert charsum == -int(partial[d])
        if p <= 13:
            points = sum(1 for xx in range(p) for y in range(p)
                         if y * y % p == int(rhs[xx]))
            assert points == p - int(partial[d])


def main():
    primes = list(primerange(5, 102))
    examples = {}
    for p in primes + [197, 401]:
        p = int(p)
        q, a, L, starts = gap_data(p)
        check_costas_and_fibres(p, a, L, starts)
        examples[p] = check_trace_six(p, a, L)
        check_six_variable_counts(p, a, L)
        check_curves_and_degenerate_triples(p)
        check_legendre_curve(p)
        if p in (5, 7, 11):
            check_product_relaxation(p, a, L)
    print(f"verified actual fibres, Costas, sixth trace and curve identities for {len(examples)} primes")
    print("p range: every prime 5<=p<102, and p=197,401")
    for p in (31, 101, 197, 401):
        norm, trace = examples[p]
        print(f"p={p}: ||T||/q={norm:.6f}, trace6/q^7={trace:.6f}")
    print("verified k=2,3,4,5 product-relaxation counts at p=5,7,11")
    print("Finite checks do not prove any asymptotic estimate.")


if __name__ == "__main__":
    main()
