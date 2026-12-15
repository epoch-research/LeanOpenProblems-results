#!/usr/bin/env python3
"""Finite consistency checks for the factorial gap fourth-trace argument.

These tests check identities and examples; they do not prove asymptotic bounds.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from math import ceil, floor, gcd, log, sqrt

import numpy as np
from sympy import primerange, primitive_root


def factorial_data(p):
    q = p - 1
    f = np.ones(q + 1, dtype=np.int64)
    for n in range(1, q + 1):
        f[n] = (f[n - 1] * n) % p
    inv = np.zeros(p, dtype=np.int64)
    inv[1:] = [pow(a, -1, p) for a in range(1, p)]
    a = np.zeros((q, q - 1), dtype=np.int64)
    for d in range(1, q):
        vals = f[d + 1:] * inv[f[1:q - d + 1]] % p
        a[:, d - 1] = np.bincount(vals, minlength=p)[1:]
    return q, f, inv, a


def check_actual(p):
    q, f, inv, a = factorial_data(p)
    L = np.arange(q - 1, 0, -1, dtype=np.int64)
    assert np.array_equal(a.sum(axis=0), L)
    N = a.T @ a
    gram = q * N - np.outer(L, L)
    r = np.bincount(f[1:], minlength=p)[1:]
    R = a.sum(axis=1)
    K = R + R[inv[1:] - 1]
    K[0] += q
    # Independent enumeration of all ordered factorial quotients.
    direct_K = np.bincount(
        (f[1:, None] * inv[f[None, 1:]] % p).ravel(), minlength=p
    )[1:]
    assert np.array_equal(K, direct_K)
    assert int(K[0]) == int(np.dot(r, r))
    assert int(np.dot(R, R)) == int(N.sum())
    assert np.dot(R, R) <= np.dot(K, K)

    # Nonprincipal character Fourier transform and fourth trace.
    g = int(primitive_root(p))
    logs = np.empty(p, dtype=np.int64)
    x = 1
    for k in range(q):
        logs[x] = k
        x = x * g % p
    chars = np.exp(2j * np.pi * np.outer(np.arange(q), logs[1:]) / q)
    T = chars[1:] @ a
    np.testing.assert_allclose(T.conj().T @ T, gram, atol=1e-7, rtol=1e-9)
    S = chars @ r
    np.testing.assert_allclose(np.sum(abs(S) ** 4) / q, np.dot(K, K),
                               atol=1e-6, rtol=1e-9)
    # Independent cyclic convolution for the product-triple moment/variance.
    r_log = r[np.argsort(logs[1:])]
    product3 = np.fft.ifft(np.fft.fft(r_log) ** 3)
    np.testing.assert_allclose(product3.imag, 0, atol=1e-6)
    F3 = np.rint(product3.real).astype(np.int64)
    assert int(F3.sum()) == q ** 3
    np.testing.assert_allclose(np.sum(abs(S) ** 6) / q, np.dot(F3, F3),
                               atol=1e-4, rtol=1e-9)
    assert int(np.dot(F3 - q ** 2, F3 - q ** 2)) == int(np.dot(F3, F3)) - q ** 5
    sing = np.linalg.svd(T, compute_uv=False)
    np.testing.assert_allclose(np.sum(sing ** 4), np.sum(gram ** 2),
                               atol=1e-5, rtol=1e-9)
    # Exact gap-2 lower bound.
    assert int(gram[1, 1]) == q * q - 2 * q - 4

    E = np.sum(a * a, axis=0)
    assert np.all(E <= 4 * L.astype(float) ** 1.5 + 1e-9)
    assert np.all(N * N <= np.outer(E, E))
    # Pair-lag root bound for small primes: no average-over-target shortcut.
    if p <= 47:
        for d in range(1, q):
            vals = f[d + 1:] * inv[f[1:q - d + 1]] % p
            for h in range(1, len(vals)):
                assert np.count_nonzero(vals[h:] == vals[:-h]) <= h - 1

    # Full-field equal-value curves, including (and subtracting) zero roots.
    Hmax = min(q - 1, 9)
    poly_hist = np.zeros((p, Hmax), dtype=np.int64)
    P = np.ones(p, dtype=np.int64)
    xx = np.arange(p, dtype=np.int64)
    for d in range(1, Hmax + 1):
        P = P * ((xx + d) % p) % p
        poly_hist[:, d - 1] = np.bincount(P, minlength=p)
    full_N = poly_hist.T @ poly_hist
    for d in range(1, Hmax + 1):
        for e in range(1, Hmax + 1):
            # Remove exactly de zero pairs and at most d+e start-0 pairs.
            difference = int(full_N[d - 1, e - 1] - N[d - 1, e - 1])
            assert d * e <= difference <= d * e + d + e
            assert full_N[d - 1, e - 1] <= (
                gcd(d, e) * p + 10 * max(d, e) ** 2 * sqrt(p)
            )

    # Prefix-incidence and the exact block-Cauchy product-energy inequality.
    for H in sorted({1, min(Hmax, 2), min(Hmax, 4), Hmax}):
        V = a[:, :H].sum(axis=1)
        assert int(np.dot(V, V)) == int(N[:H, :H].sum())
        gcd_sum = sum(gcd(d, e) for d in range(1, H + 1)
                      for e in range(1, H + 1))
        assert np.dot(V, V) <= p * gcd_sum + 10 * sqrt(p) * H ** 4
        Vshort = a[:, :max(0, H - 1)].sum(axis=1)
        num_blocks = ceil(q / H)
        rhs = num_blocks * (q * int(K[0]) + 2 * int(np.dot(K, Vshort)))
        assert int(np.dot(K, K)) <= rhs

    # Raw closed 4-walks and their exact nonbacktracking decomposition.
    U = int(np.sum(N ** 2))
    D = int(np.sum(E ** 2))
    target_diag = int(np.sum(np.sum(a ** 2, axis=1) ** 2))
    both = int(np.sum(a ** 4))
    strict = U - D - target_diag + both
    assert strict >= 0
    if p <= 17:
        brute = 0
        for i in range(q - 1):
            for j in range(q - 1):
                if i == j:
                    continue
                z = a[:, i] * a[:, j]
                brute += int(z.sum()) ** 2 - int(np.dot(z, z))
        assert strict == brute
    W = a @ L
    M = int(np.dot(L, L))
    expanded = q * q * U - 2 * q * int(np.dot(W, W)) + M * M
    assert int(np.sum(gram ** 2)) == expanded

    prime_cols = [d - 1 for d in primerange(2, Hmax + 1)]
    # The geometric claim yields a uniform-entry error, not a singleton law.
    for i in prime_cols:
        for j in prime_cols:
            err = abs(int(gram[i, j]) - (q * q if i == j else 0))
            assert err <= 30 * q * Hmax ** 2 * sqrt(p)
    return sing[0] / q, np.dot(K, K) / q ** 3, np.sum(sing ** 4) / q ** 5


def check_histogram_relaxation(q=32768):
    # Not a factorial sequence: arbitrary nonnegative target-gap histograms.
    m = floor(sqrt(q))
    k = floor(q ** (5 / 6))
    ds = np.arange(q // 4, q // 4 + k, dtype=np.int64)
    assert ds[-1] < q // 2
    lengths = q - ds
    counts = np.tile(lengths // m, (m, 1))
    counts += (np.arange(m)[:, None] < (lengths % m)[None, :])
    assert np.array_equal(counts.sum(axis=0), lengths)
    assert counts.max() <= ds.min()
    E_sel = np.sum(counts * counts, axis=0)
    assert np.all(E_sel <= 4 * lengths.astype(float) ** 1.5)
    # Other columns use exactly L_d distinct targets. Form their row sums
    # by a difference array rather than a q by q dense matrix.
    diff = np.zeros(q + 1, dtype=np.int64)
    dset = set(ds.tolist())
    E_total = int(E_sel.sum())
    for d in range(1, q):
        if d in dset:
            continue
        L = q - d
        diff[0] += 1
        diff[L] -= 1
        E_total += L
    R = np.cumsum(diff[:-1])
    R[:m] += counts.sum(axis=1)
    assert int(R.sum()) == q * (q - 1) // 2
    assert R.max() <= 4 * q ** (4 / 3)
    assert np.dot(R, R) <= 10 * q ** (19 / 6)
    assert E_total <= 10 * q ** (7 / 3)
    # For any prefix before the first selected gap, V_H(a) <= H, so its
    # squared sum is at most q H^2. For every later prefix, monotonicity and
    # this assertion give sum V_H^2 <= sqrt(q+1) H^4.
    assert np.dot(R, R) <= sqrt(q + 1) * (ds[0] ** 4)
    # Test the selected-rectangle Rayleigh lower bound for the nonprincipal
    # character matrix: ||T||=sqrt(q)||A - 1 L^t/q||.
    lower = sqrt(q) * lengths.sum() * (1 - m / q) / sqrt(m * k)
    assert lower >= 0.1 * q ** (5 / 3)
    # Each strict nonbacktracking 4-cycle in the selected rectangle is big.
    smallest = int(counts.min())
    nb_lower = k * (k - 1) * m * (m - 1) * smallest ** 4
    assert nb_lower >= 1e-4 * q ** (14 / 3)
    return k, m, lower / q ** (5 / 3), np.dot(R, R) / q ** (19 / 6)


def main():
    primes = list(primerange(5, 120)) + [197, 401]
    out = {p: check_actual(p) for p in primes}
    print(f"checked {len(primes)} actual primes: 5<=p<120 plus 197 and 401")
    for p in [31, 101, 197, 401]:
        norm, energy, trace = out[p]
        print(f"p={p}: ||T||/q={norm:.6f}, I2/q^3={energy:.6f}, "
              f"trace4/q^5={trace:.6f}")
    k, m, lower, energy = check_histogram_relaxation()
    print(f"histogram q=32768: K={k}, M={m}, "
          f"norm lower/q^(5/3)={lower:.6f}, R2/q^(19/6)={energy:.6f}")
    print("All checks passed. These finite checks are not asymptotic proofs.")


if __name__ == "__main__":
    main()
