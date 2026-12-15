#!/usr/bin/env python3
"""Exact sanity checks for Erdos975MovingRoot.md; no asymptotics are assumed."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from random import Random


@lru_cache(None)
def divisors(m):
    if m <= 0:
        return ()
    ans = []
    for d in range(1, isqrt(m) + 1):
        if m % d == 0:
            ans.append(d)
            if d * d != m:
                ans.append(m // d)
    return tuple(sorted(ans))


def components(m, B, L):
    ds = divisors(m)
    small = sum(d <= B for d in ds)
    overlap = sum(d <= B and m // d <= B for d in ds)
    switch = sum(d <= B and B < m // d <= L for d in ds)
    middle = sum(B < d and B < m // d for d in ds)
    band = sum(B < d <= L for d in ds)
    return len(ds), small, overlap, switch, middle, band


def test_pointwise():
    for m in range(1000):
        for B in range(1, 41):
            # m < B * (L + 1), including zero and overlap-heavy cases.
            for L in (m // B, m // B + 3):
                total, small, overlap, switch, middle, band = components(m, B, L)
                assert total + overlap == 2 * small + middle
                assert band == middle + switch
                assert total + overlap + switch == 2 * small + band
    print('80,000 pointwise pairing/switching identities checked exactly')


def test_polynomial_bands():
    polynomials = {
        'Selmer cubic': lambda n: n**3 - n - 1,
        'Selmer quartic': lambda n: n**4 - n - 1,
        'nonmonic cubic': lambda n: 2*n**3 - 3*n + 5,
    }
    for name, f in polynomials.items():
        for x in range(3, 61):
            vals = [(n, f(n)) for n in range(1, x + 1) if f(n) > 0]
            assert all(m <= f(x) and m > n*n for n, m in vals)
            total = sum(len(divisors(m)) for n, m in vals)
            diag = sum(sum(d <= n for d in divisors(m)) for n, m in vals)
            mid = sum(sum(n < d and n < m // d for d in divisors(m)) for n, m in vals)
            assert total == 2 * diag + mid
            cut_data = []
            for B in range(1, x + 1):
                L = f(x) // B
                sums = tuple(sum(components(m, B, L)[i] for _, m in vals) for i in range(6))
                a, sm, ov, sw, mi, tb = sums
                assert a == total and a + ov + sw == 2 * sm + tb
                # Verify arbitrary real input weights with exact rational arithmetic.
                weights = [Fraction((n % 5) - 2, 3) for n, _ in vals]
                wt = [sum(w * components(m, B, L)[i]
                          for w, (_, m) in zip(weights, vals)) for i in range(6)]
                assert wt[0] + wt[2] + wt[3] == 2 * wt[1] + wt[5]
                cut_data.append(sums)
            _, smallx, overlapx, switchx, _, bandx = cut_data[-1]
            assert bandx - mid == overlapx + switchx - 2 * (smallx - diag)
            for a, b in zip(cut_data, reversed(cut_data)):
                assert 2*a[1] + a[5] - (2*b[1] + b[5]) == a[2] + a[3] - b[2] - b[3]
        print(f'{name}: all cutoffs and weighted/two-cutoff identities checked through x=60')


def test_root_diagonal():
    f = lambda n: n**3 - n - 1
    for x in range(2, 121):
        rho = [0] * (x + 1)
        for q in range(1, x + 1):
            rho[q] = sum(f(r) % q == 0 for r in range(q))
        crossing = sum(sum(n < d <= x for d in divisors(f(n)))
                       for n in range(1, x + 1) if f(n) > 0)
        zero_roots = sum(f(0) % q == 0 for q in range(1, x + 1))
        negative_roots = sum(f(n) % q == 0 for n in range(1, x + 1)
                             if f(n) < 0 for q in range(n + 1, x + 1))
        assert crossing == sum(rho) - zero_roots - negative_roots
    print('Diagonal root-crossing identity checked through x=120')


def test_moving_variation():
    rng = Random(97542)
    for _ in range(10000):
        Q = rng.randrange(1, 100)
        N = rng.randrange(0, 80)
        X = rng.randrange(0, 500)
        endpoints = sorted(rng.randrange(X + 1) for _ in range(N + 1))
        variation = sum(abs(Fraction(endpoints[j+1], Q+j+1) -
                            Fraction(endpoints[j], Q+j)) for j in range(N))
        sharp = (Fraction(endpoints[-1] - endpoints[0], Q) +
                 X * (Fraction(1, Q) - Fraction(1, Q+N)))
        assert variation <= sharp <= Fraction(2*X, Q)
    print('10,000 exact monotone-endpoint variation tests passed')


def test_sparse_errors():
    rng = Random(975)
    for _ in range(20000):
        obs = [rng.randrange(8) for _ in range(rng.randrange(1, 20))]
        u = [Fraction(rng.randrange(51), 100) for _ in obs]
        total = sum(obs)
        expected = sum(u)
        active = sum(t for n, t in zip(obs, u) if n > 0)
        error = sum(abs(Fraction(n) - t) for n, t in zip(obs, u))
        assert error == total + expected - 2 * active
        eps = max(u)
        assert expected + total - 2*eps*total <= error <= expected + total
    print('20,000 exact sparse absolute-discrepancy tests passed')


if __name__ == '__main__':
    test_pointwise()
    test_polynomial_bands()
    test_root_diagonal()
    test_moving_variation()
    test_sparse_errors()
