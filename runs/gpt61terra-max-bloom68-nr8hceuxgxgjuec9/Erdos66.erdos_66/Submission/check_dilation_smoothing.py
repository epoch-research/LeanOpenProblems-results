#!/usr/bin/env python3
"""Finite checks for DilationSmoothing.md; these are not asymptotic proofs.

All convolutions count ordered pairs.  The combinatorial checks are exact;
the twisted Fourier identity is checked numerically as a separate sanity check.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import cmath
import math
import random


def from_mask(mask, length):
    return [i for i in range(length) if (mask >> i) & 1]


def convolution(f, g):
    out = Counter()
    for i, x in f.items():
        for j, y in g.items():
            out[i + j] += x * y
    return out


def indicator(items):
    return {i: 1 for i in items}


def digit_checks():
    coefficient_checks = 0
    for q in range(2, 8):
        for amask in range(16):
            A = from_mask(amask, 4)
            ra = convolution(indicator(A), indicator(A))
            for dmask in range(1 << q):
                D = from_mask(dmask, q)
                rd = convolution(indicator(D), indicator(D))
                C = {q * a + d for a in A for d in D}
                rc = convolution(indicator(C), indicator(C))
                for n in range(8):
                    for t in range(q):
                        assert rc[q * n + t] == (
                            rd[t] * ra[n] + rd[q + t] * ra[n - 1]
                        )
                        coefficient_checks += 1

    parity_checks = variance_checks = 0
    for q in range(2, 12):
        for mask in range(1, (1 << q) - 1):
            D = from_mask(mask, q)
            k = len(D)
            cyc = [0] * q
            diag = [0] * q
            for d in D:
                diag[(2 * d) % q] += 1
                for e in D:
                    cyc[(d + e) % q] += 1
            assert max(cyc) > min(cyc)
            assert sum(cyc) == k * k
            assert all(cyc[t] % 2 == diag[t] % 2 for t in range(q))
            parity_checks += q
            # q^2(q-1) times cyclic variance >= k^2(q-k)^2.
            assert (q * sum(v * v for v in cyc) - k**4) * (q - 1) >= (
                k * k * (q - k) ** 2
            )
            variance_checks += 1
    return coefficient_checks, parity_checks, variance_checks


def overlap_checks():
    cases = 0
    for amask in range(16):
        A = from_mask(amask, 4)
        for dmask in range(1, 16):
            D = from_mask(dmask, 4)
            m = convolution(indicator(A), indicator(D))
            y = indicator(m.keys())
            h = {i: v - 1 for i, v in m.items() if v > 1}
            mm, yy = convolution(m, m), convolution(y, y)
            yh, hh = convolution(y, h), convolution(h, h)
            for n in range(13):
                assert mm[n] - yy[n] == 2 * yh[n] + hh[n]
                assert yy[n] <= mm[n] <= len(D) ** 2 * yy[n]
                cases += 1
    return cases


def triangle(u, v, t):
    pos = lambda x: max(x, 0)
    return pos(t + 1) - pos(t - u + 1) - pos(t - v + 1) + pos(t - u - v + 1)


def warp_checks():
    cases = 0
    for widths in product(range(1, 4), repeat=4):
        f = [0]
        for q in widths:
            f.append(f[-1] + q)
        for mask in range(16):
            A = from_mask(mask, 4)
            B = {f[a] + t for a in A for t in range(widths[a])}
            rb = convolution(indicator(B), indicator(B))
            for n in range(2 * f[-1] + 1):
                exact = sum(
                    triangle(widths[a], widths[b], n - f[a] - f[b])
                    for a in A for b in A
                )
                assert rb[n] == exact
                cases += 1
    return cases


def fejer_checks():
    cases = 0
    radius = Q(4, 5)
    s = radius * radius
    for q in range(1, 8):
        V = 1 + 2 * sum((1 - Q(h, q)) ** 2 for h in range(1, q))
        assert V == Q(2 * q * q + 1, 3 * q)
        for mask in range(32):
            A = from_mask(mask, 5)
            B = {q * a + d for a in A for d in range(q)}
            F = sum((s**n for n in B), Q(0))
            correlations = [
                radius**h * sum((s**n for n in B if n + h in B), Q(0))
                for h in range(1, q)
            ]
            integral = F + 2 * sum(
                (1 - Q(h, q)) * correlations[h - 1] for h in range(1, q)
            )
            lower = F * (1 + 2 * sum(
                (1 - Q(h, q)) ** 2 * radius**h for h in range(1, q)
            ))
            assert integral >= lower
            cases += 1
    return cases


def tilted_fourier_checks():
    rng = random.Random(202601)
    cases = 0
    for q in range(2, 26):
        for _ in range(12):
            D = [d for d in range(q) if rng.randrange(3) == 0]
            a, b = rng.randrange(1, 50), rng.randrange(1, 50)
            rho = (b / a) ** (1 / q)
            low, high = [0] * q, [0] * q
            for d in D:
                for e in D:
                    z = d + e
                    (low if z < q else high)[z % q] += 1
            T = [a * low[t] + b * high[t] for t in range(q)]
            H = sum(T) / q
            target_fourier_abs = 0.0
            for j in range(q):
                z = rho * cmath.exp(2j * math.pi * j / q)
                p = sum(z**d for d in D)
                tf = sum(T[t] * z**t for t in range(q))
                assert abs(tf - a * p * p) <= 1e-8 * (1 + abs(tf) + a * abs(p)**2)
                target_fourier_abs += abs(sum(z**t for t in range(q)))
            K = target_fourier_abs / q
            diagonal = a * sum(rho ** (2 * d) for d in D)
            err_norm = math.sqrt(sum(rho ** (2 * t) * (T[t] - H) ** 2 for t in range(q)))
            assert diagonal <= H * K + err_norm + 1e-8 * (1 + diagonal)
            cases += 1

    q, D, a, b = 9, [0, 4, 7], 21, 20
    low, high = [0] * q, [0] * q
    for d in D:
        for e in D:
            (low if d + e < q else high)[(d + e) % q] += 1
    T = [a * low[t] + b * high[t] for t in range(q)]
    assert T == [21, 0, 40, 0, 42, 20, 0, 42, 21]
    A = set(range(21))
    ra = convolution(indicator(A), indicator(A))
    C = {q * x + d for x in A for d in D}
    rc = convolution(indicator(C), indicator(C))
    assert (ra[20], ra[19]) == (a, b)
    assert [rc[q * 20 + t] for t in range(q)] == T
    return cases, T


def tilted_fourier_exhaustive():
    """Independent small-mask check, including strongly asymmetric carries."""
    cases = 0
    for q in range(2, 9):
        for mask in range(1, 1 << q):
            D = from_mask(mask, q)
            low, high = [0] * q, [0] * q
            for x in D:
                for y in D:
                    z = x + y
                    (low if z < q else high)[z % q] += 1
            for a, b in [(1, 1), (11, 10), (10, 11), (2, 19)]:
                T = [a * low[t] + b * high[t] for t in range(q)]
                rho = (b / a) ** (1 / q)
                K = sum(
                    abs(sum((rho * cmath.exp(2j * math.pi * j / q)) ** t for t in range(q)))
                    for j in range(q)
                ) / q
                diag = a * sum(rho ** (2 * d) for d in D)
                for target in [sum(T) / q, max(T) / 2, 1.0]:
                    norm = math.sqrt(sum(
                        rho ** (2 * t) * (T[t] - target) ** 2 for t in range(q)
                    ))
                    assert diag <= target * K + norm + 1e-8 * (1 + diag)
                    cases += 1
    return cases



def fractional_checks():
    # Test the concave-target square-root construction with exact rationals.
    N, K = 40, 16
    inc = [None] + [Q(1, n + K) + Q(1, (n + K) ** 2) for n in range(1, N + 1)]
    g = [Q(1)]
    for n in range(1, N + 1):
        g.append(g[-1] + inc[n])
    phi = [Q(0), 1 - inc[1]]
    phi.extend(inc[n - 1] - inc[n] for n in range(2, N + 1))
    coeff = [Q(0)]
    b = [Q(1)]
    for n in range(1, N + 1):
        cn = (phi[n] + sum((coeff[j] * coeff[n - j] for j in range(1, n)), Q(0))) / 2
        coeff.append(cn)
        b.append(b[-1] - cn)
        assert 0 < b[-1] <= b[-2] <= 1
        assert sum((b[j] * b[n - j] for j in range(n + 1)), Q(0)) == g[n]
    return N


def bernoulli_checks():
    p = [Q(1, 2), Q(1, 3), Q(1, 4), Q(2, 5), Q(1, 5)]
    mean = second = Q(0)
    for bits in product((0, 1), repeat=5):
        prob = math.prod(p[i] if bits[i] else 1 - p[i] for i in range(5))
        r = 2 * bits[0] * bits[4] + 2 * bits[1] * bits[3] + bits[2]
        mean += prob * r
        second += prob * r * r
    variance = second - mean * mean
    fractional_square = sum(p[i] * p[4 - i] for i in range(5))
    assert mean == Q(43, 60)
    assert variance == Q(727, 720)
    assert fractional_square == Q(127, 240)
    assert mean - fractional_square == Q(3, 16)
    return mean, variance, fractional_square


def parity_lift_checks():
    cases = 0
    for smask in range(16):
        S = from_mask(smask, 4)
        for tmask in range(16):
            T = from_mask(tmask, 4)
            B = {2 * x for x in S} | {2 * x + 1 for x in T}
            rb = convolution(indicator(B), indicator(B))
            rs = convolution(indicator(S), indicator(S))
            rt = convolution(indicator(T), indicator(T))
            cross = convolution(indicator(S), indicator(T))
            for n in range(9):
                assert rb[2 * n] == rs[n] + rt[n - 1]
                assert rb[2 * n + 1] == 2 * cross[n]
                cases += 2
    return cases


def slow_average_example():
    N, q = 1_000_000, 100_000
    e = lambda n: math.log(n) / math.log(math.log(n))
    avg = math.fsum((q - abs(h - (q - 1))) * e(N - h) for h in range(2 * q - 1)) / q**2
    return avg / e(N)


def main():
    digit, parity, variance = digit_checks()
    print(f"exact digit/carry coefficients: {digit}")
    print(f"exact cyclic parity residues / Fourier-variance masks: {parity} / {variance}")
    print(f"exact union-overlap coefficients: {overlap_checks()}")
    print(f"exact variable-width block coefficients: {warp_checks()}")
    print(f"exact Fejer overlap inequalities: {fejer_checks()}")
    fourier, example = tilted_fourier_checks()
    print(f"numerical twisted Fourier examples: {fourier}; q=9 example T={example}")
    print(f"exhaustive small-mask twisted Fourier inequalities: {tilted_fourier_exhaustive()}")
    print(f"exact concave fractional-square coefficients: {fractional_checks()}")
    mean, var, g = bernoulli_checks()
    print(f"exact independent rounding: E={mean}, Var={var}, fractional square={g}")
    print(f"exact two-colour parity-lift coefficients: {parity_lift_checks()}")
    print(f"slow-bias triangular average / bias at N=10^6, q=10^5: {slow_average_example():.12f}")
    print("all finite checks passed")


if __name__ == '__main__':
    main()
