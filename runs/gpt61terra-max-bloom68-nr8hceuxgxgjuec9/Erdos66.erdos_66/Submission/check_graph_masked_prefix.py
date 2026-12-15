#!/usr/bin/env python3
"""Finite exact checks of the masked nonlinear graph-prefix lemma.

The proof, including the Fourier and discrepancy estimates, is in
GraphMaskedPrefix.md.  These finite tests are not an asymptotic proof.
"""
from collections import Counter
from math import comb, isqrt, pi, sqrt
from random import Random

from check_digital_graph_carry import (
    bitparity, graph_value, interleave, mul, power, slope_palette, trace,
)


def walsh(a):
    a = list(a)
    h = 1
    while h < len(a):
        for base in range(0, len(a), 2 * h):
            for i in range(base, base + h):
                x, y = a[i], a[i + h]
                a[i], a[i + h] = x + y, x - y
        h *= 2
    return a


def run_case(d, modulus):
    q, M, kappa = 1 << d, 1 << (2 * d), (1 << d) - 1
    T = isqrt(2 * d)
    h = d.bit_length() - 1
    s = min(d - 1, T * h)
    slopes = slope_palette(d, modulus)[:s]
    assert len(slopes) == s and s * (s - 1) // 2 >= d
    # Check samples of the exact Walsh bound for all abscissa characters.
    P = [graph_value(x, 0, 0, kappa, d, modulus) for x in range(q)]
    rng = Random(66 + d)
    frequencies = list(range(1, q)) if q <= 256 else rng.sample(range(1, q), 40)
    largest = 0
    for t in frequencies:
        w = walsh([(-1) ** bitparity(t & y) for y in P])
        largest = max(largest, max(map(abs, w)))
        assert all(v * v <= 16 * q for v in w)
    # The graph union is disjoint because x != 0 and the slopes are distinct.
    graph = {}
    for a in slopes:
        for x in range(1, q):
            y = graph_value(x, a, 0, kappa, d, modulus)
            z = interleave(x, y, d)
            assert z not in graph
            graph[z] = (a, x)
    assert len(graph) == s * (q - 1)
    edges = sorted((z, M - 1 - z) for z in graph
                   if z < M - 1 - z and M - 1 - z in graph)
    assert len(edges) == s * (s - 1) // 2
    assert len({z for e in edges for z in e}) == 2 * len(edges)
    # Common-denominator rational systematic rounding.
    gamma_num = isqrt(d) * comb(2 * d, d)
    def weight(z):
        return min(M, gamma_num * T * q // (s * isqrt(z + 1)))
    total = 0
    baseline = set()
    for z in sorted(graph):
        old = total
        total += weight(z)
        if total // M > old // M:
            baseline.add(z)
    selected = set(baseline)
    for i, (lo, hi) in enumerate(edges):
        if i < d:
            selected.add(lo)
            selected.add(hi)
        else:
            selected.discard(lo)
    assert selected <= graph.keys()
    assert len(selected ^ baseline) <= len(edges) + d
    assert sum(M - 1 - z in selected for z in selected) == 2 * d
    # Directly count the same-slope exceptional XOR directions for every sum.
    exceptional = Counter()
    for z in selected:
        a, x = graph[z]
        for u in (0, kappa):
            x2 = x ^ u
            if not x2:
                continue
            y2 = graph_value(x2, a, 0, kappa, d, modulus)
            z2 = interleave(x2, y2, d)
            if z2 in selected:
                exceptional[z + z2] += 1
    assert max(exceptional.values(), default=0) <= 25 * s
    # Check the initial rounding identity and measure its continuous profile.
    cumulative = count0 = count = 0
    max_discrepancy = 0.0
    for z in sorted(graph):
        cumulative += weight(z)
        count0 += z in baseline
        count += z in selected
        assert count0 == cumulative // M
        expected = 2 * sqrt(2 * d / pi) * sqrt(z + 1)
        max_discrepancy = max(max_discrepancy, abs(count - expected))
    print(f'd={d:2d} q={q:5d} slopes={s:2d} edges={len(edges):3d} '
          f'|B|={len(selected):6d} endpoint={2*d:2d} '
          f'max-exceptional={max(exceptional.values(), default=0):2d} '
          f'max-Walsh={largest:3d} '
          f'prefix-error/(sqrt(d)*q)={max_discrepancy/(sqrt(d)*q):.3f}')


def check_curvature_tower():
    """Check the degree-five old-prefix obstruction in quadratic towers."""
    rng = Random(6603011)
    checked = 0
    for d, modulus in [(3, 0b1011), (4, 0b10011), (5, 0b100101)]:
        q = 1 << d
        delta = next(x for x in range(q) if trace(x, d, modulus) == 1)
        def emul(x, y):
            a, b, c, e = x % q, x // q, y % q, y // q
            low = mul(a, c, d, modulus) ^ mul(delta, mul(b, e, d, modulus), d, modulus)
            high = mul(a, e, d, modulus) ^ mul(b, c, d, modulus) ^ mul(b, e, d, modulus)
            return low + q * high
        def epow(x, k):
            out = 1
            while k:
                if k & 1:
                    out = emul(out, x)
                x = emul(x, x)
                k >>= 1
            return out
        kappa = (q - 1) + q
        for _ in range(50):
            coeff = [rng.randrange(q * q) for _ in range(5)]
            for zero_constant in (False, True):
                if zero_constant:
                    coeff = [0, coeff[1], 0, 0, 0]
                hits = 0
                nonzero_hits = 0
                for x in range(q):
                    L = epow(x, 2) ^ emul(kappa, x)
                    y = epow(L, 3)
                    for i, a in enumerate(coeff):
                        y ^= emul(a, epow(x, i))
                    high = y // q
                    rhs = (power(x, 5, d, modulus) ^
                           mul(epow(kappa, 2) // q, power(x, 4, d, modulus), d, modulus) ^
                           mul(epow(kappa, 3) // q, power(x, 3, d, modulus), d, modulus))
                    for i, a in enumerate(coeff):
                        rhs ^= mul(a // q, power(x, i, d, modulus), d, modulus)
                    assert high == rhs
                    hits += high == 0
                    nonzero_hits += bool(x) and high == 0
                assert hits <= 5
                if zero_constant:
                    assert nonzero_hits <= 4
                checked += 1
    print(f'nonlinear curvature tower: {checked} high-coordinate identities '
          'and degree-five prefix bounds passed')


def main():
    for d, modulus in [(6, 0b1000011), (7, 0b10000011),
                       (8, 0x11b), (10, 0x409), (12, 0x1053)]:
        run_case(d, modulus)
    check_curvature_tower()


if __name__ == '__main__':
    main()
