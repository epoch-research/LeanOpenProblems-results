#!/usr/bin/env python3
"""Exact finite checks for ParabolaExtensionObstruction.md.

No solver or non-standard package is needed.  These computations do not
replace the asymptotic proofs in the note.  The saved prefix is an existing
witness; logarithmic integer bounds are certified using rational arithmetic
in compatible_boolean_prefixes.py.
"""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import random

from compatible_boolean_prefixes import counts, integer_bounds


P = 31
M = P * P
E = {569, 612, 649, 727, 768, 800}
D = {302, 377, 409, 610, 771, 807}
C = {
    20, 24, 40, 81, 121, 135, 174, 208, 246, 286, 317, 346, 381, 418, 462,
    500, 529, 545, 566, 597, 619, 641, 677, 717, 754, 791, 833, 845, 878,
    905, 926,
}
ONE = Fraction(1)
K = Fraction(9, 4)


def verify_finite_prefixes():
    data = json.loads(Path(__file__).with_name("compatible_prefix_witnesses.json").read_text())
    B = {n for n in data["tight_1023_extension"]["A"] if n < M}
    assert len(B) == 90 and len(E) == len(D) == 6
    assert not B.intersection(E) and D <= B
    assert all(M // 2 < n < M for n in E)
    assert all(0 <= n < M for n in C)
    B1 = (B - D) | E
    assert len(B1) == len(B)
    A = B | {M + n for n in C}
    r0 = counts(B, 2 * M - 1)
    r1 = counts(B1, 2 * M - 1)
    ra = counts(A, 2 * M - 1)
    for n in range(64, 2 * M):
        lo, hi = integer_bounds(n, ONE, K)
        assert lo <= ra[n] <= hi, ("extended B", n, lo, ra[n], hi)
        if n < M:
            assert lo <= r0[n] <= hi, ("B", n, lo, r0[n], hi)
            assert lo <= r1[n] <= hi, ("balanced B", n, lo, r1[n], hi)
        else:
            assert r0[n] <= hi, ("B headroom", n, r0[n], hi)
    target = 1305
    lo, hi = integer_bounds(target, ONE, K)
    assert (r0[target], r1[target], hi) == (2, 14, 13)
    old_diff = max(abs(r1[n] - r0[n]) for n in range(M))
    assert old_diff == 6
    # In the old range E+E is absent.  For any sector pair, additions
    # contribute at most 2*r_(B,E), deletions at most 2*r_(B,D).
    assert min(E) * 2 > M - 1
    mixed_e = max(sum(n - b in E for b in B) for n in range(M))
    mixed_d = max(sum(n - b in D for b in B) for n in range(M))
    assert mixed_e == mixed_d == 3
    diff_change = max(
        abs(sum(x + h in B1 for x in B1) - sum(x + h in B for x in B))
        for h in range(1, M)
    )
    assert diff_change == 4
    for Q in (E, D):
        interval_max = max(sum(start <= e < start + P for e in Q) for start in range(-P, M))
        fiber_max = max(Counter(e % P for e in Q).values())
        assert interval_max == fiber_max == 1
    print(
        f"finite example: |B|=|balanced B|={len(B)}, |E|=|D|={len(E)}, |C|={len(C)}; "
        f"B extends through {2*M-1}; balanced B has r({target})={r1[target]} > {hi}"
    )
    print(
        f"absolute old/sector convolution change <= {old_diff}; "
        f"nonzero difference change <= {diff_change}; "
        "length-p interval and low-digit fiber change <= 1"
    )


def field_graph_max(points, p):
    """All nondegenerate affine parabolas, via their uniquely determined delta."""
    hits = Counter()
    for z in points:
        x, y = z % p, z // p
        for alpha in range(1, p):
            for beta in range(p):
                delta = (y - alpha * x * x - beta * x) % p
                hits[alpha, beta, delta] += 1
    return max(hits.values(), default=0)


def integer_graph_cross_max(points, p, cyclic):
    """Maximum change over all targets and all graph parameters, including carry."""
    modulus = p * p
    targets = range(modulus) if cyclic else range(2 * modulus - 1)
    best = 0
    for target in targets:
        coords = []
        for e in points:
            z = (target - e) % modulus if cyclic else target - e
            if 0 <= z < modulus:
                x, y = z % p, z // p
                coords.append((x, y, x * x % p))
        if len(coords) <= best:
            continue
        for alpha in range(1, p):
            for beta in range(p):
                deltas = Counter((y - alpha * x2 - beta * x) % p for x, y, x2 in coords)
                best = max(best, max(deltas.values(), default=0))
    return best


def verify_graph_tests():
    maxima = []
    for Q in (E, D):
        maxima.append((field_graph_max(Q, P),
                       integer_graph_cross_max(Q, P, False),
                       integer_graph_cross_max(Q, P, True)))
    assert maxima == [(4, 4, 4), (3, 4, 4)]
    # A signed change is added incidence minus deleted incidence; arbitrary
    # sectors and masks only reduce the two nonnegative parts.
    print(
        "exhaustive graph changes, all curves and shifts: "
        f"added field/ordinary/cyclic={maxima[0]}, deleted={maxima[1]}"
    )


def parabola(p, alpha, beta, delta):
    return [(x, (alpha * x * x + beta * x + delta) % p) for x in range(p)]


def verify_spectral_identity():
    rng = random.Random(6601)
    checked = 0
    for p in (3, 5, 7, 11):
        patterns = [set(), {(x, y) for x in range(p) for y in range(p)},
                    {(0, y) for y in range(p)}]
        patterns += [
            {(x, y) for x in range(p) for y in range(p) if rng.randrange(3) == 0}
            for _ in range(7)
        ]
        for B in patterns:
            k = len(B)
            mx = [sum((x, y) in B for y in range(p)) for x in range(p)]
            for _ in range(6):
                alpha = rng.randrange(1, p)
                beta = rng.randrange(p)
                delta = rng.randrange(p)
                G = parabola(p, alpha, beta, delta)
                r = Counter(((x + u) % p, (y + v) % p) for x, y in B for u, v in G)
                lhs = sum((p * r[x, y] - k) ** 2 for x in range(p) for y in range(p))
                rhs = p * p * (p * k - sum(m * m for m in mx))
                assert lhs == rhs, (p, B, alpha, beta, delta, lhs, rhs)
                checked += 1
    print(f"spectral variance identity: {checked} small-field instances checked exactly")


def verify_difference_graph_bound():
    for p in (5, 7, 11, 31):
        modulus = p * p
        graphs = [
            {x + p * ((a * x * x + (2 * a + 1) * x + a * a) % p) for x in range(p)}
            for a in range(1, p)
        ]
        worst = 0
        for G in graphs:
            for H in graphs:
                d = Counter((x - y) % modulus for x in G for y in H)
                worst = max(worst, max((v for h, v in d.items() if h), default=0))
        assert worst <= 4, (p, worst)
    print("distinct-curvature graph differences: <=4 for all tested graph pairs")


def verify_carry_inclusions():
    """Exhaustively check the two-graph carry cover for p=5."""
    p = 5
    modulus = p * p
    checked = 0
    for alpha in range(1, p):
        for beta in range(p):
            for delta in range(p):
                G = {x + p * y for x, y in parabola(p, alpha, beta, delta)}
                for target in range(2 * modulus - 1):
                    u, v = target % p, target // p
                    cover = {
                        x + p * ((v - eps - alpha * (u-x) ** 2 - beta * (u-x) - delta) % p)
                        for eps in (0, 1) for x in range(p)
                    }
                    ordinary = {target - g for g in G if 0 <= target - g < modulus}
                    cyclic = {(target - g) % modulus for g in G}
                    assert ordinary <= cover
                    assert cyclic <= cover
                    checked += 1
    print(f"two-parabola carry cover: {checked} target/graph cases checked exhaustively")


if __name__ == "__main__":
    verify_finite_prefixes()
    verify_graph_tests()
    verify_spectral_identity()
    verify_difference_graph_bound()
    verify_carry_inclusions()
    print("all checks passed")
