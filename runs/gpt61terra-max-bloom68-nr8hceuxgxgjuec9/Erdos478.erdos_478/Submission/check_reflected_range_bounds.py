#!/usr/bin/env python3
"""Finite checks of range bounds for normalized reflected permutations.

Exhausts *all* reflected permutations through m=14, not just Costas words,
and samples larger orders. See ModularCostasInvestigation.md for the proofs;
this script is only a computational check. Spec.lean is not touched.
"""
from collections import Counter
from itertools import permutations, product
from random import Random


def check(v):
    m, t = len(v), len(v) // 2
    assert m >= 2 and m % 2 == 0 and v[0] == 0
    assert set(v) == set(range(m))
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    S = [0]
    for a in v:
        S.append((S[-1] + a) % m)
    E, O = set(S[::2]), set(S[1::2])
    A, B = E | O, E & O
    R, k = len(A), len(B)
    assert A == set(S[1:])
    assert {(t - a) % m for a in E} == E
    assert {(-a) % m for a in O} == O
    C = {(a, b) for a in E for b in O} | {(a, b) for a in O for b in E}
    assert {(a - b) % m for a, b in C} == set(range(m))

    # The exact m <= (2/3) R^2 estimate via three disjoint matching sets.
    U = {(-a) % m for a in B}
    V = {(t - a) % m for a in B}
    D = {a for a in B if (a + t) % m in B}
    b = len(D)
    assert U & V == D
    assert {(t - a) % m for a in D} == D == {(-a) % m for a in D}
    EG, OG = E - (B | V), O - (B | U)
    assert {(t - a) % m for a in EG} == EG
    assert {(-a) % m for a in OG} == OG
    P0 = {(a, c) for a in U for c in V} | {(a, c) for a in V for c in U}
    P1 = {(a, c) for a in EG for c in D} | {(a, c) for a in D for c in EG}
    P2 = {(a, c) for a in OG for c in D} | {(a, c) for a in D for c in OG}
    assert P0 <= C and P1 <= C and P2 <= C
    assert not (P0 & P1 or P0 & P2 or P1 & P2)
    assert {((a + t) % m, (c + t) % m) for a, c in P0} == P0
    assert {((t - c) % m, (t - a) % m) for a, c in P1} == P1
    assert {((-c) % m, (-a) % m) for a, c in P2} == P2
    assert all(len(P) % 2 == 0 for P in (P0, P1, P2))
    upper = len(C) - sum(len(P) // 2 for P in (P0, P1, P2))
    assert m <= upper and 3 * upper <= 2 * R * R

    # The sharper asymptotic orbit count: m <= 4 R^2/7 + 6R + 4.
    exceptional = {0, t} | {a for a in range(m) if 2 * a % m == t}
    remaining = set(range(m)) - exceptional
    e_only = o_only = mixed = 0
    while remaining:
        a = next(iter(remaining))
        Q = {a, -a % m, (a + t) % m, (t - a) % m}
        assert len(Q) == 4 and Q <= remaining
        remaining -= Q
        in_e, in_o = bool(Q & E), bool(Q & O)
        if in_e and in_o:
            assert len(Q & A) >= 3
            mixed += 1
        elif in_e:
            assert len(Q & A) >= 2
            e_only += 1
        elif in_o:
            assert len(Q & A) >= 2
            o_only += 1
    n = e_only + o_only + mixed
    assert 2 * (e_only + o_only) + 3 * mixed <= R
    generic = 8 * (e_only * o_only + mixed * (e_only + o_only)
                   + mixed * (mixed - 1) // 2)
    assert 7 * generic <= 4 * R * R
    assert m <= generic + 12 * n + 4
    assert 7 * m <= 4 * R * R + 42 * R + 28

    # (9c) applies whenever at most two adjacent increment sums vanish.
    if sum((v[i] + v[i + 1]) % m == 0 for i in range(m - 1)) <= 2:
        counts = Counter(S[1:])
        C2 = sum(z * (z - 1) // 2 for z in counts.values())
        for K in {1, 2, max(1, round(m ** (2 / 3))), m}:
            heavy = [z for z in counts.values() if z > K]
            h = len(heavy)
            N = m + 4 + h * (h - 1)
            assert 8 * sum(z * z for z in heavy) <= N * N
            assert 16 * C2 <= N * N + 8 * K * m - 8 * m


def main():
    for m in range(2, 16, 2):
        t, count = m // 2, 0
        for q in permutations(range(1, t)):
            for bits in product((0, 1), repeat=t - 1):
                half = [0] + [a + t * b for a, b in zip(q, bits)]
                v = half + [(a + t) % m for a in reversed(half)]
                check(v)
                count += 1
        print(f'm={m} all_reflected_permutations_checked={count}', flush=True)
    rng = Random(478)
    for m in range(16, 62, 2):
        t = m // 2
        for _ in range(20):
            q = list(range(1, t))
            rng.shuffle(q)
            half = [0] + [a + t * rng.randrange(2) for a in q]
            check(half + [(a + t) % m for a in reversed(half)])
    print('All reflected range-bound finite checks passed.')


if __name__ == '__main__':
    main()
