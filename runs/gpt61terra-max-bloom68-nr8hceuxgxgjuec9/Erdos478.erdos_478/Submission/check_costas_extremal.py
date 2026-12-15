#!/usr/bin/env python3
"""Sanity checks of two rigorously proved weakened-model families.

The first is even, reflected and a permutation, but fails lag-one Costas.
The second has full cyclic Costas and density about 2/3, but has odd modulus,
a repeated increment, and only trivial reflection. Neither is a full-model
counterexample. See ModularCostasInvestigation.md for the proofs.
"""
from collections import Counter, defaultdict
from math import isqrt


def near_maximum(q):
    assert q >= 3 and q % 2 == 1
    r, t, m = q // 2, 2 * q, 4 * q

    def centered(k):
        k %= q
        return k if k <= r else k - q

    S = [None] * (m + 1)
    S[0] = 0
    for k in range(q):
        S[2 * k + 1] = centered(k) % t
        c = centered(k + 1)
        S[2 * k + 2] = q - c + t * (c < 0)
    for i in range(t):
        S[m - i] = ((i + 1) * t - S[i]) % m
    v = [(S[i] - S[i - 1]) % m for i in range(1, m + 1)]
    return S, v


def check_near_maximum(q):
    S, v = near_maximum(q)
    m, t = 4 * q, 2 * q
    assert all((S[i] + S[m - i] - (i + 1) * t) % m == 0 for i in range(m + 1))
    assert v[0] == 0 and set(v) == set(range(m))
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    assert set(x % t for x in v[:t]) == set(range(t))
    assert (v[q - 1], v[q], v[q + 1]) == (m - 1, m - q, 2 * q + 1)
    assert (v[q] - v[q - 1]) % m == (v[q + 1] - v[q]) % m == 1 - q + m

    positions = defaultdict(list)
    for i, x in enumerate(S[1:], 1):
        positions[x].append(i)
    assert len(positions) == m - 1 and 3 * q not in positions
    assert positions[0] == [1, m - 1]
    assert all(len(pos) == 1 for x, pos in positions.items() if x != 0)
    assert sum(len(pos) * (len(pos) - 1) // 2 for pos in positions.values()) == 1
    # Thus all zero-target fixed-gap bounds c_d <= d hold, but not full Costas.


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def check_odd_cubic(q):
    assert q >= 5 and prime(q)
    v = [3 * i * (i - 1) % q for i in range(1, q + 1)]
    S, s = [], 0
    for z in v:
        s = (s + z) % q
        S.append(s)
    assert v[0] == v[-1] == 0  # not a permutation
    assert all(v[q - 1 - i] == v[i] for i in range(q))  # zero reflection shift
    assert all(S[n - 1] == (n ** 3 - n) % q for n in range(1, q + 1))
    for h in range(1, q):
        assert len({(v[(i + h) % q] - v[i]) % q for i in range(q)}) == q
    chi = lambda x: 0 if x % q == 0 else (1 if pow(x % q, (q - 1) // 2, q) == 1 else -1)
    counts = Counter(S)
    N, D = q - chi(-3), 1 + chi(3)
    C2 = sum(k * (k - 1) // 2 for k in counts.values())
    C3 = sum(k * (k - 1) * (k - 2) // 6 for k in counts.values())
    assert (len(counts), C2, C3) == ((2 * q + chi(-3)) // 3, (N - D) // 2, (N - 3 * D) // 6)


if __name__ == '__main__':
    for q in range(3, 500, 2):
        check_near_maximum(q)
    for q in range(5, 150):
        if prime(q):
            check_odd_cubic(q)
    print('All near-maximum and odd-cubic finite consistency checks passed.')
