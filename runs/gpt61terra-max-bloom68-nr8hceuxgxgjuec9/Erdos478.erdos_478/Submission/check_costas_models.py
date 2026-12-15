#!/usr/bin/env python3
"""Finite sanity checks for CostasObstructions.md (the proofs are in the report)."""
from collections import Counter, defaultdict
from math import isqrt


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def collisions(S):
    occurrences = defaultdict(list)
    for i, x in enumerate(S[1:], 1):
        occurrences[x].append(i)
    gaps = Counter()
    for indices in occurrences.values():
        for k, i in enumerate(indices):
            for j in indices[k + 1:]:
                gaps[j - i] += 1
    return len(occurrences), sum(gaps.values()), gaps


def check_heavy_fiber_bound(v, S):
    """Finite check of (9c), requiring only a permutation and <=2 zero 2-sums."""
    m = len(v)
    assert len(S) == m + 1 and v[0] == 0 and len(set(v)) == m
    assert sum((v[i] + v[i + 1]) % m == 0 for i in range(m - 1)) <= 2
    counts = Counter(S[1:])
    C2 = sum(z * (z - 1) // 2 for z in counts.values())
    for K in {1, 2, max(1, isqrt(m)), max(1, round(m ** (2 / 3))), m}:
        heavy = [z for z in counts.values() if z > K]
        h = len(heavy)
        N = m + 4 + h * (h - 1)
        assert 8 * sum(z * z for z in heavy) <= N * N
        assert 16 * C2 <= N * N + 8 * K * m - 8 * m


def reflected(S, t):
    m = 2 * t
    S[m] = t
    for i in range(1, t):
        S[m - i] = ((i + 1) * t - S[i]) % m
    assert all((S[i] + S[m - i] - (i + 1) * t) % m == 0 for i in range(m + 1))
    return [(S[i] - S[i - 1]) % m for i in range(1, m + 1)]


def test_three_quarters(t):
    assert t % 2 == 0
    r, m = t // 2, 2 * t
    S = [0] * (m + 1)
    for k in range(r):
        S[2 * k + 1] = k
    for k in range(1, r + 1):
        S[2 * k] = t - k
    v = reflected(S, t)
    assert v[0] == 0 and len(set(v)) == m
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    image, C2, gaps = collisions(S)
    assert (image, C2) == (3 * m // 4, m // 4)
    assert all(z <= 1 for z in gaps.values())
    assert all(gaps[m - 4 * k - 1] == 1 for k in range(1, r))
    assert gaps[m - 2] == 1
    assert (v[2] - v[1]) % m == (v[t - 1] - v[t - 2]) % m


def test_odd_lags(t):
    assert t % 2 == 0 and t >= 6
    r, m = t // 2, 2 * t
    v = []
    for k in range(1, t + 1):
        f = int(k > r)
        v.extend([(k - 1 + t * f) % m, (t - k + t * f) % m])
    S = [0]
    for x in v:
        S.append((S[-1] + x) % m)
    assert len(set(v)) == m and v[0] == 0
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    assert all((S[i] + S[m - i] - (i + 1) * t) % m == 0 for i in range(m + 1))
    for h in range(1, m, 2):
        diffs = [(v[i + h] - v[i]) % m for i in range(m - h)]
        assert len(set(diffs)) == len(diffs)
    image, C2, gaps = collisions(S)
    assert (image, C2) == (t + 1, m * m // 16)
    assert (gaps[1], gaps[2], gaps[3], gaps[4]) == (0, 1, 1, t - 4)
    assert sum((v[i] + v[i + 1]) % m == 0 for i in range(m - 1)) == 1
    check_heavy_fiber_bound(v, S)
    assert (v[2] - v[0]) % m == (v[4] - v[2]) % m


def test_walecki(t):
    """Simpler odd-lag-only reflected permutation, with quadratic energy."""
    assert t >= 2
    m = 2 * t
    v = [a for k in range(1, t + 1) for a in ((1 - k) % m, k)]
    S = [0]
    for x in v:
        S.append((S[-1] + x) % m)
    assert v[0] == 0 and set(v) == set(range(m))
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    assert all(S[2 * k - 1] == 0 and S[2 * k] == k for k in range(1, t + 1))
    for h in range(1, m, 2):
        assert len({(v[i + h] - v[i]) % m for i in range(m - h)}) == m - h
    image, C2, _ = collisions(S)
    assert (image, C2) == (t + 1, t * (t - 1) // 2)
    assert sum((v[i] + v[i + 1]) % m == 0 for i in range(m - 1)) == t - 1
    if t >= 3:
        assert (v[2] - v[0]) % m == (v[4] - v[2]) % m


def test_cubic(q):
    assert prime(q) and q >= 5
    v = [3 * i * (i - 1) % q for i in range(1, q + 1)]
    S = [0]
    for x in v:
        S.append((S[-1] + x) % q)
    for h in range(1, q):
        assert len({(v[(i + h) % q] - v[i]) % q for i in range(q)}) == q
    chi = lambda x: (lambda z: -1 if z == q - 1 else z)(pow(x % q, (q - 1) // 2, q))
    N, D = q - chi(-3), 1 + chi(3)
    image, C2, _ = collisions(S)
    C3 = sum(z * (z - 1) * (z - 2) // 6 for z in Counter(S[1:]).values())
    assert (image, C2, C3) == ((2 * q + chi(-3)) // 3, (N - D) // 2, (N - 3 * D) // 6)


def test_gap_countermodel(m):
    assert m % 2 == 0
    t = m // 2
    q = next(i for i in range(isqrt(t - 2), 2, -1) if prime(i))
    L = t - q * q - 2
    assert 2 * q + L < t / 2
    S = [None] * (m + 1)
    S[0] = S[1] = 0
    for a in range(q):
        for b in range(q):
            S[2 + a * q + b] = 1 + q * (a % 2) + (b + a * a) % q
    for j in range(L):
        S[2 + q * q + j] = 2 * q + 1 + j
    S[t] = 0 if t % 2 else t // 2
    v = reflected(S, t)
    image, C2, gaps = collisions(S)
    assert all(n <= d for d, n in gaps.items())
    assert C2 >= q * (q - 1) ** 2 // 4
    assert image <= 6 * q + 3 * L + 3
    assert v[1] == v[2] == v[3] == 1  # not a permutation


def test_actual_prime(p):
    m, t = p - 1, (p - 1) // 2
    for g in range(2, p):
        powers = [pow(g, j, p) for j in range(m)]
        if len(set(powers)) == m:
            break
    logs = {x: j for j, x in enumerate(powers)}
    v = [logs[i] for i in range(1, p)]
    S = [0]
    for x in v:
        S.append((S[-1] + x) % m)
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    for h in range(1, m):
        assert len({(v[i + h] - v[i]) % m for i in range(m - h)}) == m - h
    _, C2, gaps = collisions(S)
    assert all(c <= d for d, c in gaps.items())
    r = Counter(S[1:])
    assert all(r[a] + r[(a + t) % m] == r[-a % m] + r[(t - a) % m] for a in range(m))
    # General full-Costas + reflection bounds from ModularCostasInvestigation.md.
    assert sum((v[i] + v[i + 1]) % m == 0 for i in range(m - 1)) <= 2
    check_heavy_fiber_bound(v, S)
    assert max(r.values()) <= min(len(r), (m + 4) // 3)
    if m >= 8:
        L = (m + 4) // 3
        assert 2 * C2 <= L * (m - L)
    for d in range(1, m, 2):
        assert gaps[d] <= (m - d + 3) // 4
        F = [(S[n + d] - S[n]) % m for n in range(m - d + 1)]
        assert F.count(0) == F.count(t)
        assert sum(F[n] in (0, t) and F[n + 1] in (0, t)
                   for n in range(len(F) - 1)) <= 1
    for H in {1, 2, max(1, isqrt(3 * m)), m}:
        assert 3 * H * H * (m + 2 * C2) <= (m + H - 1) * (3 * m * H + H ** 3 - H)


if __name__ == '__main__':
    for t in range(4, 102, 2):
        test_three_quarters(t)
    for t in range(6, 62, 2):
        test_odd_lags(t)
    for t in range(2, 80):
        test_walecki(t)
    for q in range(5, 150):
        if prime(q):
            test_cubic(q)
    for m in (2000, 10000, 20000):
        test_gap_countermodel(m)
    for p in range(5, 100):
        if prime(p):
            test_actual_prime(p)
    print('All finite consistency checks passed. These do not replace the proofs.')
