#!/usr/bin/env python3
"""Exact finite checks for GlobalCollisionInvestigation478.md.

All factorials use the *numeric* multiplier order 1,2,...,p-1.  The checks
are not a proof of an asymptotic or of the projective intersection lemma.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd, isqrt


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for x in range(2, isqrt(n) + 1):
        if sieve[x]:
            sieve[x*x:n+1:x] = b"\x00" * ((n - x*x) // x + 1)
    return [x for x in range(2, n + 1) if sieve[x]]


def polys(p):
    """P[d][x] = product_{j=1}^d (x+j) modulo p."""
    P = [[1] * p for _ in range(p)]
    for d in range(1, p):
        for x in range(p):
            P[d][x] = P[d - 1][x] * (x + d) % p
    return P


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    return f


def chi(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def exact_geometry_checks():
    checks = 0
    tight = []
    for p in primes_upto(97):
        if p < 5:
            continue
        P = polys(p)
        for h in range(1, p):
            for r in range(1, p - h):
                signatures = Counter((P[h][x], P[r][(x + h) % p])
                                     for x in range(p))
                pairs = sum(v * (v - 1) // 2 for v in signatures.values())
                cap = ((h - 1) * (r - 1) - (gcd(h, r) - 1)) // 2
                assert pairs <= cap, (p, h, r, pairs, cap)
                checks += 1
                if h > 1 and r > 1 and cap > 0 and pairs == cap and len(tight) < 6:
                    tight.append((p, h, r, pairs))
    print("field-curve signature checks:", checks, "tight examples:", tight)


def all_target_triples():
    primes_checked = 0
    triples_checked = 0
    for p in primes_upto(101):
        if p < 5:
            continue
        P = polys(p)
        counts = Counter()
        for d in range(1, p):
            fibres = defaultdict(list)
            for x in range(p - d):
                a = P[d][x]
                assert a != 0
                fibres[a].append(x)
            pairs2 = 0
            for row in fibres.values():
                root_set = set(row)
                for x in row:
                    if x + 2 in root_set:
                        assert d % 2 == 0 and x == (p - d - 3) // 2
                        assert len(row) % 2 == 0
                        pairs2 += 1
                for x, y, z in combinations(row, 3):
                    h, r = y - x, z - y
                    if h == 2:
                        assert d % 2 == 0 and x >= r
                        assert P[d][x - r] == P[d][x]
                    counts[(h, r)] += 1
                    triples_checked += 1
            assert pairs2 == int(d % 2 == 0 and d <= p - 3), (p, d, pairs2)
        for (h, r), actual in counts.items():
            cap = ((h - 1) * (r - 1) - (gcd(h, r) - 1)) // 2
            assert actual <= cap, (p, h, r, actual, cap)
        for W in range(4, min(p, 21)):
            actual = sum(v for (h, r), v in counts.items() if h + r <= W)
            assert 2 * actual <= comb(W, 4), (p, W, actual)
        primes_checked += 1
    print("all-target triple checks:", primes_checked, "primes,", triples_checked, "triples")

    p, d = 19, 10
    P = polys(p)
    assert [P[d][x] for x in (3, 5, 8)] == [9, 9, 9]
    print("sharp geometry example: p=19, d=10, starts 3,5,8, target 9")


def cross_gap_checks():
    """Check same-target intersections and the ordered-factor identity."""
    checks = 0
    for p in primes_upto(31):
        if p < 5:
            continue
        f = factorials(p)
        invf = [pow(z, -1, p) for z in f]
        fibres = [None]
        for d in range(1, p):
            by_target = defaultdict(set)
            for x in range(p - d):
                by_target[f[x + d] * invf[x] % p].add(x)
            fibres.append(by_target)
        for d in range(1, p):
            for e in range(1, p):
                for h in range(p):
                    k = e + h - d
                    if not (0 <= k < p) or h == k == 0:
                        continue
                    cap = max(h, k) if h != k else h - 1
                    for a, starts in fibres[d].items():
                        other = fibres[e].get(a, set())
                        matches = [x for x in starts if x + h in other]
                        assert len(matches) <= cap, (p, d, e, h, k, a, matches)
                        for x in matches:
                            left = f[x + h] * invf[x] % p
                            right = f[x + d + k] * invf[x + d] % p
                            assert left == right
                        checks += bool(matches)
    print("nonempty cross-gap/target intersections checked:", checks)


def simultaneous_sharpness_checks():
    """Check saturation for all spacings h+r<=W, using numeric factorials."""
    for p, W, expected in ((19, 5, 2), (101, 6, 5), (1039, 7, 15)):
        P = [[1] * p for _ in range(W + 1)]
        for d in range(1, W + 1):
            for x in range(p):
                P[d][x] = P[d - 1][x] * (x + d) % p
        f = factorials(p)
        invf = [pow(z, -1, p) for z in f]
        total = 0
        for h in range(1, W):
            for r in range(1, W - h + 1):
                by_signature = defaultdict(list)
                for x in range(p - h - r):
                    by_signature[(P[h][x], P[r][x + h])].append(x)
                count = 0
                for row in by_signature.values():
                    for x, y in combinations(row, 2):
                        # d=y-x; compare P_d at all three actual starts.
                        a = f[y] * invf[x] % p
                        assert a != 0
                        assert all(f[y + s] * invf[x + s] % p == a
                                   for s in (h, h + r))
                        count += 1
                numerator = (h - 1) * (r - 1) - (gcd(h, r) - 1)
                assert numerator % 2 == 0
                assert count == numerator // 2, (p, W, h, r, count, numerator)
                total += count
        correction = sum(gcd(h, r) - 1 for h in range(1, W)
                         for r in range(1, W - h + 1))
        assert total == (comb(W, 4) - correction) // 2 == expected
        print("simultaneous all-target sharpness:", p, W, total)


def saturated_roots():
    p, K = 449, 4
    P = polys(p)
    expected = {2: [164, 282], 3: [54, 192, 197],
                4: [18, 68, 376, 426]}
    for d, roots in expected.items():
        actual = [x for x in range(p) if P[d][x] == 1]
        assert actual == roots, (d, actual)
    all_roots = [0] + [x for roots in expected.values() for x in roots]
    assert all(min((x-y) % p, (y-x) % p) > K
               for x, y in combinations(all_roots, 2))
    print("p=449 split/disjoint/K-separated example:", expected)


def collision_statistics(p):
    q = p - 1
    f = factorials(p)
    buckets = defaultdict(list)
    for n in range(1, p):
        buckets[f[n]].append(n)
    counts = [0] * q
    C = C3 = B = even_interior = central = 0
    for row in buckets.values():
        n = len(row)
        C += n * (n - 1) // 2
        C3 += n * (n - 1) * (n - 2) // 6
        for x, y in combinations(row, 2):
            counts[y - x] += 1
            if (x + y) % 2 == 0:
                if y < q:
                    even_interior += 1
                if x + y == q:
                    central += 1
                if x + y < q:
                    B += 1
    Q = sum(v * (v - 1) // 2 for v in counts)
    assert 2 * B == even_interior - central
    assert 2 * B <= C and Q >= B
    levels = Counter(counts[1:])
    k = 0
    for t in range(max(counts), 0, -1):
        k += levels[t]
        assert k <= p
        assert (k * t)**2 <= 4 * p**3
        assert k * t**5 <= 7**5 * p**4
    assert (6 * Q)**8 <= (15 + 16 * 7**5)**8 * p**17
    assert C * C <= (q - 1) * (C + 2 * Q)
    assert C * C <= (q - 1) * (2 * C + 2 * (Q - B))

    Ah = {}
    for h in (1, 2, 3):
        seen = Counter()
        for x in range(1, q - h + 1):
            seen[(f[x], f[x + h])] += 1
        Ah[h] = sum(v * (v - 1) // 2 for v in seen.values())
    assert Ah[1] == 0
    refl2 = sum(f[x] == f[q - 2 - x]
                for x in range(1, q - 1)
                if x < q - 2 - x)
    assert Ah[2] == refl2
    assert 2 * Ah[3] <= p - chi(-3, p) - 1 - chi(3, p)

    # Apply the exact box inequality to high-collision gap level sets.
    for threshold in (2, 3, 5, 7, 11, 17):
        ds = [d for d in range(1, q) if counts[d] >= threshold]
        if not ds:
            continue
        N = sum(p - d for d in ds)
        W = ceil_fifth_root(N)
        boxes = sum((p - d + W - 1) // W for d in ds)
        S = sum(counts[d] for d in ds)
        assert max(S - 2 * boxes, 0)**3 <= 3 * boxes**2 * comb(W - 1, 4)
    return C, Q, B, Q - B, C3, Ah


def examples_and_table():
    f = factorials(31)
    assert f[12] == f[16] == 16 and f[14] == f[18] == 29
    assert collision_statistics(31)[-1][2] >= 1
    print("nonempty A_2 example: p=31, (f_12,f_14,f_16,f_18)=(16,29,16,29)")
    print("p C2 Q B Q_nonref C3 A1 A2 A3")
    for p in (101, 1009, 10007, 100003, 1000003):
        C, Q, B, V, C3, ah = collision_statistics(p)
        print(p, C, Q, B, V, C3, ah[1], ah[2], ah[3])


def check_singleton_example():
    p = 101
    f = factorials(p)
    assert f[18] == f[21] == f[23] == 26
    print("common-root example: 18!, 21!, 23! = 26 (mod 101)")


def ceil_fifth_root(n):
    lo, hi = 0, 1
    while hi**5 < n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**5 >= n:
            hi = mid
        else:
            lo = mid
    return hi


def arbitrary_target_l1_checks():
    print("p all-gap-max H prefix-max L tail-max")
    for p in (101, 449, 1009, 5003):
        f = factorials(p)
        inv = [pow(z, -1, p) for z in f]
        maxima = []
        for d in range(1, p):
            counts = Counter(f[x + d] * inv[x] % p for x in range(p - d))
            rho = max(counts.values())
            maxima.append(rho)
            K = max(1, round((p - d)**(1/3)))
            assert rho <= 1 + (p - d - 1) // (K + 1) + K * (K - 1) // 2
        H = round(p**0.75)
        L = round(p**0.5)
        for ds in (range(1, p), range(1, H + 1), range(p - L, p)):
            N = sum(p - d for d in ds)
            W = ceil_fifth_root(N)
            B = sum((p - d + W - 1) // W for d in ds)
            S = sum(maxima[d - 1] for d in ds)
            assert max(S - 2 * B, 0)**3 <= 3 * B**2 * comb(W - 1, 4)
        print(p, sum(maxima), H, sum(maxima[:H]), L, sum(maxima[-L:]))


if __name__ == "__main__":
    exact_geometry_checks()
    all_target_triples()
    cross_gap_checks()
    simultaneous_sharpness_checks()
    saturated_roots()
    check_singleton_example()
    arbitrary_target_l1_checks()
    examples_and_table()
    print("all checks passed")
