#!/usr/bin/env python3
"""Exact checks for TwistedFactorialConcentration478.md. No external modules.

These are finite consistency checks, not proofs of asymptotic statements.
"""
import cmath
import itertools
import math
from collections import Counter
from fractions import Fraction


def primes_to(N):
    return [n for n in range(3, N + 1, 2)
            if all(n % d for d in range(3, math.isqrt(n) + 1, 2))]


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mu(n):
    v = 0
    for d in range(2, n + 1):
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            v += 1
            if n == 1:
                break
    return (-1) ** v


def primitive_root(p):
    q = p - 1
    return next(g for g in range(2, p)
                if all(pow(g, q // r, p) != 1 for r in divisors(q)
                       if r > 1 and all(r % d for d in range(2, math.isqrt(r) + 1))))


def bezout_list(q, hs):
    def egcd(a, b):
        if not b:
            return (a, 1, 0)
        g, x, y = egcd(b, a % b)
        return (g, y, x - (a // b) * y)
    g, coeff = q, []
    for h in hs:
        g2, s, t = egcd(g, h)
        coeff = [s * x for x in coeff] + [t]
        g = g2
    return g, coeff


def root_count_bezout(p, edges):
    """edges are (h,beta); return count for a^h = beta."""
    q = p - 1
    if not edges:
        return q
    g, u = bezout_list(q, [h for h, b in edges])
    B = 1
    for v, (_, b) in zip(u, edges):
        B = B * pow(b, v, p) % p
    if pow(B, q // g, p) != 1:
        return 0
    if any(pow(B, h // g, p) != b for h, b in edges):
        return 0
    return g


def data_for(p):
    q = p - 1
    fact = [1] * (q + 1)
    for n in range(1, q + 1):
        fact[n] = fact[n - 1] * n % p
    ifact = [pow(x, -1, p) for x in fact]
    beta = {(h, n): ((-1 if (h - n + 1) % 2 else 1)
                    * ifact[n] * ifact[h - n]) % p
            for h in range(1, q) for n in range(1, h + 1)}
    hist, Cs, supports = {}, {}, {}
    for a in range(1, p):
        hh = [0] * p
        f = 1
        for n in range(1, q + 1):
            f = f * a * n % p
            hh[f] += 1
        hist[a] = hh
        Cs[a] = [sum(math.comb(v, j) for v in hh) for j in range(1, 5)]
        supports[a] = sum(v != 0 for v in hh)
    return fact, beta, hist, Cs, supports


def check_exact_primes():
    npr = 0
    for p in primes_to(61):
        q = p - 1
        fact, beta, hist, Cs, support = data_for(p)
        for h in range(1, q):
            for n in range(1, h):
                assert beta[h, h - n] == (-1 if h % 2 else 1) * beta[h, n] % p
        for a in range(1, p):
            b = p - a
            for x in range(1, p):
                xx = (-pow(x, -1, p)) % p
                assert hist[a][x] == hist[b][xx] - (x == 1) + (x == p - 1)
                assert (hist[a][x] + hist[a][p - x]
                        == hist[a][pow(x, -1, p)] + hist[a][-pow(x, -1, p) % p])
            assert abs(support[a] - support[b]) <= 1
            assert Cs[a][1] - Cs[b][1] == hist[a][p - 1] - hist[a][1] - 1
            c_by_h = [sum(pow(a, h, p) == beta[h, n] for n in range(1, h + 1))
                      for h in range(1, q)]
            assert sum(c_by_h) == Cs[a][1]
            # h=q-2 means original gap 2; p=3 has no such gap.
            if q >= 3:
                c2 = c_by_h[q - 2 - 1]
                t = (a * a + 4) % p
                lam = 0 if t == 0 else (1 if pow(t, q // 2, p) == 1 else -1)
                assert c2 == 1 + lam - (2 * a * a % p == 1)
        if q >= 3:
            lam2 = 1 if pow(2, q // 2, p) == 1 else -1
            # Average c_2 = 1 - (3+lambda(2))/q.
            s2 = sum(sum(pow(a, q - 2, p) == beta[q - 2, n]
                         for n in range(1, q - 1)) for a in range(1, p))
            assert s2 == q - 3 - lam2
        npr += 1
    return npr


def check_root_systems_and_moments():
    checks = 0
    for p in [5, 7, 11, 13, 17, 19]:
        q = p - 1
        _, beta, hist, Cs, support = data_for(p)
        E = [(h, beta[h, n]) for h in range(1, q) for n in range(1, h + 1)]
        masks = []
        for h, b in E:
            mask = sum(1 << (a - 1) for a in range(1, p) if pow(a, h, p) == b)
            masks.append(mask)
            assert mask.bit_count() == root_count_bezout(p, [(h, b)])
        # Check all pairs; full triples for the smaller examples.
        for i, e in enumerate(E):
            for j, f in enumerate(E):
                count = (masks[i] & masks[j]).bit_count()
                assert count == root_count_bezout(p, [e, f])
                checks += 1
        for r in (1, 2, 3):
            if r == 3 and p > 13:
                continue
            s = 0
            for inds in itertools.product(range(len(E)), repeat=r):
                mask = (1 << q) - 1
                for i in inds:
                    mask &= masks[i]
                s += mask.bit_count()
            assert s == sum(Cs[a][1] ** r for a in range(1, p))
        # Independently check the root-of-unity Fourier normalization.
        if p in (7, 11, 13):
            gamma = primitive_root(p)
            logs = {pow(gamma, t, p): t for t in range(q)}
            for r in (1, 2, 3):
                for seed in range(12):
                    edges = [E[(seed*17 + i*(seed+7)) % len(E)] for i in range(r)]
                    fourier = 0j
                    for u in itertools.product(range(q), repeat=r):
                        if sum(v*h for v, (h, _) in zip(u, edges)) % q == 0:
                            phase = -sum(v*logs[b] for v, (_, b) in zip(u, edges))
                            fourier += cmath.exp(2j*math.pi*phase/q) / q**r
                    assert abs(fourier - root_count_bezout(p, edges)/q) < 1e-7
        # Every j-set is converted to j-1 beta equations at its minimum.
        for j in range(2, min(4, q) + 1):
            total = 0
            for T in itertools.combinations(range(1, q + 1), j):
                n = T[0]
                edges = [(q - (v - n), beta[q - (v - n), n]) for v in T[1:]]
                count = root_count_bezout(p, edges)
                actual = sum(all(pow(a, h, p) == b for h, b in edges)
                             for a in range(1, p))
                assert count == actual
                total += count
            assert total == sum(Cs[a][j - 1] for a in range(1, p))
        for a in range(1, p):
            alt = sum((-1) ** (j - 1) * sum(math.comb(v, j) for v in hist[a])
                      for j in range(1, q + 1))
            assert alt == support[a]
    # Pairwise elimination by itself misses the power-subgroup condition.
    p = 7
    assert pow(3, 2, p) == 2
    assert pow(3, 2, p) == 2  # beta_2 = beta_1^(4/2)
    assert root_count_bezout(p, [(2, 3), (4, 2)]) == 0
    return checks


def check_coset_and_energy():
    checks = 0
    for p in [5, 7, 11, 13, 17, 19, 23, 31, 43]:
        q = p - 1
        g = primitive_root(p)
        _, beta, _, Cs, _ = data_for(p)
        logs = {pow(g, t, p): t for t in range(q)}
        factlog = [0] * (q + 1)
        for n in range(1, q + 1):
            factlog[n] = (factlog[n - 1] + logs[n]) % q
        for s in divisors(q):
            Q = q // s
            for b in range(s):
                aa = [pow(g, b + s*t, p) for t in range(Q)]
                total_actual = sum(Cs[a][1] for a in aa)
                numerator = 0
                for e in divisors(Q):
                    ds = [d for d in range(1, q) if math.gcd(d, Q) == e]
                    groupD = 0
                    for d in ds:
                        h = q - d
                        idx = s * e
                        R = sum((logs[beta[h, n]] - h*b) % idx == 0
                                for n in range(1, h + 1))
                        numerator += e * R  # sum_{a in coset} c_d(a)
                        groupD += idx * R - (q - d)
                    # Independent Fourier/energy + Möbius formula for the signed error.
                    rhs = 0.0
                    for ell in divisors(Q // e):
                        mob = mu(ell)
                        if not mob:
                            continue
                        m = e * ell
                        for z in range(q // (s*e), q, q // (s*e)):
                            buckets = [0j] * m
                            for n in range(1, q + 1):
                                angle = 2j * math.pi * z * (b*n + factlog[n]) / q
                                buckets[n % m] += cmath.exp(angle)
                            energy = sum(abs(w) ** 2 for w in buckets)
                            rhs += mob * (energy - q) / 2
                    assert abs(rhs - groupD) < 1e-6 * (1 + abs(groupD)), (p, s, b, e, rhs, groupD)
                    checks += 1
                assert numerator == total_actual, (p, s, b, numerator, total_actual)
    return checks


def check_subgroup_ratios():
    checks = 0
    for p in [11, 17, 23, 31, 43, 61]:
        q = p - 1
        g = primitive_root(p)
        logs = {pow(g, t, p): t for t in range(q)}
        for K in range(3, min(6, p // 3 + 1)):
            for d in range(K, p - K + 1):
                for h in range(1, K):
                    for k in range(h + 1, K):
                        ratios = []
                        for x in range(p):
                            prod0 = prod1 = 1
                            r_h = None
                            for j in range(1, k + 1):
                                prod0 = prod0 * (x + j) % p
                                prod1 = prod1 * (x + d + j) % p
                                if j == h and prod0 and prod1:
                                    r_h = prod1 * pow(prod0, -1, p) % p
                            if prod0 and prod1:
                                assert r_h is not None
                                r_k = prod1 * pow(prod0, -1, p) % p
                                ratios.append((x, r_h, r_k))
                        for e in divisors(q):
                            if e == 1:
                                continue
                            hits = sum(logs[rh] % e == 0 and logs[rk] % e == 0
                                       for _, rh, rk in ratios)
                            fourier = 0j
                            bound = (2*k - 1)*math.sqrt(p) + 2*k
                            for u in range(e):
                                for v in range(e):
                                    sm = sum(cmath.exp(2j*math.pi*(u*logs[rh] + v*logs[rk])/e)
                                             for _, rh, rk in ratios)
                                    if u or v:
                                        assert abs(sm) <= bound + 1e-8, (p, d, h, k, e, u, v, abs(sm), bound)
                                    fourier += sm / (e*e)
                            assert abs(fourier - hits) < 1e-7
                            assert abs(hits - len(ratios)/(e*e)) <= bound + 1e-8
                            checks += 1
    return checks


def check_wilson_model():
    # Exhaust all independent Wilson half-words for p=7 and p=11.
    checked = 0
    for p in [7, 11]:
        q, m = p - 1, (p - 1) // 2
        midval = next(x for x in range(1, p) if x*x % p == (-1 if (m+1) % 2 else 1) % p)
        generic = [x for x in range(1, p) if x*x % p not in (1, p-1)]
        tables = {(a, x): Counter() for a in range(1, p) for x in generic}
        for seeds in itertools.product(range(1, p), repeat=m - 1):
            X = [0] * (q + 1)
            X[0], X[q], X[m] = 1, p-1, midval
            for n, z in enumerate(seeds, start=1):
                X[n] = z
                X[q-n] = (-1 if (n+1) % 2 else 1) * pow(z, -1, p) % p
            for a in range(1, p):
                hh = Counter(pow(a, n, p) * X[n] % p for n in range(1, q + 1))
                for x in generic:
                    tables[a, x][hh[x]] += 1
            checked += 1
        for table in tables.values():
            for j in range(m):
                expected = math.comb(m-1, j) * 2**j * (q-2)**(m-1-j)
                assert table[j] == expected, (p, j, table[j], expected)
    return checked


def check_synthetic_countermodel():
    """Permutation + Wilson can fail support and pair moments on a whole subgroup."""
    checked = 0
    samples = []
    M = 65
    for p in [131, 521, 911]:
        q, m = p - 1, (p - 1) // 2
        assert q % (2*M) == 0
        g = primitive_root(p)
        u = [0] * (q + 1)
        for n in range(1, m + 1):
            u[n] = pow(g, n + 32, p)
            u[q + 1 - n] = -u[n] % p
        assert set(u[1:]) == set(range(1, p))
        X = [1] * (q + 1)
        for n in range(1, q + 1):
            X[n] = X[n - 1] * u[n] % p
        assert X[1] != 1  # This is not the factorial word.
        assert all(X[n] * X[q-n] % p == (-1 if (n+1) % 2 else 1) % p
                   for n in range(q + 1))
        logs = {pow(g, t, p): t for t in range(q)}
        rho = Counter((r*r*pow(2, -1, M)) % M for r in range(M))
        assert len(rho) == 21 and sum(v*v for v in rho.values()) == 225
        subgroup = [pow(g, t, p) for t in range(0, q, M)]
        assert 1 in subgroup and p-1 in subgroup
        for a in subgroup:
            values = [pow(a, n, p) * X[n] % p for n in range(1, q + 1)]
            freq = Counter(values)
            proj = Counter(logs[x] % M for x in values)
            assert proj == Counter({r: (q//M)*v for r, v in rho.items()})
            support = len(freq)
            c2 = sum(v*(v-1)//2 for v in freq.values())
            assert 65*support <= 21*q and 13*c2 >= 16*q
            charsum = sum(cmath.exp(2j*math.pi*logs[x]/5) for x in values)
            assert abs(abs(charsum) - q/math.sqrt(5)) < 1e-7*q
            if a == 1:
                samples.append((p, support, c2))
            checked += 1
    return checked, samples


if __name__ == '__main__':
    npr = check_exact_primes()
    roots = check_root_systems_and_moments()
    cosets = check_coset_and_energy()
    ratios = check_subgroup_ratios()
    models = check_wilson_model()
    bad, samples = check_synthetic_countermodel()
    print(f'PASS: exact twist/Wilson/binomial checks for {npr} odd primes <=61')
    print(f'PASS: {roots} ordered two-edge Bezout systems; raw moments through order 3 on selected primes')
    print(f'PASS: {cosets} coset/gcd/character-energy identities')
    print(f'PASS: {ratios} two-ratio character expansions and Weil-bound checks')
    print(f'PASS: {models} Wilson half-words exhausted; generic fibres are exactly binomial')
    print(f'PASS: {bad} synthetic bad-subgroup twists; (p,support,C2) at a=1: {samples}')
