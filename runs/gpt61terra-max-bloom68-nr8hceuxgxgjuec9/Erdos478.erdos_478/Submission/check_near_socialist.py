#!/usr/bin/env python3
"""Finite sanity checks, not proofs, for NearInjectiveFactorialStructure.md.

Uses exact integer arithmetic for structural checks, plus floating-point
complex arithmetic for a Fourier triangle-inequality sanity check. Tests
Wilson orbits, parity quartets, the multigraph cut construction, all Costas
lags, and scaled affine-gap implications at small primes. No input file is
modified.
"""
from collections import Counter, defaultdict
from cmath import exp
from math import isqrt, pi


def primes_below(limit):
    return [n for n in range(3, limit) if all(n % d for d in range(2, isqrt(n) + 1))]


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = n * f[n - 1] % p
    return f


def orbit(a, p):
    b = pow(a, -1, p)
    return frozenset((a, (-a) % p, b, (-b) % p))


def affine_rep(a, p):
    if a == 0:
        return (0, 1)
    L = isqrt(p)
    if L * L < p:
        L += 1
    residues = sorted(((a * v) % p, v) for v in range(L + 1))
    j = min(range(L), key=lambda i: residues[i + 1][0] - residues[i][0])
    u = residues[j + 1][0] - residues[j][0]
    v = residues[j + 1][1] - residues[j][1]
    if v < 0:
        u, v = -u, -v
    assert 0 < v < p and (a * v - u) % p == 0
    return u, v


def prod(seq, p):
    z = 1
    for a in seq:
        z = z * a % p
    return z


def check_actual(p, full_costas=True):
    q = p - 1
    f = factorials(p)
    r = Counter(f[1:])
    D = q - len(r)
    B = {a for a in range(1, p) if r[a] != 1}
    assert len(B) <= 2 * D
    for a in range(1, p):
        b = pow(a, -1, p)
        assert r[a] + r[-a % p] == r[b] + r[-b % p]
    good = {a for a in range(1, p)
            if len(orbit(a, p)) == 4 and all(r[b] == 1 for b in orbit(a, p))}
    good_n = [n for n in range(1, p) if f[n] in good]
    assert len(good_n) == len(good) >= q - 4 * D - 4
    location = {a: n for n, a in enumerate(f[1:], 1) if r[a] == 1}
    sig = {n: location[-f[n] % p] for n in good_n}
    for n, m in sig.items():
        assert sig[m] == n and n != m and (n - m) % 2 == 0
        assert n != q and m != q
        assert len({n, m, q - n, q - m}) == 4
        assert sig[q - n] == q - m
        assert len({n % 2, m % 2, (q - n) % 2, (q - m) % 2}) == 1
        if n + 1 in sig:
            assert sig[n + 1] != m + 1
        if n + 2 in sig and sig[n + 2] == m + 2:
            assert n + m + 3 == p

    O = {orbit(a, p) for a in range(1, p)}
    bad = {v for v in O if len(v) != 4 or any(r[a] != 1 for a in v)}
    assert len(bad) <= D + 2
    color = {v: 0 for v in bad}
    for n in good_n:
        v = orbit(f[n], p)
        if v in color:
            assert color[v] == n % 2
        else:
            color[v] = n % 2
    uncut = sum(color[orbit(f[n], p)] == color[orbit(f[n + 1], p)]
                for n in range(1, q))
    assert uncut <= 8 * D + 8
    for n in range(1, q):
        if orbit(f[n], p) not in bad and orbit(f[n+1], p) not in bad:
            assert color[orbit(f[n], p)] != color[orbit(f[n + 1], p)]

    if p < 101:
        g = next(g for g in range(2, p) if len({pow(g, j, p) for j in range(q)}) == q)
        logs, z = {}, 1
        for j in range(q):
            logs[z] = j
            z = z * g % p
        for j in range(q):
            values = [exp(2j * pi * j * k / q) for k in range(q)]
            H = sum((1-2*color[orbit(a, p)]) * values[logs[a]] for a in range(1,p))
            S = sum((-1)**n * values[logs[f[n]]] for n in range(1,p))
            assert abs(H-S) <= 10*D + 8 + 1e-7

    if full_costas:
        for h in range(1, q):
            # Values are multiplicative representatives of the discrete-log differences.
            diffs = [(i + h) * pow(i, -1, p) % p for i in range(1, q - h + 1)]
            assert len(diffs) == len(set(diffs))
            sums = [(i * (i + h)) % p for i in range(1, q - h + 1)]
            for i in range(len(sums)):
                for j in range(i + 1, len(sums)):
                    assert (sums[i] == sums[j]) == ((i+1) + (j+1) + h == p)
    return len(good_n)


def check_scaled_affine(p):
    f = factorials(p)
    invf = [pow(a, -1, p) for a in f]
    nmaps = npairs = 0
    for a in range(p):
        u, v = affine_rep(a, p)
        M = abs(u) + v
        K = 1
        while (K + 1) ** 3 * M <= p:
            K += 1
        if M * K >= p:
            continue
        for b in range(p):
            if a == 1 and b == 0:
                continue
            groups = []
            all_ratios = Counter()
            for t in range(p):
                tag = (v * t // p, (u * t + b) // p)
                if not groups or groups[-1][0] != tag:
                    groups.append((tag, defaultdict(list)))
                x, y = v * t % p, (u * t + b) % p
                lam = f[y] * invf[x] % p
                groups[-1][1][lam].append(t)
                all_ratios[lam] += 1
            assert len(groups) <= M + 1
            bound = M + 1 + p // (K + 1) + M * K * (K + 1) // 2
            assert max(all_ratios.values()) <= bound
            for _, by_lambda in groups:
                for positions in by_lambda.values():
                    for z, z2 in zip(positions, positions[1:]):
                        d = z2 - z
                        if d > K:
                            continue
                        x, y = v * z % p, (u * z + b) % p
                        P = prod((x + j for j in range(1, v*d + 1)), p)
                        if u > 0:
                            assert P == prod((y + j for j in range(1, u*d + 1)), p)
                        elif u == 0:
                            assert P == 1
                        else:
                            assert P * prod((y - j for j in range(-u*d)), p) % p == 1
                        npairs += 1
            nmaps += 1
    return nmaps, npairs


def finite_lag_one_model():
    q, t = 28, 14
    s = [0, 0, 20, 19, 6, 17, 13, 3, 24, 26, 10, 5, 27, 16, 7,
         12, 15, 23, 4, 2, 18, 25, 1, 11, 8, 9, 22, 0, 14]
    v = [(s[i] - s[i-1]) % q for i in range(1, q + 1)]
    assert all((s[i] + s[q-i] - (i+1)*t) % q == 0 for i in range(q + 1))
    assert len(set(s[1:])) == q - 1 and len(set(v)) == q
    assert len({(v[i+1]-v[i]) % q for i in range(q-1)}) == q - 1
    assert all(sum(s[n] == s[n+h] for n in range(1, q-h+1)) <= h
               for h in range(1, q))
    assert (v[2+2]-v[2]) % q == (v[6+2]-v[6]) % q == 12


if __name__ == '__main__':
    ps = primes_below(101)
    good = sum(check_actual(p) for p in ps)
    for p in (101, 1009, 10009):
        good += check_actual(p, False)
    maps = pair_checks = 0
    for p in primes_below(53):
        x, y = check_scaled_affine(p)
        maps += x
        pair_checks += y
    finite_lag_one_model()
    print(f'actual factorial/orbit checks: {len(ps)+3} primes, {good} good indices')
    print(f'scaled affine checks: {maps} maps, {pair_checks} short-gap implications')
    print('finite q=28 lag-one/full-Costas distinction: verified')
