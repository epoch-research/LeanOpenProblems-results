#!/usr/bin/env python3
"""Finite consistency checks for IndependentIncidenceResultants.md.

These calculations are sanity checks, not proofs of asymptotic statements.
The incidence and prime-ideal theorems used in the note are external inputs.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import ceil, comb, factorial, gcd, log
from random import Random

from sympy import (
    Poly, discriminant, div, divisors, primerange, primitive_root, prod,
    resultant, symbols,
)

rng = Random(4782026)


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    return f


def incidence_identity(p, B, alpha=1):
    B = set(B)
    k = len(B)
    if not k:
        return None
    S = {pow(b, -1, p) for b in B}
    representations = Counter((b * b * x + alpha * b) % p for b in B for x in S)
    count = sum(representations[z] for z in B)
    energy = sum(v * v for v in representations.values())

    lines = Counter()
    for b in B:
        for c in B:
            ci = pow(c, -1, p)
            lines[((b * ci) ** 2 % p, alpha * (b - c) * ci * ci % p)] += 1
    assert lines[(1, 0)] == k
    assert all(w <= 2 for line, w in lines.items() if line != (1, 0))
    off = [line for line in lines if line != (1, 0)]
    assert len(off) >= k * (k - 1) // 2
    reconstructed = sum(
        w * sum((u * x + v) % p in S for x in S)
        for (u, v), w in lines.items()
    )
    assert energy == reconstructed
    assert count * count <= k * energy
    return count / k ** (15 / 8)


def check_incidence():
    cases = 0
    max_ratio = 0.0
    for p in [3, 5, 7, 11, 13]:
        for mask in range(1, 1 << (p - 1)):
            B = [j + 1 for j in range(p - 1) if (mask >> j) & 1]
            ratio = incidence_identity(p, B)
            max_ratio = max(max_ratio, ratio)
            cases += 1
    for p in [17, 31, 101, 127]:
        for _ in range(24):
            k = rng.randrange(1, p)
            B = rng.sample(range(1, p), k)
            for alpha in [1, p - 1]:
                ratio = incidence_identity(p, B, alpha)
                max_ratio = max(max_ratio, ratio)
                cases += 1
    print('incidence identities:', cases, 'sets/parameters; sample max T/k^(15/8)=', round(max_ratio, 6))


def check_factorial_intervals():
    cases = 0
    for p in primerange(3, 50):
        f = factorials(p)
        inv = [0] + [pow(i, -1, p) for i in range(1, p)]
        for left in range(p):
            for right in range(left + 2, p):
                B = set(f[left:right + 1])
                pairs = set()
                for n in range(left + 1, right):
                    b, x = f[n], inv[f[n - 1]]
                    assert b in B and x in {inv[a] for a in B}
                    assert b * x % p == n
                    assert (b * b * x + b) % p == f[n + 1]
                    pairs.add((b, x))
                assert len(pairs) == right - left - 1
                cases += 1
    print('factorial-interval embeddings:', cases)


def check_single_gap():
    cases = 0
    for p in primerange(3, 150):
        f = factorials(p)
        inv = [pow(x, -1, p) for x in f]
        for h in range(1, p):
            N = p - h
            fibres = defaultdict(list)
            for n in range(N):
                a = f[n + h] * inv[n] % p
                fibres[a].append(n)
            K = max(1, ceil(N ** (1 / 3)))
            for roots in fibres.values():
                differences = Counter(b - a for a, b in combinations(roots, 2))
                assert all(v <= gap - 1 for gap, v in differences.items())
                assert len(roots) <= ceil(N / (K + 1)) + K * (K - 1)
                cases += 1
    print('singleton gap-fibre and spacing checks:', cases)


def check_resultants():
    X = symbols('X')
    H = 8
    F = {d: Poly(prod(X + j for j in range(1, d + 1)) - 1, X) for d in range(1, H + 1)}
    R = {}
    for d in range(1, H):
        for e in range(d + 1, H + 1):
            r = int(resultant(F[d], F[e]))
            assert r != 0
            assert abs(r) <= 2 ** d * (2 * H + 1) ** (d * (e - d))
            R[d, e] = r
    assert R[3, 5] == -101
    cases = 0
    for p in primerange(H + 1, 500):
        f = factorials(p)
        for n in range(p):
            for d in range(1, H):
                if n + d >= p or f[n] != f[n + d]:
                    continue
                for e in range(d + 1, H + 1):
                    if n + e < p and f[n] == f[n + e]:
                        assert R[d, e] % p == 0
                        cases += 1
    f = factorials(101)
    assert f[18] == f[21] == f[23] == 26
    f = factorials(23)
    roots = {
        h: [n for n in range(p23 - h) if f[n] == f[n + h]]
        for p23 in [23] for h in range(3, 22, 2)
    }
    assert sum(map(len, roots.values())) == 8
    assert 23 - len(set(f)) == 7
    print('resultants:', len(R), 'pairs; witnessed triple coincidences:', cases)
    print('  p=101: 18!=21!=23!=26 mod 101; p=23: odd-gap roots 8 > 23-|A|=7')


def check_character_convolution():
    cases = 0
    for p in [3, 5, 7, 11, 13]:
        q = p - 1
        for r in range(1, min(3, q) + 1):
            for ds in combinations(range(q), r):
                if r < 3 or p <= 7:
                    vectors = product(range(q), repeat=r)
                else:
                    vectors = [tuple(rng.randrange(q) for _ in range(r)) for _ in range(48)]
                for es in vectors:
                    if not any(es):
                        continue
                    for length in range(1, min(p, 5)):
                        multiplicity = [0] * p
                        for d, e in zip(ds, es):
                            for shift in range(1, length + 1):
                                multiplicity[(d + shift) % p] = (multiplicity[(d + shift) % p] + e) % q
                        assert any(multiplicity), (p, ds, es, length)
                        cases += 1
    print('non-perfect-power convolution tests:', cases)


def check_shift_cocycle():
    cases = 0
    for p in [31, 101, 251]:
        q = p - 1
        g = int(primitive_root(p))
        logs = [0] * p
        v = 1
        for j in range(q):
            logs[v] = j
            v = v * g % p
        f = factorials(p)
        for _ in range(1000):
            r = rng.randrange(1, 5)
            ds = sorted(rng.sample(range(q - 5), r))
            es = [rng.randrange(q) for _ in range(r)]
            if not any(es):
                continue
            last = q - ds[-1] - 4
            if last < 1:
                continue
            n = rng.randrange(1, last + 1)
            u = rng.randrange(0, 3)
            s = rng.randrange(u + 1, 5)
            assert n + ds[-1] + s <= q
            lhs = sum(e * (logs[f[n + d + s]] - logs[f[n + d + u]])
                      for d, e in zip(ds, es)) % q
            rhs = sum(e * logs[n + d + j]
                      for d, e in zip(ds, es) for j in range(u + 1, s + 1)) % q
            assert lhs == rhs
            cases += 1
    print('shifted-factorial character cocycles:', cases)


def check_galois_degree_family():
    X = symbols('X')
    cases = [
        (3, 14, X ** 3 + X + 1),
        (11, 14, X ** 3 + X ** 2 + 1),
        (13, 30, X ** 4 + X ** 3 + 1),
        (17, 30, X ** 4 + X ** 3 + X ** 2 + X + 1),
    ]
    checked = 0
    for n0, modulus, expression in cases:
        divisor = Poly(expression, X, modulus=2)
        assert divisor.is_irreducible
        linear = Poly(X + 1, X, modulus=2)
        quadratic = Poly(X * X + X, X, modulus=2)
        for n in range(n0, n0 + 6 * modulus, modulus):
            k = (n - 1) // 2
            f = quadratic ** k * linear + Poly(1, X, modulus=2)
            direct = Poly(1, X, modulus=2)
            for i in range(1, n + 1):
                direct *= Poly(X + i, X, modulus=2)
            direct -= Poly(1, X, modulus=2)
            assert f == direct
            expected_derivative = (quadratic ** k if k % 2 == 0 else
                                   Poly(X, X, modulus=2) ** (k - 1) * linear ** (k + 1))
            assert f.diff() == expected_derivative
            assert f.rem(divisor).is_zero
            assert f.gcd(f.diff()).degree() == 0
            assert f.eval(0) % 2 and f.eval(1) % 2
            checked += 1
    units = [n for n in range(210) if gcd(n, 210) == 1]
    selected = [n for n in units if n % 14 in (3, 11) or n % 30 in (13, 17)]
    assert len(units) == 48 and len(selected) == 24
    print('Galois mod-2 divisor/squarefree checks:', checked, '; selected degree classes:', len(selected), '/', len(units))


def check_discriminant_order():
    X, Y = symbols('X Y')
    for d in range(2, 7):
        f = prod(X + i for i in range(1, d + 1)) - 1
        quotient, remainder = div(f.subs(X, Y) - f, Y - X, Y)
        assert remainder == 0
        quotient_disc = discriminant(quotient, Y)
        norm = int(resultant(f, quotient_disc, X))
        poly_disc = int(discriminant(f, X))
        assert abs(norm) == abs(poly_disc) ** (d - 2)
    print('two-root relative discriminant norm identities: degrees 2--6')


def check_coprime_root_disjointness():
    X = symbols('X')
    degrees = (2, 3, 5, 7)
    F = {d: Poly(prod(X + i for i in range(1, d + 1)) - 1, X) for d in degrees}
    resultants = [int(resultant(F[d], F[e])) for d, e in combinations(degrees, 2)]
    checked = 0
    for p in primerange(11, 1000):
        if any((factorial(d) - 1) % p == 0 for d in degrees):
            continue
        if any(r % p == 0 for r in resultants):
            continue
        f = factorials(p)
        root_sets = [{n for n in range(p - d) if f[n] == f[n + d]} for d in degrees]
        assert all(0 not in roots for roots in root_sets)
        union = set().union(*root_sets)
        assert len(union) == sum(map(len, root_sets))
        assert p - 1 - len(set(f[1:])) >= len(union)
        checked += 1
    print('coprime-gap roots are distinct nonfinal indices:', checked, 'small primes')


def check_wilson_simplex():
    cases = 0
    for p in primerange(3, 100):
        q = p - 1
        f = factorials(p)
        invf = [pow(a, -1, p) for a in f]
        for v in range(q + 1):
            assert f[q - v] * f[v] % p == (-1) ** (v + 1) % p
        s = [sum(f[u] * f[v] % p == (-1) ** (v + 1) % p
                 for u in range(1, q - v)) for v in range(q)]
        multiplicities = Counter(f[1:])
        for j in range(2, 5):
            collisions = sum(comb(r, j) for r in multiplicities.values() if r >= j)
            assert collisions == sum(comb(a, j - 1) for a in s if a >= j - 1)
        for L in range(1, q):
            h = q - L
            for n in range(L + 1):
                ratio = f[n + h] * invf[n] % p
                pascal = (-1) ** (L - n + 1) * comb(L, n) * invf[L] % p
                assert ratio == pascal
                cases += 1
    print('Wilson simplex C2--C4 and signed Pascal identities:', cases)


def check_root_moment_numerics():
    # Illustrative finite sample only; the theorem uses prime-ideal/Chebotarev.
    degrees = (11, 13, 17)
    rows = []
    for p in primerange(1000, 10000):
        f = factorials(p)
        rows.append([sum(f[n] == f[n + d] for n in range(p - d)) for d in degrees])
    means = [sum(row[i] for row in rows) / len(rows) for i in range(3)]
    squares = [sum(row[i] ** 2 for row in rows) / len(rows) for i in range(3)]
    cross = sum(row[0] * row[1] for row in rows) / len(rows)
    print('sample prime-root means:', [round(a, 3) for a in means],
          'second moments:', [round(a, 3) for a in squares],
          'cross(11,13):', round(cross, 3), 'over', len(rows), 'primes')


def check_quotients():
    cases = 0
    for p in primerange(5, 100):
        q = p - 1
        g = int(primitive_root(p))
        logs = [0] * p
        y = 1
        for j in range(q):
            logs[y] = j
            y = y * g % p
        f = factorials(p)
        for K in divisors(q):
            for h in range(1, q):
                for n in range(1, q - h + 1):
                    quotient_equality = (logs[f[n + h]] - logs[f[n]]) % K == 0
                    if K == q:
                        assert quotient_equality == (f[n + h] == f[n])
                    cases += 1
    print('quotient/singleton comparisons:', cases)


if __name__ == '__main__':
    check_incidence()
    check_factorial_intervals()
    check_single_gap()
    check_resultants()
    check_character_convolution()
    check_shift_cocycle()
    check_galois_degree_family()
    check_discriminant_order()
    check_coprime_root_disjointness()
    check_wilson_simplex()
    check_root_moment_numerics()
    check_quotients()
