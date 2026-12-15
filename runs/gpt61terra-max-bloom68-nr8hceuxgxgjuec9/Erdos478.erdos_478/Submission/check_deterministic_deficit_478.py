#!/usr/bin/env python3
"""Finite checks for DeterministicDeficit478.md; these are not asymptotic proofs.

Uses only the Python standard library. It never reads or edits Spec.lean.
"""
from collections import Counter, defaultdict
from math import comb, gcd, isqrt
import sys


def primes_below(n):
    sieve = bytearray(b'\x01') * n
    if n:
        sieve[0] = 0
    if n > 1:
        sieve[1] = 0
    for a in range(2, isqrt(n - 1) + 1):
        if sieve[a]:
            sieve[a*a:n:a] = b'\x00' * (((n - 1 - a*a) // a) + 1)
    return [a for a in range(n) if sieve[a]]


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def factorial_word(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = n * f[n-1] % p
    return f


def check_graph(p, f):
    q = p - 1
    m = q // 2
    r = Counter(f[1:])
    D = q - len(r)

    def orbit(a):
        b = pow(a, -1, p)
        return frozenset((a, p-a, b, p-b))

    orbits = {orbit(a) for a in range(1, p)}
    at_index = [orbit(a) for a in f]
    assert at_index == at_index[::-1]
    by_orbit = defaultdict(list)
    for n in range(1, p):
        by_orbit[at_index[n]].append(n)
    generic_bad = []
    good = set()
    for O in orbits:
        if len(O) == 4:
            bad = [a for a in O if r[a] != 1]
            if bad:
                assert len(bad) >= 2
                generic_bad.append(O)
            else:
                good.add(O)
                assert len({n % 2 for n in by_orbit[O]}) == 1
        for a in O:
            b = pow(a, -1, p)
            assert r[a] + r[p-a] == r[b] + r[p-b]
    assert len(generic_bad) <= D
    bad_left = sum(at_index[n] not in good for n in range(q))
    bad_right = sum(at_index[n] not in good for n in range(1, p))
    assert bad_left == bad_right <= 4 * D + 4
    color = {O: by_orbit[O][0] % 2 for O in good}
    color.update({O: 0 for O in orbits if O not in good})
    uncut = sum(color[at_index[n]] == color[at_index[n+1]] for n in range(q))
    assert uncut <= 8 * D + 8

    def edge(i):
        return tuple(sorted((min(at_index[i]), min(at_index[i+1]))))

    half = Counter(edge(i) for i in range(m))
    full = Counter(edge(i) for i in range(q))
    assert full == Counter({e: 2*v for e, v in half.items()})
    assert max(half.values(), default=0) <= 4
    assert max((v for (a, b), v in half.items() if a == b), default=0) <= 3


def check_actual(p, check_polynomial_roots):
    q = p - 1
    m = q // 2
    f = factorial_word(p)
    assert all(f[n] * f[q-n] % p == (1 if n % 2 else p-1)
               for n in range(p))
    assert f[0] == f[1] == f[q-1] == 1 and f[q] == p-1
    check_graph(p, f)

    counts = Counter(f[1:])
    D = q - len(counts)
    E = {min(f[n], p-f[n]) for n in range(2, p, 2)}
    O = {min(f[n], p-f[n]) for n in range(1, p, 2)}
    M = len(E & O)
    assert min(1, p-1) in E & O
    assert 2*D >= M+1, (p, D, M)

    if not check_polynomial_roots:
        return

    positive = [set() for _ in range(p)]
    negative = [set() for _ in range(p)]
    for x in range(p):
        prod = 1
        for d in range(1, p):
            prod = prod * (x + d) % p
            if not prod:
                break
            assert x <= q-d
            assert prod * f[x] % p == f[x+d]
            if prod == 1:
                positive[d].add(x)
            if prod == p-1:
                negative[d].add(x)

    t = [0] * p
    K = 1
    while (K+1)**3 <= p:
        K += 1
    for d in range(1, p):
        assert len(positive[d]) <= d and len(negative[d]) <= d
        root_cap = 1 + p//(K+1) + K*(K-1)//2
        assert len(positive[d]) <= root_cap and len(negative[d]) <= root_cap
        for x in positive[d]:
            t[x] += 1
            reflected = q-d-x
            assert reflected in (negative[d] if d % 2 else positive[d])
        if d % 2:
            assert len(positive[d]) == len(negative[d])
        # Actual numeric ordering imposes more than the degree caps:
        # equal nonzero target roots separated by r solve a degree-(r-1) equation.
        for roots in (positive[d], negative[d]):
            for gap in range(1, min(8, q) + 1):
                assert sum(x+gap in roots for x in roots) <= gap-1

    nonfinal = set()
    seen = set()
    for n in range(q, -1, -1):
        if f[n] in seen:
            nonfinal.add(n)
        seen.add(f[n])
    root_union = set().union(*positive[1:])
    assert root_union == nonfinal
    assert len(root_union) == D+1
    S = sum(t)
    T = sum(comb(v, 2) for v in t)
    C2 = sum(comb(v, 2) for v in counts.values())
    C3 = sum(comb(v, 3) for v in counts.values())
    assert S == C2 + counts[1]
    assert T == C3 + comb(counts[1], 2)
    assert (D+1) * (S+2*T) >= S*S
    signed = S + sum(len(z) for z in negative)
    sign_counts = Counter(min(a, p-a) for a in f)
    assert signed == sum(comb(v, 2) for v in sign_counts.values())
    assert 2*signed >= p+7
    gaps = sum(bool(positive[d] or negative[d]) for d in range(1, p))
    assert 512*gaps**3 >= p
    if 8*S <= p:
        even_negative_gaps = sum(bool(negative[d]) for d in range(2, p, 2))
        assert 512*even_negative_gaps**3 >= p
    if p == 101:
        assert f[18] == f[21] == f[23] == 26
        assert 18 in positive[3] & positive[5]
    if p == 13:
        row = [((-1)**x * comb(4, x)) % p for x in range(5)]
        target = (-24) % p
        assert row == [1, 9, 6, 9, 1] and target == 2 and target not in row


def synthetic_exponents(p):
    assert is_prime(p) and p % 8 == 5 and p >= 13
    q = p-1
    h = q//4
    t = 2*h
    assert h % 2 == 1 and h >= 3
    s = [0] * p

    def centered(k):
        a = k % h
        return a if a <= h//2 else a-h

    for k in range(h):
        a, b = centered(k), centered(k+1)
        s[2*k+1] = a % t
        s[2*k+2] = (h-b + t*(b < 0)) % q
    s[q] = t
    for n in range(1, t):
        s[q-n] = ((n+1)*t-s[n]) % q
    assert all((s[n]+s[q-n]-(n+1)*t) % q == 0 for n in range(p))
    r = Counter(s[1:])
    assert r[0] == 2 and r[3*h] == 0
    assert all(r[a] == 1 for a in range(q) if a not in (0, 3*h))
    assert q-len(r) == 1
    v = [(s[i]-s[i-1]) % q for i in range(1, p)]
    assert len(set(v)) == q
    assert len({x % t for x in v[:t]}) == t
    assert all(v[q-i] == (v[i-1]+t) % q for i in range(1, p))
    assert (v[h-1], v[h], v[h+1]) == (q-1, 3*h, 2*h+1)
    assert (v[h]-v[h-1]) % q == (v[h+1]-v[h]) % q
    E = {s[n] % t for n in range(2, p, 2)}
    O = {s[n] % t for n in range(1, p, 2)}
    assert E & O == {0}

    plus = {}
    minus = {}
    for d in range(1, p):
        cp = sum((s[n+d]-s[n]) % q == 0 for n in range(p-d))
        cm = sum((s[n+d]-s[n]) % q == t for n in range(p-d))
        assert cp <= d and cm <= d
        if cp:
            plus[d] = cp
        if cm:
            minus[d] = cm
    assert plus == {1: 1, 4*h-2: 1, 4*h-1: 1}
    assert minus == {1: 1, 2*h-2: h-1, 2*h: h-1,
                     4*h-1: 1, 4*h: 1}
    d = 2*h-2
    neg_starts = [n for n in range(p-d) if (s[n+d]-s[n]) % q == t]
    assert neg_starts == list(range(3, 2*h, 2))
    if h >= 5:
        assert sum(n+2 in neg_starts for n in neg_starts) > 1
    assert sum(plus.values()) == 3
    assert sum(minus.values()) == 2*h+1
    assert sum(plus.values())+sum(minus.values()) == (p+7)//2


def check_progression():
    assert gcd(1391, 6440) == 1
    examples = (40031, 46471, 59351, 162391, 181711, 194591)
    results = []
    for p in examples:
        assert p % 6440 == 1391 and is_prime(p) and p > 89
        assert (p % 8, p % 5, p % 23, p % 7) == (7, 1, 11, 5)
        roots = {2: set(), 3: set(), 4: set()}
        for x in range(p):
            z = 1
            for d in range(1, 5):
                z = z * (x+d) % p
                if d >= 2 and z == 1:
                    roots[d].add(x)
        assert [len(roots[d]) for d in (2, 3, 4)] == [2, 1, 2]
        assert all(roots[a].isdisjoint(roots[b])
                   for a, b in ((2, 3), (2, 4), (3, 4)))
        selected = set().union(*roots.values())
        midpoint = (p-1)//2
        assert len(selected) == 5 and selected.isdisjoint({0, 1, midpoint})
        assert all(x <= p-1-d for d in roots for x in roots[d])
        f = factorial_word(p)
        last = {a: n for n, a in enumerate(f[1:], 1)}
        assert all(last[f[n]] > n for n in selected | {1, midpoint})
        D = p-1-len(set(f[1:]))
        assert D >= 7
        results.append((p, D))
    return results


def gf2_remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def gf2_gcd(a, b):
    while b:
        a, b = b, gf2_remainder(a, b)
    return a


def gf2_mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def gf2_irreducible(f):
    deg = f.bit_length()-1
    for d in range(1, deg//2+1):
        for g in range((1 << d) | 1, 1 << (d+1), 2):
            if gf2_remainder(f, g) == 0:
                return False
    return True


def check_mod2_table():
    # Table in DensityOneDeficit.md: four explicitly irreducible divisors.
    table = [(14, 3, 0b1011), (14, 11, 0b1101),
             (30, 13, 0b11001), (30, 17, 0b11111)]
    assert all(gf2_irreducible(g) for _, _, g in table)
    checked = 0
    for ell in primes_below(500):
        if ell < 5:
            continue
        matches = [g for mod, rem, g in table if ell % mod == rem]
        if not matches:
            continue
        P = 1
        for j in range(1, ell+1):
            P = gf2_mul(P, 0b10 ^ (j % 2))
        F = P ^ 1
        derivative = sum(1 << (j-1) for j in range(1, ell+1, 2)
                         if (F >> j) & 1)
        assert gf2_gcd(F, derivative) == 1
        assert F & 1 and F.bit_count() % 2 == 1  # no roots in F_2
        for g in matches:
            assert gf2_remainder(F, g) == 0
            assert g.bit_length()-1 < ell
        checked += 1
    units = [a for a in range(210) if gcd(a, 210) == 1]
    selected = [a for a in units if a % 14 in (3, 11) or a % 30 in (13, 17)]
    assert len(units) == 48 and len(selected) == 24
    return checked


def large_data(p):
    assert is_prime(p)
    q = p-1
    r = Counter()
    E = set()
    O = set()
    f = 1
    for n in range(1, p):
        f = n*f % p
        r[f] += 1
        (E if n % 2 == 0 else O).add(min(f, p-f))
    D = q-len(r)
    S = sum(comb(v, 2) for v in r.values())+r[1]
    T = sum(comb(v, 3) for v in r.values())+comb(r[1], 2)
    M = len(E & O)
    assert 2*D >= M+1 and (D+1)*(S+2*T) >= S*S
    return D, S, T, M


def main():
    actual_primes = [p for p in primes_below(500) if p >= 5]
    for p in actual_primes:
        check_actual(p, p <= 251)
    models = [p for p in actual_primes if p % 8 == 5 and p >= 13]
    for p in models:
        synthetic_exponents(p)
    print(f'actual Wilson/graph/parity checks: {len(actual_primes)} primes p<500')
    print(f'direct +/- polynomial root/union checks: '
          f'{sum(p <= 251 for p in actual_primes)} primes p<=251')
    print(f'exact synthetic +/- gap tables and Costas failure: {len(models)} primes p<500')
    print('progression examples (p,D):', check_progression())
    print('selected prime degrees l<500 satisfying mod-2 Galois table:', check_mod2_table())
    expected = {
        101: (36, 49, 16, 18),
        1009: (393, 538, 174, 180),
        10007: (3658, 4946, 1617, 1985),
        100003: (36759, 50250, 17151, 20037),
        1000003: (367719, 500147, 167437, 199209),
    }
    for p in (101, 1009, 10007, 100003) + ((1000003,) if '--large' in sys.argv else ()):
        data = large_data(p)
        assert data == expected[p], (p, data, expected[p])
        print(f'p={p}: (D,S,T,M)={data}')
    print('All finite checks passed; no asymptotic claim follows from the checks.')


if __name__ == '__main__':
    main()
