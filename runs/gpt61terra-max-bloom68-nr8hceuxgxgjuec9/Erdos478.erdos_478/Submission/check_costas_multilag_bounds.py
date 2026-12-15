#!/usr/bin/env python3
"""Finite checks for CostasMultilagRangeBounds.md. Not asymptotic proofs.

* Exhaust normalized reflected permutations through m=14 and test those with
  the two-term-spacing-1 rigidity used by the energy theorem.
* Check the explicit infinite countermodel at many parameters.
* Check signed full-Costas, fibre, parity and subgroup bounds on true
  factorial words, and a finite lag-1 relaxation example.
"""
from collections import Counter
from itertools import permutations, product
from math import comb, gcd, isqrt, pi, sqrt, tan


def divisors(m):
    return [h for h in range(1, m + 1) if m % h == 0]


def stats(v):
    m = len(v)
    S = [0]
    for z in v:
        S.append((S[-1] + z) % m)
    return S, Counter(S), Counter(S[1:])


def reflected_permutations(m):
    t = m // 2
    for perm in permutations(range(1, t)):
        for bits in product((0, 1), repeat=t - 1):
            half = [0] + [a + t * b for a, b in zip(perm, bits)]
            yield half + [(z + t) % m for z in reversed(half)]


def check_assumptions(v, full=False):
    m, t = len(v), len(v) // 2
    assert m % 2 == 0 and set(v) == set(range(m))
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    w = [(v[i] + v[i + 1]) % m for i in range(m - 1)]
    assert all(w[i] == w[m - 2 - i] for i in range(m - 1))
    assert all(k <= 2 for k in Counter(w).values())
    if full:
        for h in range(1, m):
            D = [(v[i + h] - v[i]) % m for i in range(m - h)]
            assert len(D) == len(set(D))
        for d in range(m):
            sums = [(v[i] + v[i + d]) % m for i in range(m - d)]
            assert max(Counter(sums).values()) <= 2
    return w


def check_math(v):
    m, t = len(v), len(v) // 2
    w = check_assumptions(v)
    S, r, re = stats(v)
    assert all((S[n] + S[m - n] - (n + 1) * t) % m == 0
               for n in range(m + 1))
    # Prefix-fibre theorem. r uses inclusive 0..m for exact reflection.
    for a, n in r.items():
        if 2 * a % m in (0, t):
            assert 4 * n <= m + 16
        else:
            assert 6 * n <= m + 40
    C2 = sum(comb(z, 2) for z in re.values())
    R, Rt = len(re), len(r)  # noninclusive and inclusive support sizes
    # Difference-cover orbit count; incoming edges into a fibre are distinct.
    assert 7 * m <= 4 * Rt * Rt + 42 * Rt + 28
    assert 2 * C2 <= m * (Rt - 1)
    if m >= 4:
        assert R <= m - 1
        if v[0] == 0 and R == m - 1:
            assert m % 8 == 4
    for d in range(1, m):
        c = sum(S[n] == S[n + d] for n in range(1, m - d + 1))
        assert c <= (m - d + 3) // 3
        if d % 2:
            assert c <= (m - d + 3) // 4
    for K in {1, max(1, isqrt(m)), max(1, round(m ** (2 / 3))), m}:
        H0 = {a for a, z in r.items() if z > K}
        H = set().union(*( {a, -a % m, (a + t) % m, (t - a) % m}
                           for a in H0)) if H0 else set()
        D = {(a - b) % m for a in H for b in H}
        N = m + 4 + 6 * len(D)
        times = [n for n, x in enumerate(S) if x in H]
        E = sum(n % 2 == 0 for n in times)
        O = len(times) - E
        assert 3 * (E + O) + abs(E - O) <= N
        assert 72 * sum(r[x] ** 2 for x in H) <= 5 * N * N
        assert 144 * C2 <= 5 * N * N + 72 * (K - 1) * (m + 1)
    # For a subgroup of order h, quotient coordinates are mod d=m/h.
    for h in divisors(m):
        d, tau = m // h, t % (m // h)
        rd = Counter(x % d for x in S)
        for a, n in rd.items():
            if (2 * a) % d not in ({0, tau} if tau else {0}):
                # With tau=0 the generic orbit has only two cosets.
                N = m + 4 + (36 if tau else 18) * h
                assert 6 * n <= N
            elif tau:
                N = m + 4 + 12 * h  # special orbit: two cosets
                assert 4 * n <= N
            else:
                N = m + 4 + 6 * h  # special orbit: one coset
                assert 3 * n <= N
    return len(re), C2


def barrier(q):
    assert q >= 5 and gcd(q, 6) == 1
    m, t = 6 * q, 3 * q
    inv6 = pow(6, -1, q)
    def even(r, s):
        b = 2 * ((2 * r) % 3)
        z = b + 6 * (((s - b) * inv6) % q)
        assert z % 2 == 0 and z % 3 == r % 3 and z % q == s % q
        return z
    first = []
    for k in range(q):
        first.extend((even(0, k), even(1, k), even(2, -2 * k)))
    return first + [(z + t) % m for z in reversed(first)]


def check_barrier(q):
    v = barrier(q)
    m, t = len(v), len(v) // 2
    S, _, r = stats(v)
    assert v[0] == 0
    assert all(S[3 * k] == 0 for k in range(q + 1))
    assert r[0] == 3 * (q + 1) // 2
    assert r[t] == (q + 1) // 2
    assert len(r) == (7 * q + 1) // 2
    assert sum(comb(z, 2) for z in r.values()) == (5 * q * q + 8 * q - 1) // 4
    w = check_assumptions(v)
    central = w[t - 1]
    assert Counter(w)[central] == 1 and len(set(w)) == t
    assert all(z == 2 for a, z in Counter(w).items() if a != central)
    d1 = [(v[i + 1] - v[i]) % m for i in range(m - 1)]
    assert len(set(d1)) < m - 1  # required full Costas fails already at h=1
    check_math(v)


def odd_lag_barrier(r):
    """Reflected permutation with every odd lag Costas but energy ~m^2/16."""
    assert r >= 3
    t, m = 2 * r, 4 * r
    def f(k):
        return int(k > r)
    v = []
    for k in range(1, t + 1):
        v.extend(((k - 1 + t * f(k)) % m,
                  (t - k + t * f(k)) % m))
    return v


def check_odd_lag_barrier(r):
    v = odd_lag_barrier(r)
    m, t = len(v), len(v) // 2
    assert v[0] == 0 and len(set(v)) == m
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    for h in range(1, m, 2):
        differences = [(v[i + h] - v[i]) % m for i in range(m - h)]
        assert len(differences) == len(set(differences))
    lag2 = [(v[i + 2] - v[i]) % m for i in range(m - 2)]
    assert len(lag2) > len(set(lag2))
    w = [(v[i] + v[i + 1]) % m for i in range(m - 1)]
    assert max(Counter(w).values()) > 2
    _, _, rhos = stats(v)
    assert len(rhos) == t + 1
    assert sum(comb(z, 2) for z in rhos.values()) == r * r


def prime(n):
    return n > 1 and all(n % a for a in range(2, isqrt(n) + 1))


def factorial_word(p):
    m = p - 1
    for g in range(1, p):
        vals = [pow(g, i, p) for i in range(m)]
        if len(set(vals)) == m:
            break
    logs = {x: i for i, x in enumerate(vals)}
    return [logs[i] for i in range(1, p)]


def check_arbitrary_sets_and_equivalence():
    """Exhaust small arbitrary H, all shifts, and full-lag equivalence."""
    nsets = nshifts = nequiv = 0
    for m in range(2, 12, 2):
        t = m // 2
        for v in reflected_permutations(m):
            full = all(len({(v[i + h] - v[i]) % m for i in range(m - h)})
                       == m - h for h in range(1, m))
            rigid = all(max(Counter((v[i] + v[i + d]) % m
                                    for i in range(m - d)).values()) <= 2
                        for d in range(m))
            assert full == rigid
            nequiv += 1
            for b in range(m):
                shifted = [(z + b) % m for z in v]
                _, rho, r = stats(shifted)
                R, Rt = len(r), len(rho)
                C2 = sum(comb(z, 2) for z in r.values())
                assert 7 * m <= 4 * Rt * Rt + 42 * Rt + 28
                assert 2 * C2 <= m * (Rt - 1)
                if m >= 4:
                    assert R <= m - 1
                nshifts += 1
            w = [(v[i] + v[i + 1]) % m for i in range(m - 1)]
            if m > 8 or max(Counter(w).values()) > 2:
                continue
            S, rho, _ = stats(v)
            for mask in range(1 << m):
                H = {a for a in range(m) if mask & (1 << a)}
                D = {(a - b) % m for a in H for b in H}
                E = sum(S[n] in H for n in range(0, m + 1, 2))
                O = sum(S[n] in H for n in range(1, m + 1, 2))
                N = m + 4 + 6 * len(D)
                assert 3 * (E + O) + abs(E - O) <= N
                if all((-a) % m in H and (t - a) % m in H for a in H):
                    assert 72 * sum(rho[a] ** 2 for a in H) <= 5 * N * N
                nsets += 1
    print(f'checked {nequiv} full-lag / all-spacing equivalences, '
          f'{nshifts} shifted reflected words, and {nsets} arbitrary sets')


def main():
    check_arbitrary_sets_and_equivalence()
    for m in range(2, 16, 2):
        total = good = 0
        for v in reflected_permutations(m):
            total += 1
            w = [(v[i] + v[i + 1]) % m for i in range(m - 1)]
            if max(Counter(w).values()) <= 2:
                check_math(v)
                good += 1
        print(f'm={m}: checked {total} reflected permutations; '
              f'{good} satisfy 2-term rigidity')
    Q = [q for q in range(5, 150, 2) if gcd(q, 6) == 1]
    for q in Q:
        check_barrier(q)
    print(f'checked explicit sharpness family for {len(Q)} values of q')
    for r in range(3, 61):
        check_odd_lag_barrier(r)
    print('checked every-odd-lag barrier for 58 values of r')
    P = [p for p in range(3, 400) if prime(p)]
    for p in P:
        v = factorial_word(p)
        check_assumptions(v, full=True)
        check_math(v)
        m = p - 1
        S, _, r = stats(v)
        for d in range(1, m):
            c = sum(S[n] == S[n + d] for n in range(1, m - d + 1))
            assert c <= d  # factorial degree bound, not a Costas consequence
        C2 = sum(comb(z, 2) for z in r.values())
        H = max(1, round(pi * sqrt(m / 2)))
        rhs = (m + H - 1) * (H + 1) / 4 * (
            1 + (2 * m - 1) * tan(pi / (2 * (H + 1))) ** 2)
        assert m + 2 * C2 <= rhs + 1e-8 * rhs
    print(f'checked {len(P)} factorial words at all lags, spacings and subgroups')
    # A finite example satisfying lag 1 AND two-sum rigidity but failing lag 2.
    half = [0, 39, 3, 25, 30, 29, 1, 5, 36, 10, 12, 20, 13, 23, 6,
            19, 7, 16, 35, 17, 32]
    m, t = 42, 21
    v = half + [(z + t) % m for z in reversed(half)]
    S, _, r = stats(v)
    check_math(v)
    assert all(S[3 * k] == 0 for k in range(8))
    d1 = [(v[i + 1] - v[i]) % m for i in range(m - 1)]
    d2 = [(v[i + 2] - v[i]) % m for i in range(m - 2)]
    assert len(set(d1)) == len(d1) and len(set(d2)) < len(d2)
    assert (len(r), sum(comb(z, 2) for z in r.values())) == (24, 76)
    print('finite lag-1 + two-sum example: m=42, R=24, C2=76, fails lag 2')
    print('All finite consistency checks passed; these are not the proofs.')


if __name__ == '__main__':
    main()
