#!/usr/bin/env python3
"""Finite checks for FactorialFiberTail.md. These checks are not proofs."""
from collections import Counter, defaultdict
from math import fsum, isqrt
from random import Random


def primes_up_to(n):
    good = bytearray(b'\x01') * (n + 1)
    good[0:2] = b'\x00\x00'
    for k in range(2, isqrt(n) + 1):
        if good[k]:
            good[k*k:n+1:k] = b'\x00' * (((n-k*k)//k) + 1)
    return [i for i in range(n + 1) if good[i]]


def factorial_word(p):
    v = [1] * p
    for n in range(1, p):
        v[n] = v[n-1] * n % p
    return v


def counts_at_lag(positions):
    c = Counter()
    for a in positions.values():
        for i, x in enumerate(a):
            for y in a[i+1:]:
                c[y-x] += 1
    return c


def check_actual_prime(p, rng):
    q = p - 1
    f = factorial_word(p)
    groups = defaultdict(list)
    for n in range(1, p):
        groups[f[n]].append(n)
    cd = counts_at_lag(groups)
    assert all(v <= d for d, v in cd.items())

    # Exact singleton-target tail when (L-1)! < p-1.
    factorial = 1
    for L in range(1, p):
        if L > 1:
            factorial *= L-1
        if factorial >= p-1:
            break
        tail = sum(cd.get(p-ell, 0) for ell in range(1, L+1))
        assert tail == (1 if L >= 3 else 0)
        d = p-L
        for x in range(L):
            sign = -1 if (x+L) % 2 else 1
            expected = sign * pow(f[x]*f[L-1-x] % p, -1, p) % p
            actual = f[x+d] * pow(f[x], -1, p) % p
            assert actual == expected

    # Exact Wilson reflection and the reflected-collision target.  The
    # reflected start is allowed to be 0, even though the fiber excludes it.
    for n in range(p):
        assert (f[n] * f[q-n]) % p == (1 if n % 2 else p-1)
    for a, pos in groups.items():
        by_gap = Counter()
        for i, x in enumerate(pos):
            for y in pos[i+1:]:
                d = y-x
                by_gap[d] += 1
                if d % 2 == 0:
                    z = q-d-x
                    b = (1 if x % 2 else p-1) * pow(a, -1, p) % p
                    assert 0 <= z <= q-d
                    assert f[z] == f[z+d] == b
        if pow(a, 4, p) != 1:
            assert all(2*v <= d for d, v in by_gap.items() if d % 2 == 0)

    hs = list(range(1, min(2*p, 45)))
    hs += [max(1, round((3*max(1, q-1))**(1/3))),
           max(1, round((4*max(1, q-1))**(1/3)))]
    if p <= 100003:
        # Wilson's reflection forces paired multiplicity symmetry.
        r = {a: len(pos) for a, pos in groups.items()}
        for a in range(1, p):
            ai = pow(a, -1, p)
            assert r.get(a, 0) + r.get(-a % p, 0) == (r.get(ai, 0)
                                                       + r.get(-ai % p, 0))

    histogram = Counter(map(len, groups.values()))
    max_r = max(histogram, default=1)
    max_generic = max((len(pos) for a, pos in groups.items()
                       if pow(a, 4, p) != 1), default=1)
    for h in hs:
        ordinary = sum((h-d)*d for d in range(1, h))
        assert ordinary * 6 == h**3-h
        generic = sum((h-d)*(d//2 if d % 2 == 0 else d)
                      for d in range(1, h))
        assert 8*generic == h**3-(h if h % 2 else 0)
        assert h*(max_r-1) <= (q-1)+ordinary
        assert h*(max_generic-1) <= (q-1)+generic
        for T in range(2, max_r + 2):
            k = sum(number for r, number in histogram.items() if r >= T)
            excess = sum((r-1)*number for r, number in histogram.items() if r >= T)
            assert 6*k*(h*(T-1)-(q-1)) <= h**3-h
            assert 6*(h*excess-k*(q-1)) <= h**3-h

    # Target sets chosen from the observed fibers, hence explicitly
    # correlated with the factorial sequence.
    for T in {2, 3, max_r}:
        B = {a for a, pos in groups.items() if len(pos) >= T}
        hits = sum(len(groups[a]) for a in B)
        triples = sum(f[n-1] in B and f[n] in B and f[n+1] in B
                      for n in range(2, p-1))
        assert triples >= 3*hits-2*q-2

    # Other arbitrary target sets: no distributional assumptions.
    for _ in range(30):
        size = rng.randrange(1, min(q, 25)+1)
        B = set(rng.sample(range(1, p), size))
        D = {b * pow(c, -1, p) % p for b in B for c in B}
        hits = [n for n in range(1, p) if f[n] in B]
        h = rng.randrange(1, max(2, min(p+1, 30)))
        assert 6*h*(len(hits)-1) <= 6*(q-1)+len(D)*(h**3-h)
        triples = sum(f[n-1] in B and f[n] in B and f[n+1] in B
                      for n in range(2, p-1))
        assert triples >= 3*len(hits)-2*q-2
        B_inv = {pow(a, -1, p) for a in B}
        incidence_count = sum((b*b*x+b) % p in B for b in B for x in B_inv)
        assert triples <= incidence_count
    return len(groups), max(map(len, groups.values())), sum(cd.values())


def check_random_intervals(p, rng, trials=4):
    f = factorial_word(p)
    for _ in range(trials):
        left = rng.randrange(1, p)
        right = rng.randrange(left, p)
        N = right-left+1
        n = N-1
        groups = defaultdict(list)
        for i in range(left, right+1):
            groups[f[i]].append(i)
        hist = Counter(map(len, groups.values()))
        maxr = max(hist)
        gaps = Counter()
        for pos in groups.values():
            for a, b in zip(pos, pos[1:]):
                gaps[b-a] += 1
        assert sum(gaps.values()) == N-len(groups)
        assert all(count <= d for d, count in gaps.items())
        if n:
            cube = sum((r-1)**3*number for r, number in hist.items())
            reciprocal_gap_sum = fsum(count/(d*d) for d, count in gaps.items())
            assert cube <= n*n*reciprocal_gap_sum + 1e-6
        for T in range(2, maxr+2):
            k = sum(number for r, number in hist.items() if r >= T)
            excess = sum((r-1)*number for r, number in hist.items() if r >= T)
            # The last choice is ceil(3n/(2(T-1))).
            h_optimized = max(1, (3*n+2*(T-1)-1)//(2*(T-1)))
            for H in {1, 2, 3, h_optimized}:
                assert 6*k*(H*(T-1)-n) <= H**3-H
                assert 6*(H*excess-n*k) <= H**3-H


def primitive_root(p):
    q = p-1
    factors = []
    x = q
    for d in range(2, isqrt(q)+1):
        if x % d == 0:
            factors.append(d)
            while x % d == 0:
                x //= d
    if x > 1:
        factors.append(x)
    return next(g for g in range(2, p)
                if all(pow(g, q//ell, p) != 1 for ell in factors))


def check_subgroups(p):
    q = p-1
    f = factorial_word(p)
    invf = [pow(x, -1, p) for x in f]
    g = primitive_root(p)
    divisors = [k for k in range(1, q+1) if q % k == 0]
    for K in divisors:
        index = q//K
        G = {pow(g, index*j, p) for j in range(K)}
        assert len(G) == K
        # All nonzero polynomial values come from the nonwrapping range;
        # this includes x=0.  Check Weil's complete-sum inequality without
        # rounding sqrt(p).
        for d in range(1, q+1):
            rho = sum(f[x+d]*invf[x] % p in G for x in range(q-d+1))
            excess = max(0, rho-K)
            assert excess*excess <= (d-1)*(d-1)*p
        # Test the derived weighted-gap inequality for every coset.
        for j in range(index):
            b = pow(g, j, p)
            coset = {b*x % p for x in G}
            M = sum(f[n] in coset for n in range(1, p))
            for H in range(1, min(p+1, 25)):
                excess = (6*H*(M-1) - 6*(q-1)
                          - 3*K*H*(H-1))
                coefficient = H*(H-1)*(H-2)
                assert excess <= 0 or excess*excess <= coefficient**2*p


def model(m, K, L):
    assert m % 8 == 0 and m >= 64*K*L
    assert K >= 5 and L >= K and 4*L <= K*K
    C = K*K // (2*L)
    assert 2 <= C <= K
    t = m//2
    b = 2*(m//32)
    assert b % 2 == 0
    S = [None]*(m+1)
    S[0], S[1] = 0, 0
    for n in range(2, t):
        S[n] = n
    classes = []
    for a in range(C):
        color = t+2*(a+1)
        pos = [b+2*(4*K*i + ((i*i+a) % K)) for i in range(L)]
        assert len(set(pos)) == L
        assert all(2 <= n < t//2 and n % 2 == 0 for n in pos)
        for n in pos:
            assert S[n] == n
            S[n] = color
        classes.append((color, pos))
    S[t] = 3*t//2
    S[m] = t
    for n in range(1, t):
        S[m-n] = ((n+1)*t-S[n]) % m
    assert all(x is not None for x in S)
    for n in range(m+1):
        assert (S[n]+S[m-n]-(n+1)*t) % m == 0
    groups = defaultdict(list)
    for n in range(1, m+1):
        groups[S[n]].append(n)
    assert sum(len(v) >= L for v in groups.values()) == 2*C
    assert all(len(groups[a]) == L for a, _ in classes)
    for a, _ in classes:
        assert len(groups[(t-a) % m]) == L
    c = counts_at_lag(groups)
    assert all(count <= gap for gap, count in c.items())
    inclusive = defaultdict(list)
    for n in range(m+1):
        inclusive[S[n]].append(n)
    inclusive_c = counts_at_lag(inclusive)
    assert all(count <= gap for gap, count in inclusive_c.items())
    for a, positions in groups.items():
        if 4*a % m != 0:
            one_color = counts_at_lag({a: positions})
            assert all(2*count <= gap for gap, count in one_color.items()
                       if gap % 2 == 0)
    assert S[3]-S[2] == S[4]-S[3] == 1  # not a multiplier permutation
    v = [(S[i]-S[i-1]) % m for i in range(1, m+1)]
    assert v[2] == v[3] == v[4] == 1  # full Costas fails at lag 1
    return C, max(c.values()), sum(c.values())


def main():
    rng = Random(478)
    ps = primes_up_to(1500)
    for p in ps:
        if p > 2:
            check_actual_prime(p, rng)
            check_random_intervals(p, rng)
    print(f'actual factorial identity/gap/fiber/tail checks: {len(ps)-1} odd primes <= 1500')
    for p in [101, 1009, 10007, 100003, 1000003]:
        distinct, maximum, c2 = check_actual_prime(p, rng)
        print(f'p={p}: support={distinct}, max_r={maximum}, C2={c2}')
    for p in [100003, 1000003]:
        check_random_intervals(p, rng, trials=2)
    print('random interval/Jensen checks: 956 intervals, primes through 1000003')
    subgroup_primes = [p for p in ps if 2 < p <= 149] + [211, 401]
    for p in subgroup_primes:
        check_subgroups(p)
    print(f'subgroup root and coset-gap checks: {len(subgroup_primes)} primes through 401')
    for K, L in [(5, 5), (7, 7), (7, 12), (11, 11), (11, 20),
                 (19, 19), (19, 60), (31, 100)]:
        for extra in (0, 8):
            m = 64*K*L+extra
            C, max_cd, E = model(m, K, L)
            print(f'model m={m}, K={K}, L={L}, C={C}, heavy={2*C}, '
                  f'max_gap_count={max_cd}, C2={E}')
    print('all finite checks passed')


if __name__ == '__main__':
    main()
