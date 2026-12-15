#!/usr/bin/env python3
"""Finite checks for SkewProductDynamics478.md; no asymptotic claims are tested.

Run from the repository root: python3 Submission/check_skew_product_478.py
Uses only the Python standard library.
"""
from collections import Counter
from itertools import combinations, product
from math import ceil, cos, exp, isqrt, pi, sin, sqrt


def primes_below(n):
    sieve = bytearray(b"\x01") * n
    if n: sieve[0] = 0
    if n > 1: sieve[1] = 0
    for k in range(2, isqrt(n - 1) + 1):
        if sieve[k]:
            sieve[k * k:n:k] = b"\x00" * (((n - 1 - k * k) // k) + 1)
    return [k for k in range(n) if sieve[k]]


def primitive_root(p):
    q = p - 1
    factors = []
    n = q
    for d in range(2, isqrt(q) + 1):
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
    if n > 1: factors.append(n)
    for g in range(2, p):
        if all(pow(g, q // r, p) != 1 for r in factors):
            return g
    raise AssertionError(p)


def factorial_values(p):
    q = p - 1
    f = [1]
    for j in range(1, q + 1):
        f.append(f[-1] * j % p)
    return f


def T(p, t, y):
    q = p - 1
    return ((t + 1) % q, y * (t + 1) % p)


def check_orbits_and_renewal(p):
    q = p - 1
    f = factorial_values(p)
    r = Counter(f[1:])
    A = set(r)
    signed = A | {(-a) % p for a in A}
    assert f[q] == p - 1
    assert f[0] == f[1] == 1

    # Enumerate the q/2 genuine disjoint 2q-cycles, and their target weights.
    all_states = {(t, y) for t in range(q) for y in range(1, p)}
    orbit_lengths, orbit_hit_counts = [], []
    while all_states:
        first = next(iter(all_states))
        t, y = first
        orbit = []
        for _ in range(2 * q):
            assert (t, y) in all_states
            all_states.remove((t, y))
            orbit.append((t, y))
            t, y = T(p, t, y)
        assert (t, y) == first
        orbit_lengths.append(len(orbit))
        orbit_hit_counts.append(sum(y == 1 for _, y in orbit))
    assert orbit_lengths == [2 * q] * (q // 2)
    assert sum(n > 0 for n in orbit_hit_counts) == len(signed) // 2
    assert sum(n == 0 for n in orbit_hit_counts) == (q - len(signed)) // 2
    # Phase-projected twisted trace / fixed-phase generating polynomial.
    for weight in (0, 2, 3):
        left = sum(weight ** r[a] for a in range(1, p))
        right = 0
        for y0 in range(1, p):
            t, y, hits = 0, y0, 0
            for _ in range(q):
                t, y = T(p, t, y)
                hits += y == 1
            right += weight ** hits
        assert left == right
    orbit_distribution = Counter(orbit_hit_counts)
    signed_distribution = Counter(r[a] + r[(-a) % p] for a in range(1, p))
    assert {k: 2 * v for k, v in orbit_distribution.items()} == dict(signed_distribution)
    for a in range(1, p):
        ia = pow(a, -1, p)
        assert r[a] + r[(-a) % p] == r[ia] + r[(-ia) % p]

    # R_t is the first return to the initial y-value.  Build all prefix ranges.
    returns, partial_ranges = [], []
    for t0 in range(q):
        t, c = t0, 1
        first_return = None
        seen = set()
        sizes = [0]
        for j in range(2 * q):
            seen.add(c)
            sizes.append(len(seen))
            t, c = T(p, t, c)
            if c == 1 and first_return is None:
                first_return = j + 1
        assert (t, c) == (t0, 1)
        returns.append(first_return)
        partial_ranges.append(sizes)
    assert sum(returns) == q * len(signed)
    for length in range(2 * q + 1):
        assert sum(sizes[length] for sizes in partial_ranges) == sum(
            min(length, R) for R in returns
        ), (p, length)
    # Last occurrences within the exact window 1!,...,q!.
    assert len(A) == sum(returns[n % q] > q - n for n in range(1, q + 1))

    # Exact h=2 return count, including the one wrapped starting phase.
    chi5 = 0 if p == 5 else (1 if pow(5, (p - 1) // 2, p) == 1 else -1)
    assert sum(R == 2 for R in returns) == 1 + chi5
    return len(A), len(signed)


def check_raw_map(p):
    def raw(x, y):
        return ((x + 1) % p, x * y % p)
    for x in range(p):
        for y in range(p):
            X, Y = x, y
            for _ in range(p):
                X, Y = raw(X, Y)
            assert (X, Y) == (x, 0)


def graceful(n):
    out = []
    lo, hi = 0, n - 1
    while lo <= hi:
        out.append(lo)
        lo += 1
        if lo <= hi:
            out.append(hi)
            hi -= 1
    assert sorted(out) == list(range(n))
    assert [abs(out[i + 1] - out[i]) for i in range(n - 1)] == list(range(n - 1, 0, -1))
    return out


def check_permutation_word(s, q, reflected=False):
    d = q // 2
    assert len(s) == q + 1 and s[0] == 0 and s[-1] == d
    ds = [(s[i + 1] - s[i]) % q for i in range(q)]
    assert ds[0] == 0 and sorted(ds) == list(range(q))
    if reflected:
        assert all((ds[q - 1 - i] - ds[i]) % q == d for i in range(q))
        assert all((s[i] + s[q - i] - (i + 1) * d) % q == 0 for i in range(q + 1))
    signed = {x % q for x in s[1:]} | {(x + d) % q for x in s[1:]}
    return len(set(s[1:])), len(signed)


def check_countermodels():
    for r in range(1, 101):
        q, d = 4 * r, 2 * r
        low = [0]
        for k in range(1, d + 1):
            low += [0, k]
        assert check_permutation_word(low, q, reflected=True) == (d + 1, q)

        high = [None] * (q + 1)
        high[0], high[q] = 0, d
        for k in range(r):
            high[2 * k + 1] = k
        for k in range(1, r + 1):
            high[2 * k] = d - k
        for n in range(1, d):
            high[q - n] = ((n + 1) * d - high[n]) % q
        assert check_permutation_word(high, q, reflected=True) == (3 * r, q)

    # A single orbit with q-window supports ~q/2 and ~q at different phases.
    for q in range(4, 402, 2):
        d = q // 2
        v = graceful(d)
        s = [0] + v + v[-2::-1] + [d]
        check_permutation_word(s, q)
        orbit = s[:-1] + [(x + d) % q for x in s[:-1]]
        win = lambda t: len({orbit[(t + j) % (2 * q)] for j in range(q)})
        assert win(1) == d + 1
        assert win(d) == q - 1

    # An O(sqrt(q))-support permutation word, from a connected Euler trail.
    for q in range(2, 502, 2):
        d = q // 2
        m = isqrt(d)
        if m * m < d: m += 1
        B = {(-b) % q for b in range(m)} | {a * m for a in range(1, d // m + 1)} | {d}
        adj = {v: [] for v in B}
        for h in range(1, d):
            a, b = divmod(h, m)
            u, v = (-b) % q, a * m
            adj[u].append(v)
            adj[v].append(u)
        adj[0].append(d)
        stack, rev = [0], []
        while stack:
            if adj[stack[-1]]:
                stack.append(adj[stack[-1]].pop())
            else:
                rev.append(stack.pop())
        walk = list(reversed(rev))
        assert len(walk) == q and walk[0] == 0 and walk[-1] == d
        s = [0] + walk  # initial zero-increment loop
        support, signed = check_permutation_word(s, q)
        assert set(s) <= B and support <= len(B) <= m + d // m + 1
        assert signed <= 2 * len(B)
    print('Countermodels: reflected 1/2 vs 3/4, same-orbit 1/2 vs 1, and O(sqrt(q)) checked')


def check_gauge(p):
    q = p - 1
    g = primitive_root(p)
    logs, z = [None] * p, 1
    for j in range(q):
        logs[z] = j
        z = z * g % p
    f = factorial_values(p)
    for e in range(q):
        chi = lambda a: complex(cos(2 * pi * e * logs[a] / q), sin(2 * pi * e * logs[a] / q))
        lam = complex(cos(pi * (e % 2) / q), sin(pi * (e % 2) / q))
        d = [chi(f[t]) / lam ** t for t in range(q)]
        for t in range(q):
            assert abs(lam * d[(t + 1) % q] / d[t] - chi(t + 1)) < 1e-9


def check_kummer_polynomials():
    tests = 0
    for p in primes_below(48):
        if p == 2: continue
        q, g = p - 1, primitive_root(p)
        logs, z = [None] * p, 1
        for j in range(q):
            logs[z] = j
            z = z * g % p
        for m in range(2, min(q, 6) + 1):
            if q % m: continue
            for L in range(1, min(5, p)):
                for k in range(1, min(3, L) + 1):
                    for ds in combinations(range(1, L + 1), k):
                        for es in product(range(m), repeat=k):
                            if not any(es): continue
                            E = [sum(e for e, d in zip(es, ds) if d >= j) % m
                                 for j in range(1, max(ds) + 1)]
                            assert any(E), (p, m, ds, es)
                            roots = sum(e != 0 for e in E)
                            S = 0j
                            for x in range(p):
                                if any(E[j - 1] and (x + j) % p == 0 for j in range(1, max(ds) + 1)):
                                    continue
                                exponent = sum(E[j - 1] * logs[(x + j) % p]
                                               for j in range(1, max(ds) + 1) if E[j - 1]) % m
                                S += complex(cos(2 * pi * exponent / m), sin(2 * pi * exponent / m))
                            assert abs(S) <= (roots - 1) * sqrt(p) + 1e-8, (p, m, ds, es, S, roots)
                            tests += 1
    print('Kummer non-power and complete Weil-bound checks:', tests)




def check_factorial_fourier_and_shift():
    # Verify the Fourier factorization including the initial factorial, and
    # the non-power witness needed for off-diagonal shifted sums.
    tests = 0
    for p in primes_below(42):
        if p < 7: continue
        q, g = p - 1, primitive_root(p)
        logs, z = [None] * p, 1
        for j in range(q):
            logs[z] = j
            z = z * g % p
        f = factorial_values(p)
        for m in range(2, min(5, q) + 1):
            if q % m: continue
            for L in range(1, 5):
                for k in range(1, min(3, L + 1) + 1):
                    for ds in combinations(range(L + 1), k):
                        for es in product(range(m), repeat=k):
                            if not any(es): continue
                            E0 = sum(es) % m
                            E = [sum(e for e, d in zip(es, ds) if d >= j) % m
                                 for j in range(1, L + 1)]
                            if E0 == 0:
                                assert any(E), (p, m, ds, es)
                            for t in range(q - L + 1):
                                lhs = sum(e * logs[f[t + d]] for d, e in zip(ds, es)) % m
                                rhs = (E0 * logs[f[t]] +
                                       sum(E[j - 1] * logs[t + j] for j in range(1, L + 1))) % m
                                assert lhs == rhs, (p, m, ds, es, t)
                            if E0:
                                K = min(p - L - 1, 2 * L + 4)
                                for u in range(K):
                                    for h in range(u + 2 * L + 1, K):
                                        def at(r):
                                            val = (E0 if u < r <= h else 0)
                                            if 1 <= r - h <= L: val += E[r - h - 1]
                                            if 1 <= r - u <= L: val -= E[r - u - 1]
                                            return val % m
                                        assert any(at(r) == E0 for r in range(u + 1, h + 1))
                            tests += 1
    print('Factorial Fourier identities and shifted non-power checks:', tests)

def coarse_example(p, m):
    q, g = p - 1, primitive_root(p)
    assert q % m == 0
    L = m
    logs, x = [0] * p, 1
    for j in range(q):
        logs[x] = j % m
        x = x * g % p
    # This is the actual 2q-step orbit through (1,1), not independent y's.
    v = [0] * (2 * q + L + 1)
    for j in range(2 * q + L):
        v[j + 1] = (v[j] + logs[1 + j % q]) % m
    no_return, missing_sum, missing_sq = 0, 0.0, 0.0
    hist = Counter()
    for t in range(q):
        seen = set()
        initial = v[t]
        count0 = 0
        for j in range(1, L + 1):
            b = (v[t + j] - initial) % m
            seen.add(b)
            count0 += b == 0
        no_return += count0 == 0
        hist[count0] += 1
        missing = 1 - len(seen) / m
        missing_sum += missing
        missing_sq += missing * missing
    mean = missing_sum / q
    sd = sqrt(max(0.0, missing_sq / q - mean * mean))
    print(f'coarse p={p}, m={m}, L=m: own-coset return-survival={no_return/q:.6f}, '
          f'mean missing={mean:.6f}, phase SD={sd:.6f}, '
          f'finite iid={(1-1/m)**m:.6f}, e^-1={exp(-1):.6f}; '
          f'P(N=1)={hist[1]/q:.6f}')
    # Uniform phase on one orbit and a *fixed* target: also condition on a hit.
    for target in (0, 1):
        count = sum(v[j] == target for j in range(1, L + 1))
        unconditional, conditional, target_visits = Counter(), Counter(), 0
        for t in range(2 * q):
            unconditional[count] += 1
            if v[t] == target:
                target_visits += 1
                conditional[count] += 1
            count -= v[t + 1] == target
            count += v[t + L + 1] == target
        print(f'  fixed class {target}: occupancy={target_visits/(2*q):.6f}; '
              f'first-hit survival={unconditional[0]/(2*q):.6f}; '
              f'Palm return survival={conditional[0]/target_visits:.6f}')


def check_identical_quotient_lifts(p, m):
    q, g = p - 1, primitive_root(p)
    assert q % m == 0
    buckets, logs, value = [[] for _ in range(m)], [None] * p, 1
    for e in range(q):
        logs[value] = e % m
        buckets[e % m].append(value)
        value = value * g % p
    f = factorial_values(p)
    labels = [logs[x] for x in f]
    counts = Counter(labels[1:])
    sparse = [1] + [buckets[labels[i]][0] for i in range(1, q + 1)]
    sparse[1], sparse[q] = 1, p - 1
    dense, used = [None] * (q + 1), [set() for _ in range(m)]
    dense[0], dense[1], dense[q] = 1, 1, p - 1
    used[labels[1]].add(1)
    used[labels[q]].add(p - 1)
    cursor = [0] * m
    for i in range(2, q):
        c = labels[i]
        while cursor[c] < len(buckets[c]) and buckets[c][cursor[c]] in used[c]:
            cursor[c] += 1
        if cursor[c] < len(buckets[c]):
            dense[i] = buckets[c][cursor[c]]
            used[c].add(dense[i])
            cursor[c] += 1
        else:
            dense[i] = buckets[c][0]
    for word in (sparse, dense):
        assert word[0] == word[1] == 1 and word[q] == p - 1
        assert [logs[x] for x in word] == labels
        for i in range(1, q + 1):
            multiplier = word[i] * pow(word[i - 1], -1, p) % p
            assert logs[multiplier] == logs[i]
    assert len(set(sparse[1:])) <= m + 2
    assert len(set(dense[1:])) == sum(min(counts[c], q // m) for c in range(m))
    print(f'identical quotient word p={p}, m={m}: microscopic supports '
          f'{len(set(sparse[1:]))} and {len(set(dense[1:]))}')



def main():
    for p in primes_below(54):
        if p == 2: continue
        check_orbits_and_renewal(p)
        check_raw_map(p)
        check_gauge(p)
    check_countermodels()
    check_kummer_polynomials()
    check_factorial_fourier_and_shift()
    f = factorial_values(101)
    print('p=101: supports of 0!..99! and 1!..100!:', len(set(f[:-1])), len(set(f[1:])))
    check_identical_quotient_lifts(1009, 7)
    check_identical_quotient_lifts(65537, 16)
    coarse_example(65537, 16)
    coarse_example(65537, 32)
    coarse_example(786433, 32)
    print('All finite checks passed; these checks do not establish asymptotics.')


if __name__ == '__main__':
    main()
