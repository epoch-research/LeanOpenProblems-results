#!/usr/bin/env python3
"""Exact checks for FactoradicTwoAdicBarrier478.md.

The constructed words are *not* the factorial sequence and do not disprove
Erdos 478.  Only standard-library Python is required.  Counts at finite primes
are checks, not proofs of asymptotic statements or primality infinitude.
"""
from array import array
from collections import Counter
from math import exp, isqrt, log
from random import Random
import sys


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def prime_divisors(n):
    answer = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            answer.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        answer.append(n)
    return answer


def primitive_root(p):
    q = p - 1
    factors = prime_divisors(q)
    for g in range(2, p):
        if all(pow(g, q // ell, p) != 1 for ell in factors):
            return g
    raise ValueError(p)


def order_2(p):
    q = p - 1
    for r in prime_divisors(q):
        while q % r == 0 and pow(2, q // r, p) == 1:
            q //= r
    return q


def tables(p, d=1):
    assert is_prime(p) and (p - 1) % d == 0
    q = p - 1
    f = array('I', [1]) * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    inv = array('I', [0]) * p
    inv[1] = 1
    for a in range(2, p):
        inv[a] = (p - (p // a) * inv[p % a] % p) % p
    g = primitive_root(p)
    coset = array('I', [0]) * p
    a = 1
    for n in range(q):
        coset[a] = n % d
        a = a * g % p
    assert a == 1 and f[q] == q
    return f, inv, coset


def digit(p, n, a, f):
    """d_(n+1)(a/p) = floor((n+1) {n! a/p})."""
    return (n + 1) * (a * f[n] % p) // p


def check_digits(p):
    f, inv, _ = tables(p)
    q = p - 1
    m = q // 2
    full_r = Counter(f[1:])
    z = [0] * p
    zo = [0] * p
    ze = [0] * p
    for n in range(m, q):
        a = inv[f[n]]
        z[a] += 1
        (zo if n % 2 else ze)[a] += 1
        assert digit(p, n, a, f) == 0
    assert sum(z) == m and z[0] == 0
    assert all(digit(p, n, 0, f) == 0 for n in range(m, q))
    assert sum(1 for n in range(m, q)) == m
    for a in range(1, p):
        assert z[a] == sum(digit(p, n, a, f) == 0 for n in range(m, q))
        midpoint = int(a * f[m] % p == 1)
        r = z[a] + zo[inv[a]] + ze[-inv[a] % p] - midpoint + int(a == q)
        assert r == full_r[inv[a]], (p, a, r, full_r[inv[a]])
    assert sum(full_r[a] > 0 for a in range(1, p)) == len(set(f[1:]))
    H = max(1, round(m ** (1 / 3)))
    bound = 1 + H * (H + 1) / 2 + (m - 1) / (H + 1)
    assert max(z) <= bound
    # Check the global hyperbolic-region inequality for *each* nonzero phase.
    T = max(1, min(q - 1, round((p * log(2 * p)) ** (2 / 3))))
    K = (p - 1) // (T + 1)
    HK = sum(1 / a for a in range(1, K + 1))
    global_bound = (T - 1) + K + H * (H + 1) / 2 + (p - 1) * HK / (H + 1)
    for a in range(1, p):
        zeros = sum(digit(p, n, a, f) == 0 for n in range(1, q))
        assert zeros <= global_bound + 1e-10, (p, a, zeros, global_bound)
    poisson_min2 = 1 - log(2) / 2
    empirical_min2 = sum(min(t, 2) for t in z[1:]) / q
    assert empirical_min2 <= 0.5 + 1e-15
    print(f'digits p={p:5d}: suffix first moment={sum(z[1:])/q:.6f}, '
          f'zero phase={m}, max nonzero phase={max(z)}, '
          f'E[min(Z,2)]={empirical_min2:.6f} vs continuum {poisson_min2:.6f}')


def word(p, d, K, tau, seed):
    """Wilson-symmetric, projected-coset-matched model with all gap caps.

    It has expected limiting support 7/8-tau/4.  The construction uses true
    factorial cosets, not the true factorial multipliers.
    """
    assert p >= 19 and is_prime(p) and (p - 1) % d == 0
    q, m = p - 1, (p - 1) // 2
    assert 2 <= K < m - 2
    assert p > 2 * (__import__('math').factorial(K) ** 2) + 1
    f, inv, coset = tables(p, d)
    rng = Random(seed)
    # A sign-pair {a,-a} has canonical index min(a,p-a) in 1..m.
    first = array('I', [0]) * (m + 1)
    second = array('I', [0]) * (m + 1)
    parity = bytearray(m + 1)
    reserved = bytearray(m + 1)
    visited = bytearray(p)
    for a in range(1, p):
        if visited[a]:
            continue
        b = inv[a]
        O = {a, p - a, b, p - b}
        for x in O:
            visited[x] = 1
        if len(O) != 4:
            continue
        ia, ib = min(a, p - a), min(b, p - b)
        pa, pb = rng.randrange(2), rng.randrange(2)
        u = a if rng.randrange(2) else p - a
        if pa == pb:
            v = inv[u] if pa else (-inv[u]) % p
            if rng.random() >= tau:
                v = p - v
        else:
            v = b if rng.randrange(2) else p - b
        assert min(u, p - u) == ia and min(v, p - v) == ib and ia != ib
        first[ia], first[ib] = u, v
        parity[ia], parity[ib] = pa, pb
    # Force the actual initial prefix, and prevent other uses of these pairs.
    anchor_pairs = set()
    for n in range(1, K + 1):
        v = f[n]
        i = min(v, p - v)
        assert i not in anchor_pairs
        anchor_pairs.add(i)
        first[i], second[i], parity[i], reserved[i] = v, 0, n % 2, 1
    midpoint_pair = min(f[m], p - f[m])
    if p % 4 == 1:
        assert midpoint_pair not in anchor_pairs
        first[midpoint_pair], second[midpoint_pair], reserved[midpoint_pair] = 0, 0, 1
    else:
        assert midpoint_pair == 1 and midpoint_pair in anchor_pairs
    # Desired and currently present numbers by actual coset and index parity.
    target = [[0, 0] for _ in range(d)]
    present = [[0, 0] for _ in range(d)]
    for n in range(1, m):
        target[coset[f[n]]][n % 2] += 1
    choices = [[[] for _ in range(2)] for _ in range(d)]
    for i in range(1, m + 1):
        v = first[i]
        if v:
            c, s = coset[v], parity[i]
            present[c][s] += 1
            if not reserved[i]:
                choices[c][s].append(i)
    for row in choices:
        for pool in row:
            rng.shuffle(pool)
    neg = coset[q]
    edits = 0
    for c in range(d):
        for s in range(2):
            diff = target[c][s] - present[c][s]
            source = c if diff < 0 else (c + neg) % d
            for _ in range(abs(diff)):
                pool = choices[source][s]
                while pool:
                    i = pool.pop()
                    v = first[i]
                    if v and not second[i] and not reserved[i]:
                        break
                else:
                    raise ValueError(f'not enough balancing labels at p={p}, d={d}, c={c}, parity={s}, diff={diff}')
                if diff < 0:
                    assert coset[v] == c
                    first[i] = 0
                else:
                    assert coset[-v % p] == c
                    second[i] = -v % p
                edits += 1
    # Allocate selected values to the actual coset/parity slots.
    pools = [[[] for _ in range(2)] for _ in range(d)]
    for i in range(1, m + 1):
        if reserved[i]:
            continue
        for v in (first[i], second[i]):
            if v:
                pools[coset[v]][parity[i]].append(v)
    for row in pools:
        for pool in row:
            rng.shuffle(pool)
    y = array('I', [0]) * p
    y[0] = y[1] = 1
    for n in range(2, K + 1):
        y[n] = f[n]
    for n in range(K + 1, m):
        pool = pools[coset[f[n]]][n % 2]
        if not pool:
            raise ValueError('coset/parity allocation mismatch')
        y[n] = pool.pop()
    assert all(not pool for row in pools for pool in row)
    # One explicit noncollision handles the sole midpoint subtlety for p=3 mod 4.
    def swap_from_group(n, avoid):
        for t in range(K + 1, m):
            if t != n and t not in avoid and t % 2 == n % 2 and coset[f[t]] == coset[f[n]]:
                y[n], y[t] = y[t], y[n]
                return
        raise ValueError('no allowed swap for finite prime')
    if p % 4 == 3 and f[m] == 1 and y[m - 1] == -inv[y[2]] % p:
        swap_from_group(m - 1, {2, K + 1})
        assert y[m - 1] != -inv[y[2]] % p
    # Ensure this word definitely is not the true factorial word.
    if y[K + 1] == f[K + 1]:
        swap_from_group(K + 1, {2, m - 1})
    assert y[K + 1] != f[K + 1]
    y[m], y[q] = f[m], q
    for n in range(1, m):
        y[q - n] = inv[y[n]] if n % 2 else -inv[y[n]] % p
    assert all(y) and all(y[n] == f[n] for n in range(K + 1))
    assert all(coset[y[n]] == coset[f[n]] for n in range(p))
    assert all(y[n] * y[q - n] % p == (1 if n % 2 else q) for n in range(p))
    assert len(set(y[1:m])) == m - 1
    assert len(set(y[m + 1:q + 1])) == m
    # Compute all collision gaps in linear time, since each fibre has size <=3.
    locations = {}
    for n in range(1, q + 1):
        locations.setdefault(y[n], []).append(n)
    gaps = Counter()
    for inds in locations.values():
        assert len(inds) <= 3
        for i in range(len(inds)):
            for j in range(i + 1, len(inds)):
                gaps[inds[j] - inds[i]] += 1
    assert gaps[1] == 0
    assert all(c <= min(g, q - g) for g, c in gaps.items())
    assert pow(2, q // d, p) == 1, 'examples are selected to have 2 in H'
    actual = len(set(f[1:])) / p
    result = len(locations) / p
    return actual, result, edits, order_2(p), len(gaps), y, f


def main():
    for p in (7, 11, 13, 31, 101, 127, 257, 1009):
        check_digits(p)
    print('Poisson(log 2) vs nonzero-grid TV lower bound:', (1 - log(2)) / 4)
    targets = ((4 / exp(1) - 0.5, 'target'), (0.5, 'alt'))
    cases = [(8191, 6, 3), (131071, 6, 3), (65537, 64, 3), (1000193, 16, 3)]
    if sys.argv[1:] == ['--quick']:
        cases = cases[:1]
    for p, d, K in cases:
        for tau, name in targets:
            actual, support, edits, ord2, gaps, y, f = word(p, d, K, tau, 0)
            print(f'model p={p} d={d} type={name:6s} order2={ord2} '
                  f'actual={actual:.9f} word={support:.9f} '
                  f'predicted={0.875 - tau / 4:.9f} edits={edits} gap-types={gaps}')
    print('All exact finite checks passed; no claim of prime-family infinitude from them.')


if __name__ == '__main__':
    main()
