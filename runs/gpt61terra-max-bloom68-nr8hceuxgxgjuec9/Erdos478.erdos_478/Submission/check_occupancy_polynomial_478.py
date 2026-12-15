#!/usr/bin/env python3
"""Exact integer checks and a table for the ordered occupancy-polynomial work.

This file does not alter Spec.lean.  Sage checks of the polynomial identities
are in check_occupancy_polynomial_478_sage.py.  No numerical data proves an
asymptotic statement.
"""

from math import prod


def primes_below(bound):
    sieve = bytearray(b'\x01') * bound
    if bound:
        sieve[0] = 0
    if bound > 1:
        sieve[1] = 0
    for n in range(2, int(bound**0.5) + 1):
        if sieve[n]:
            sieve[n * n : bound : n] = b'\x00' * (((bound - 1 - n * n) // n) + 1)
    return [n for n in range(2, bound) if sieve[n]]


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    return f


def synthetic_reflected_pair(p, prefix=1):
    """Two reflected words with identical squared multisets.

    For p=5 mod 8, match the true factorial word at indices 0..prefix and at
    the midpoint, and obey Wilson reflection.  Choose disjoint generic
    four-orbits and assign each to two even, or two odd, unused index pairs.
    One word uses all four orbit elements; the other only two.  The remaining
    index pairs are filled identically.  This is deliberately NOT a factorial
    construction after the requested prefix.
    """
    assert p % 8 == 5
    q, m = p - 1, (p - 1) // 2
    assert 1 <= prefix < m
    f = factorials(p)
    high, low = [None] * p, [None] * p

    for word in (high, low):
        for n in range(prefix + 1):
            word[n] = f[n]
            word[q - n] = f[q - n]
        word[m] = f[m]

    excluded = {1, q, f[m], (-f[m]) % p}
    for n in range(prefix + 1):
        a = f[n]
        ia = pow(a, -1, p)
        excluded.update((a, (-a) % p, ia, (-ia) % p))
    seen = set(excluded)
    generic = []
    for a in range(1, p):
        if a in seen:
            continue
        ia = pow(a, -1, p)
        orbit = {a, (-a) % p, ia, (-ia) % p}
        assert len(orbit) == 4 and not (orbit & seen)
        seen.update(orbit)
        generic.append(a)

    slots = {
        0: [n for n in range(prefix + 1, m) if n % 2 == 0],
        1: [n for n in range(prefix + 1, m) if n % 2 == 1],
    }
    groups = []
    for parity in (0, 1):
        values = slots[parity]
        groups.extend((values[i], values[i + 1]) for i in range(0, len(values) - 1, 2))
    count = min(len(generic), len(groups))

    for a, (i, j) in zip(generic[:count], groups[:count]):
        assert i % 2 == j % 2
        high[i], high[j] = a, (-a) % p
        low[i] = low[j] = a
        for word in (high, low):
            for n in (i, j):
                sign = 1 if n % 2 else -1
                word[q - n] = sign * pow(word[n], -1, p) % p

    for word in (high, low):
        for n in range(prefix + 1, m):
            if word[n] is None:
                word[n] = 1
                word[q - n] = 1 if n % 2 else q
        assert all(v is not None for v in word)
        assert all(word[n] * word[q - n] % p == (1 if n % 2 else q) for n in range(p))
        assert word[: prefix + 1] == f[: prefix + 1] and word[m] == f[m]

    assert sorted(a * a % p for a in high[1:]) == sorted(a * a % p for a in low[1:])
    expected_product = ((-1) ** (m * (m + 1) // 2) * f[m]) % p
    assert prod(high[1:]) % p == prod(low[1:]) % p == expected_product
    assert len(set(high[1:])) - len(set(low[1:])) == 2 * count
    return high, low, count


def truncated_volterra(f, H):
    """Solve L_H e=1 over the integers; indices are 1..q."""
    q = len(f) - 1
    e = [0] * (q + 1)
    for n in range(1, q + 1):
        e[n] = 1 - sum(e[k] for k in range(max(1, n - H), n) if f[k] == f[n])
        assert e[n] in (0, 1)
    return sum(e)


def relabel_short_collision_components(f, H):
    """Preserve every equality at distance <=H and the first H true values."""
    q, p = len(f) - 1, len(f)
    parent = list(range(q + 1))

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for d in range(1, min(H, q - 1) + 1):
        for n in range(1, q - d + 1):
            if f[n] == f[n + d]:
                parent[root(n)] = root(n + d)
    labels = {}
    used = set()
    for n in range(1, min(H, q) + 1):
        r = root(n)
        assert r not in labels or labels[r] == f[n]
        if r not in labels:
            assert f[n] not in used
            labels[r] = f[n]
            used.add(f[n])
    free = iter(a for a in range(1, p) if a not in used)
    word = [1] * p
    for n in range(1, q + 1):
        r = root(n)
        if r not in labels:
            labels[r] = next(free)
        word[n] = labels[r]
    return word



def check_integer_identities():
    checked = 0
    for p in primes_below(300):
        if p == 2:
            continue
        q = p - 1
        f = factorials(p)
        A = len(set(f[1:]))
        pairs2 = [(n, n + 2) for n in range(1, q - 1) if f[n] == f[n + 2]]
        c2 = len(pairs2)
        ls = 0 if p == 5 else (1 if pow(5, (p - 1) // 2, p) == 1 else -1)
        assert c2 == 1 + ls
        assert len({n for pair in pairs2 for n in pair}) == 2 * c2
        if p >= 7:
            assert f[1] == f[q - 1] == 1
            assert not ({1, q - 1} & {n for pair in pairs2 for n in pair})
            assert A <= q - 1 - c2
        for H in range(min(q - 1, 12) + 1):
            approx = truncated_volterra(f, H)
            edges = sum(f[n] == f[n + d]
                        for d in range(1, H + 1) for n in range(1, q - d + 1))
            assert A <= approx <= q
            assert q - edges <= approx and edges <= H * (H + 1) // 2
            if H == 2:
                assert approx == q - c2
            if p < 110:
                word = relabel_short_collision_components(f, H)
                assert word[1 : H + 1] == f[1 : H + 1]
                assert len(set(word[1:])) >= q - edges
                for d in range(1, H + 1):
                    for n in range(1, q - d + 1):
                        assert (word[n] == word[n + d]) == (f[n] == f[n + d])
            checked += 1
    for p in (13, 29, 37, 101, 997, 1013):
        high, low, count = synthetic_reflected_pair(p)
        q, m = p - 1, (p - 1) // 2
        assert count == (q - 4) // 4
        assert len(set(high[1:])) == q - 1
        assert len(set(low[1:])) == m + 1
    for p, K in ((101, 7), (997, 17), (1013, 39)):
        high, low, count = synthetic_reflected_pair(p, K)
        assert 2 * count >= (p - 1) // 2 - 2 * K - 4
    print(f'integer short-lag checks: {checked} (p,H) pairs; reflection countermodels pass')


def sample(p):
    """Return exact support/orbit/overlap data for a prime p."""
    q, m = p - 1, (p - 1) // 2
    f = factorials(p)
    flags = bytearray(p)
    for n, value in enumerate(f):
        flags[value] |= 1 if n % 2 == 0 else 2
    A = sum(x != 0 for x in flags)
    both_missing = sum(flags[a] == 0 and flags[p - a] == 0 for a in range(1, p))
    both_occupied = sum(flags[a] != 0 and flags[p - a] != 0 for a in range(1, p))
    assert both_missing % 4 == both_occupied % 2 == 0
    d, b = both_missing // 4, both_occupied // 2
    g = m - b
    assert A == q - 2 * d - g

    even_traces, odd_traces = set(), set()
    for n in range(m + 1):
        a = f[n]
        inverse = f[q - n] if n % 2 else (-f[q - n]) % p
        assert a * inverse % p == 1
        if n % 2:
            odd_traces.add((a + inverse) % p)
        else:
            even_traces.add((a - inverse) % p)
    intersection = sum(flag == 3 for flag in flags)
    return A, d, g, b, len(even_traces), len(odd_traces), intersection


def main():
    check_integer_identities()
    print('p        A        A/p          d       g       (2d+g)/p  b       beta    gamma   H')
    for p in (101, 1009, 10007, 10009, 100003, 100019, 1000003, 1000037):
        A, d, g, b, beta, gamma, H = sample(p)
        print(f'{p:<8} {A:<8} {A/p:.9f}  {d:<7} {g:<7} '
              f'{(2*d+g)/p:.9f}  {b:<7} {beta:<7} {gamma:<7} {H}')


if __name__ == '__main__':
    main()
