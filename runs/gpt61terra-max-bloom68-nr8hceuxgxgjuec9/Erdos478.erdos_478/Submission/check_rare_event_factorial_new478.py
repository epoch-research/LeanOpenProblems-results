#!/usr/bin/env python3
"""Finite, exact checks for RareEventFactorialNew478.md; not a proof of a limit."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def primes_below(n):
    sieve = bytearray(b'\x01') * n
    sieve[:2] = b'\x00\x00'
    for d in range(2, int((n - 1) ** .5) + 1):
        if sieve[d]:
            sieve[d*d:n:d] = b'\x00' * (((n - 1 - d*d) // d) + 1)
    return [n for n in range(2, n) if sieve[n]]


def check_stein():
    # Each neighborhood B_i can be optimized independently.  Thus adding
    # the per-i minima checks every simultaneous choice of neighborhoods.
    for q in range(2, 6):
        best_strong = best_sum = 10**9
        for word in product(range(q), repeat=q):
            total_strong = total_sum = 0
            for i in range(q):
                others = [j for j in range(q) if j != i]
                local_strong = local_sum = 10**9
                for mask in range(1 << (q - 1)):
                    B = {i} | {j for bit, j in enumerate(others)
                               if mask >> bit & 1}
                    outside = [word[j] for j in range(q) if j not in B]
                    symbols = set(outside)
                    local_equal = sum(word[j] == word[i] for j in B if j != i)
                    # q^2 times the strong conditional L1 error.
                    strong = 2 * (q - 1 if word[i] in symbols else len(symbols))
                    # q^2 times the error conditional on the outside COUNT.
                    hist = Counter(outside)
                    own_count = hist[word[i]]
                    h = sum(hist[a] == own_count for a in range(q))
                    weaker = 2 * (q - h)
                    common = len(B) + q * local_equal
                    local_strong = min(local_strong, common + strong)
                    local_sum = min(local_sum, common + weaker)
                total_strong += local_strong
                total_sum += local_sum
            assert total_strong >= q*q, (q, word, total_strong)
            assert 8*total_sum >= 5*q*q, (q, word, total_sum)
            best_strong = min(best_strong, total_strong)
            best_sum = min(best_sum, total_sum)
        assert best_strong == q*q
        print(f'q={q}: strong minimum={Fraction(best_strong, q*q)}, '
              f'count-conditioned minimum={Fraction(best_sum, q*q)}')

    # Independently compute the full-sigma conditional expectation by its
    # partition into possible target-observation vectors.
    examples = [(4, [0, 1, 0, 2], [{0}, {0, 1}, {1, 2}, {3}]),
                (5, [1, 1, 2, 3, 1], [{0, 1}, {1}, {2}, {0, 3}, {4}])]
    for q, word, neighborhoods in examples:
        for i, B in enumerate(neighborhoods):
            atoms = defaultdict(list)
            for a in range(q):
                obs = tuple(int(a == word[j]) for j in range(q) if j not in B)
                atoms[obs].append(a)
            direct = sum(Fraction(len(atom), q) *
                         abs(Fraction(sum(a == word[i] for a in atom), len(atom))
                             - Fraction(1, q)) for atom in atoms.values())
            outside = {word[j] for j in range(q) if j not in B}
            closed = Fraction(2 * (q - 1 if word[i] in outside else len(outside)), q*q)
            assert direct == closed
    print('Exact conditional-partition checks passed.')


def factorials_mod(p):
    f = [1]
    for n in range(1, p):
        f.append((f[-1] * n) % p)
    return f


def check_factorial():
    nprimes = neven = 0
    for p in primes_below(501):
        if p == 2:
            continue
        q = p - 1
        f = factorials_mod(p)
        r = Counter(f[1:])
        evens = Counter(f[n] for n in range(2, q + 1, 2))
        odds = Counter(f[n] for n in range(1, q, 2))
        for n in range(q + 1):
            assert (f[n] * f[q-n]) % p == (1 if n % 2 else p-1)
        for a in range(1, p):
            inv = pow(a, -1, p)
            assert odds[a] == odds[inv]
            assert evens[a] - evens[-inv % p] == int(a == p-1) - int(a == 1)
            assert r[a] + r[-a % p] == r[inv] + r[-inv % p]
        if p > 5:
            c2 = sum(f[n] == f[n+2] for n in range(1, q-2+1))
            c3 = sum(f[n] == f[n+3] for n in range(1, q-3+1))
            legendre = 1 if pow(5, (p-1)//2, p) == 1 else -1
            assert c2 == 1 + legendre
            assert c3 == sum((y*y*y-y-1) % p == 0 for y in range(p))
        odd_product = 1
        for d in range(2, q-1, 2):
            odd_product = odd_product * (d-1) % p
            c = sum(f[n] == f[n+d] for n in range(1, q-d+1))
            center = int(((-1)**(d//2) * odd_product**2 - pow(2, d, p)) % p == 0)
            endpoint = int(f[d] == 1)
            assert (c-center+endpoint) % 2 == 0
            neven += 1
        nprimes += 1
    print(f'Wilson, c2/c3, parity: {nprimes} primes, {neven} even gaps checked.')

    p, H = 449, 4
    q = p-1
    f = factorials_mod(p)
    starts = {d: {i for i in range(1, q-d+1) if f[i] == f[i+d]}
              for d in range(2, H+1)}
    assert all(len(starts[d]) == d for d in starts)
    assert len(set.union(*starts.values())) == sum(map(len, starts.values())) == 9
    deficit = q-len(set(f[1:]))
    assert deficit >= 9
    print(f'p=449: saturated disjoint gaps 2,3,4; deficit={deficit}.')

    # The sum of full-field root counts is NOT a pointwise lower bound
    # for p - S: roots can recur across different gaps and at index zero.
    p = 23
    f = factorials_mod(p)
    counts = []
    for d in range(3, 22, 2):
        roots = 0
        for x in range(p):
            value = 1
            for j in range(1, d + 1):
                value = value * (x + j) % p
            roots += value == 1
        counts.append(roots)
    missing = p - len(set(f[1:]))
    assert counts == [2, 0, 2, 0, 1, 1, 0, 1, 0, 1]
    assert sum(counts) == 8 and missing == 7
    print(f'p=23: odd-gap root sum={sum(counts)} > p-S={missing}; '
          'naive pointwise charging fails.')


def check_quotient():
    p = 1009
    q = p-1
    # Find a generator without relying on an external package.
    prime_factors = [2, 3, 7]
    assert q == 2**4 * 3**2 * 7
    g = next(z for z in range(2, p)
             if all(pow(z, q//r, p) != 1 for r in prime_factors))
    logs = {pow(g, j, p): j for j in range(q)}
    assert len(logs) == q
    f = factorials_mod(p)
    for m in (7, 9, 16):
        h = q//m
        quot = [logs[x] % m for x in f[1:]]
        counts = Counter(quot)
        # Full coset sequence is unchanged by these two lifts.
        pools = {c: [pow(g, c + m*j, p) for j in range(h)] for c in range(m)}
        seen = Counter()
        collapsed, spread = [], []
        for c in quot:
            collapsed.append(pools[c][0])
            spread.append(pools[c][seen[c] % h])
            seen[c] += 1
        assert all(logs[a] % m == c for a, c in zip(collapsed, quot))
        assert all(logs[a] % m == c for a, c in zip(spread, quot))
        assert len(set(collapsed)) == m
        assert len(set(spread)) == sum(min(counts[c], h) for c in range(m))
        for i in range(10, 610, 3):
            for d in (1, 3, 7):
                ratio = f[i+d] * pow(f[i], -1, p) % p
                poly = 1
                for j in range(1, d+1):
                    poly = poly * (i+j) % p
                assert ratio == poly
        print(f'p=1009, m={m}: identical quotient itinerary, lift supports '
              f'{len(set(collapsed))} and {len(set(spread))}/{q}.')


if __name__ == '__main__':
    check_stein()
    check_factorial()
    check_quotient()
    print('All finite checks passed; they do not establish the limiting conjecture.')
