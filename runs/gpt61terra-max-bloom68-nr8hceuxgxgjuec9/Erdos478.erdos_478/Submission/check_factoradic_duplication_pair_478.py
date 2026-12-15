#!/usr/bin/env python3
"""Check two synthetic exact-duplication models, not Erdős 478 disproofs.

One has independent anchors, the other injective anchors.  The script checks
identities at finite primes, not any limit or any infinitude of special primes.
"""
from collections import defaultdict
from math import exp
from random import Random
from sys import argv
from check_factoradic_2adic_barrier_478 import tables, is_prime, order_2


def experiment(p, d, K, injective, seed):
    assert is_prime(p) and p % 4 == 3 and (p - 1) % d == 0
    q, m = p - 1, (p - 1) // 2
    r = (m - 1) // 2
    assert 2 <= K < r
    f, inv, coset = tables(p, d)
    h = q // d
    C = [[] for _ in range(d)]
    for value in range(1, p):
        C[coset[value]].append(value)
    fixed_indices = {1, r}
    for n in range(1, K + 1):
        if n % 2 == 0:
            fixed_indices.add(n // 2)
        else:
            fixed_indices.update((n, (m - n) // 2))
    assert all(1 <= i <= r for i in fixed_indices)
    y = [0] * (r + 1)
    fixed_values = set()
    for i in fixed_indices:
        y[i] = f[2 * i]
        fixed_values.add(y[i])
    slots = defaultdict(list)
    for i in range(1, r + 1):
        if i not in fixed_indices:
            slots[coset[f[2 * i]]].append(i)
    rng = Random(seed)
    for c in range(d):
        if injective:
            pool = [v for v in C[c] if v not in fixed_values]
            if len(slots[c]) > len(pool):
                raise ValueError('too many fixed/injective anchors')
            values = rng.sample(pool, len(slots[c]))
        else:
            values = [rng.choice(C[c]) for _ in slots[c]]
        for i, value in zip(slots[c], values):
            y[i] = value
    x = [0] * p
    x[0] = x[1] = 1
    x[m], x[q] = f[m], q
    for i in range(1, r + 1):
        x[2 * i] = y[i]
    pow4 = 1
    pow4inv = 1
    inv4 = inv[4]
    for n in range(1, r + 1):
        pow4 = pow4 * 4 % p
        pow4inv = pow4inv * inv4 % p
        if n % 2:
            x[n] = -f[m] * pow4inv * y[n] * y[(m - n) // 2] % p
        else:
            x[m - n] = pow4 * inv[f[m]] * y[n // 2] * inv[y[n]] % p
    assert x[1] == 1
    for n in range(1, m):
        x[q - n] = inv[x[n]] if n % 2 else -inv[x[n]] % p
    assert all(x[n] == f[n] for n in range(K + 1))
    assert any(x[n] != f[n] for n in range(1, q + 1))
    assert all(coset[x[n]] == coset[f[n]] for n in range(p))
    assert all(x[n] * x[q - n] % p == (1 if n % 2 else q) for n in range(p))
    pow4inv = 1
    for n in range(m + 1):
        assert x[n] * x[m + n] % p == f[m] * pow4inv * x[2 * n] % p
        pow4inv = pow4inv * inv4 % p
    assert pow(2, h, p) == 1
    support = len(set(x[1:]))
    actual = len(set(f[1:]))
    nmult = len({x[n] * inv[x[n - 1]] % p for n in range(1, q + 1)})
    adjacent = sum(x[n] == x[n + 1] for n in range(1, q))
    print(f'p={p} d={d} K={K} mode={"injective" if injective else "iid":9s} '
          f'order2={order_2(p)} actual={actual/p:.9f} '
          f'synthetic={support/p:.9f} multipliers={nmult}/{q} '
          f'adjacent={adjacent}')
    return support


def main():
    cases = [(8191, 6), (131071, 6)] if not argv[1:] else [(int(argv[1]), int(argv[2]))]
    print('Expected iid limit:      ', 1 - exp(-1))
    print('Expected injective limit:', 1 - (9 / 16) * exp(-0.5))
    for p, d in cases:
        for injective in (False, True):
            for seed in range(3):
                experiment(p, d, 4, injective, seed)
    print('All exact finite identities passed; the words are synthetic.')


if __name__ == '__main__':
    main()
