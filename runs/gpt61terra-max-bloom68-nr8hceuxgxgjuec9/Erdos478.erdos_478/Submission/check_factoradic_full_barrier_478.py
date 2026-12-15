#!/usr/bin/env python3
"""Finite checks of the simultaneous duplication/gap-cap obstruction.

Both words are synthetic.  The script verifies every equality, every gap cap,
and a bounded true prefix on finite primes; it is not a prime-infinitude test
or a proof of the asymptotic limiting support.
"""
from collections import Counter, defaultdict
from math import exp
from random import Random
from sys import argv
from check_factoradic_2adic_barrier_478 import tables, is_prime, order_2


def prepare(p, d, K):
    assert is_prime(p) and p % 4 == 3 and (p - 1) % d == 0
    q, m = p - 1, (p - 1) // 2
    r = (m - 1) // 2
    assert 2 <= K and 2*K + 1 <= r
    f, inv, coset = tables(p, d)
    cosets = [[] for _ in range(d)]
    for a in range(1, p):
        cosets[coset[a]].append(a)
    assert all(len(C) == q // d for C in cosets)
    return p, d, K, q, m, r, f, inv, coset, cosets


def sample(data, theta, seed):
    p, d, K, q, m, r, f, inv, coset, cosets = data
    h = q // d
    rng = Random(seed)
    size = max(1, int(theta * h))
    subsets = [C if size == h else rng.sample(C, size) for C in cosets]
    fixed = {1, r}
    for n in range(1, K + 1):
        if n % 2:
            fixed.update((n, (m - n) // 2))
        else:
            fixed.add(n // 2)
    y = [0] * (r + 1)
    for i in range(1, r + 1):
        y[i] = f[2 * i] if i in fixed else rng.choice(subsets[coset[f[2 * i]]])
    x = [0] * p
    x[0], x[1], x[m], x[q] = 1, 1, f[m], q
    for i in range(1, r + 1):
        x[2 * i] = y[i]
    four, invfour = 1, 1
    for n in range(1, r + 1):
        four = four * 4 % p
        invfour = invfour * inv[4] % p
        if n % 2:
            x[n] = -f[m] * invfour * y[n] * y[(m - n) // 2] % p
        else:
            x[m - n] = four * inv[f[m]] * y[n // 2] * inv[y[n]] % p
    assert x[1] == 1
    for n in range(1, m):
        x[q - n] = inv[x[n]] if n % 2 else -inv[x[n]] % p
    assert all(x[n] == f[n] for n in range(K + 1))
    assert all(coset[x[n]] == coset[f[n]] for n in range(p))
    assert all(x[n] * x[q - n] % p == (1 if n % 2 else q) for n in range(p))
    invfour = 1
    for n in range(m + 1):
        assert x[n] * x[m + n] % p == f[m] * invfour * x[2 * n] % p
        invfour = invfour * inv[4] % p
    assert pow(2, h, p) == 1
    locations = defaultdict(list)
    for n in range(1, q + 1):
        locations[x[n]].append(n)
    gaps = Counter()
    for L in locations.values():
        for i, a in enumerate(L):
            for b in L[i + 1:]:
                gaps[b - a] += 1
    bad = [(g, c) for g, c in gaps.items() if c > min(g, q - g)]
    if gaps[1] > 0:
        bad.append((1, gaps[1]))  # actual factorials have no gap-one collision
    nmult = len({x[n] * inv[x[n - 1]] % p for n in range(1, q + 1)})
    support = len(locations) / p
    return x, support, bad, nmult, len(gaps)


def main():
    p = int(argv[1]) if argv[1:] else 131071
    d = int(argv[2]) if len(argv) > 2 else 6
    K = int(argv[3]) if len(argv) > 3 else 4
    data = prepare(p, d, K)
    actual = len(set(data[6][1:])) / p
    print(f'p={p}, d={d}, K={K}, order2={order_2(p)}, actual={actual:.9f}')
    for theta in (1.0, 0.25):
        B = 1 - theta + theta * exp(-1 / (4 * theta))
        target = 1 - exp(-0.5) * B * B
        for seed in range(100):
            x, support, bad, nmult, gaps = sample(data, theta, seed)
            if not bad and x[2 * K + 1] != data[6][2 * K + 1]:
                print(f'theta={theta:.2f} seed={seed} synthetic={support:.9f} '
                      f'predicted={target:.9f} gap-types={gaps} '
                      f'distinct multipliers={nmult}/{p - 1}')
                break
        else:
            raise AssertionError('no finite sample found with every gap cap')
    print('All exact finite identities and all finite gap caps passed.')


if __name__ == '__main__':
    main()
