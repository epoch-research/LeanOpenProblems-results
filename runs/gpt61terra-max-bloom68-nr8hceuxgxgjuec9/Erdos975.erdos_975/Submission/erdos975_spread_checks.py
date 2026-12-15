#!/usr/bin/env python3
"""Exact finite checks of the superincreasing divisor-spread argument.

These do not prove the polynomial sieve or its asymptotics; they test only
finite combinatorial claims using integer arithmetic.
"""
from itertools import combinations
from math import gcd, isqrt
from random import Random


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def next_prime(n):
    n = max(2, n + 1)
    while not prime(n):
        n += 1
    return n


def divisors(n):
    low = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return sorted(set(low + [n // d for d in low]))


def powerset_sums(weights):
    sums = [0]
    for w in weights:
        sums += [s + w for s in sums]
    return sorted(sums)


def factors_of_subsets(primes):
    products = [1]
    for p in primes:
        products += [v * p for v in products]
    return products


def main():
    # Exact integer counterpart of log-window bounds 4*64^j < w_j <= 64*64^j.
    rng = Random(975)
    tests = 0
    for J in range(1, 11):
        for _ in range(200):
            occupied = [j for j in range(J) if rng.randrange(2)]
            weights = [rng.randrange(4 * 64 ** j + 1, 64 * 64 ** j + 1)
                       for j in occupied]
            for i, w in enumerate(weights):
                assert w > 2 + sum(weights[:i])
            sums = powerset_sums(weights)
            assert all(b - a > 2 for a, b in zip(sums, sums[1:]))
            tests += 1

    # For ratio T=2, select primes each larger than T times every earlier
    # selected-prime product.  Check all divisor windows of base*product.
    primes = []
    product = 1
    for _ in range(4):
        p = next_prime(2 * product)
        primes.append(p)
        product *= p
    windows = 0
    for k in range(1, len(primes) + 1):
        selected = primes[:k]
        P = 1
        for p in selected:
            assert p > 2 * P and prime(p)
            P *= p
        for base in range(1, 151):
            if gcd(base, P) != 1:
                continue
            ds = divisors(base)
            vals = sorted(d * q for d in ds for q in factors_of_subsets(selected))
            assert len(vals) == len(set(vals)) == len(ds) * (2 ** k)
            right = 0
            for left, a in enumerate(vals):
                while right < len(vals) and vals[right] <= 2 * a:
                    right += 1
                assert right - left <= len(ds)
                windows += 1

    # Test the empty-window union bound as a finite set inclusion, without
    # assuming independence between occupied windows.
    for J in range(1, 11):
        k = (J + 1) // 2
        qualifying = list(combinations(range(J), k))
        for mask in range(1 << J):
            empty = {j for j in range(J) if not (mask >> j) & 1}
            if len(empty) >= k:
                assert any(set(A) <= empty for A in qualifying)

    print(f"Superincreasing window gaps checked in {tests} exact random configurations.")
    print(f"Divisor anti-concentration verified in {windows} exact multiplicative windows.")
    print(f"Empty-window union inclusion checked exhaustively through J=10; primes={primes}.")


if __name__ == "__main__":
    main()
