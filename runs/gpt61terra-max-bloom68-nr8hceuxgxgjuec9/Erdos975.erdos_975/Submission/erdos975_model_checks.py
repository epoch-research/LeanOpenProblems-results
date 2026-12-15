#!/usr/bin/env python3
"""Finite checks for the non-polynomial model in Erdos975Research.md.

All prime/divisor arithmetic is exact; floating point occurs only in the
slowly varying target weight used by the greedy rounding. These are sanity
checks, not a proof of the asymptotic counterexample.
"""

from bisect import bisect_right
from math import gcd, isqrt, log, sin, sqrt

from erdos975_checks import divisors


def primes_up_to(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (
                (limit - p * p) // p + 1
            )
    return [p for p in range(2, limit + 1) if sieve[p]]


def check_model(shift: int, limit: int = 500) -> None:
    primes = primes_up_to(4 * limit)
    values = [0] * (limit + 1)
    first_prime = [0] * (limit + 1)
    selected = 0
    target = 0.0
    max_divisors = 0

    for n in range(1, limit + 1):
        r = n + shift
        i = bisect_right(primes, r)
        p, q = primes[i : i + 2]
        assert r < p < q
        if n >= 10:
            assert q < 2 * n
        tau = len(divisors(r))
        max_divisors = max(max_divisors, tau)
        target += (0.5 + 0.25 * sin(sqrt(log(n)))) * tau
        choose = int(selected < target)
        selected += choose * tau
        assert -1e-9 <= selected - target <= max_divisors + 1e-9
        m = r * p * (q if choose else p)
        values[n] = m
        first_prime[n] = p
        ds = divisors(m)
        assert len(ds) == (3 + choose) * tau
        assert sum(d <= n for d in ds) == tau - shift
        assert sum(n < d and n * d < m for d in ds) == (1 + choose) * tau + 2 * shift
        if shift:
            assert gcd(n, m) == 1
        if n >= 10:
            assert n**3 < m < 8 * n**3

    for x in [20, 50, 100, 200, 500]:
        frequency = [0] * (x + 1)
        for n in range(1, x + 1):
            for d in divisors(values[n]):
                if d <= x:
                    frequency[d] += 1
        actual = predicted = 0
        for y in range(1, x + 1):
            actual += frequency[y]
            predicted += (x + shift) // y - shift // y
            error_bound = 3 * sum(y // (d * d) for d in range(1, isqrt(y) + 1))
            assert 0 <= actual - predicted <= error_bound

    for n in range(1, limit + 1):
        p = first_prime[n]
        if n + p <= limit:
            assert values[n] % p == 0
            assert values[n + p] % p != 0

    print(f"Shift {shift}: exact identities, greedy rounding and nonperiodicity checked through n={limit}.")
    print("  Uniform small-divisor bounds checked at five cutoffs.")


def main() -> None:
    check_model(0)
    check_model(1)


if __name__ == "__main__":
    main()
