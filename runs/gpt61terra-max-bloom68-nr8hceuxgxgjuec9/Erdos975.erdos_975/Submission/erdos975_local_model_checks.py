#!/usr/bin/env python3
"""Exact finite tests of the cubic-root-matching divisor models.

Uses B=floor(sqrt(n)) and a small smooth modulus to exercise the finite
identities; the analytic construction uses a sufficiently small fixed exponent
B=floor(n**theta) and proves its weighted estimates separately.  Prime
searches here are exact trial division, not a test of their asymptotic size.
Greedy rounding uses rational targets and is entirely exact.
"""
from fractions import Fraction
from math import gcd, isqrt, lcm

from erdos975_checks import divisors


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            return False
        p += 2
    return True


def smooth_rough(m: int, B: int) -> tuple[int, int]:
    h = m
    r = 1
    for p in range(2, B + 1):
        if not is_prime(p):
            continue
        while h % p == 0:
            r *= p
            h //= p
    assert r * h == m
    return r, h


def prime_in_class(threshold: int, M: int, residue: int, original: int,
                   forbidden: set[int] | None = None) -> int:
    forbidden = forbidden or set()
    residue %= M
    p = (threshold // M) * M + residue
    if p <= threshold:
        p += M
    while not is_prime(p) or original % p == 0 or p in forbidden:
        p += M
    return p


def main(limit: int = 500) -> None:
    low = [1] * (limit + 1)
    high = [1] * (limit + 1)
    mixed = [1] * (limit + 1)
    fvals = [1] * (limit + 1)
    bases = [1] * (limit + 1)
    high_prime = [0] * (limit + 1)
    chosen = [0] * (limit + 1)
    target = Fraction(0)
    selected = 0
    maximum = 0
    good_count = 0

    for n in range(2, limit + 1):
        f = n**3 - n - 1
        B = isqrt(n)
        b = min(B, 5)  # M=60 is exercised at n>=25.
        M = lcm(*range(1, b + 1)) if b else 1
        r, h = smooth_rough(f, B)
        assert gcd(h, M) == 1
        assert gcd(f, n * (n - 1) * (n + 1)) == 1
        good = r <= isqrt(n)
        weight = len(divisors(r)) if good else 0
        maximum = max(maximum, weight)
        target += Fraction(n % 7, 6) * weight
        bit = int(Fraction(selected) < target)
        selected += bit * weight
        assert 0 <= Fraction(selected) - target <= maximum

        if good:
            good_count += 1
            P = prime_in_class(max(h, n + 1, r), M, h, f)
            threshold = max(isqrt(h), n + 1, r)
            p = prime_in_class(threshold, M, 1, f)
            q = prime_in_class(threshold, M, h, f, {p})
            assert P > h and p * p > h and q * q > h
            assert min(P, p, q) > n + 1 and p != q
            assert f % P and f % p and f % q
            lo, hi = r * P, r * p * q
            assert lo > f and hi > f
            if n <= 80:
                assert len(divisors(r)) * 2 == len(divisors(lo))
                assert len(divisors(r)) * 4 == len(divisors(hi))
            high_prime[n] = p
            chosen[n] = bit
        else:
            lo = hi = f

        low[n], high[n], mixed[n] = lo, hi, hi if bit else lo
        fvals[n], bases[n] = f, r
        for m in (lo, hi, mixed[n]):
            assert m % M == f % M
            assert gcd(m, n * (n - 1) * (n + 1)) == 1
            for d in range(1, B + 1):
                assert (m % d == 0) == (f % d == 0)

    failures = 0
    for n in range(2, limit + 1):
        p = high_prime[n]
        if p and n + p <= limit:
            assert high[n] % p == 0 and fvals[n] % p != 0
            assert fvals[n + p] % p == fvals[n] % p
            assert high[n + p] % p != 0
            failures += 1

    assert good_count > 0 and failures > 0
    print(f"Exact smooth/rough, value congruence and triangular tests through n={limit}; "
          f"{good_count} good inputs.")
    print(f"Exact weighted rounding, divisor factors and {failures} growing-prime "
          "periodicity failures verified.")


if __name__ == "__main__":
    main()
