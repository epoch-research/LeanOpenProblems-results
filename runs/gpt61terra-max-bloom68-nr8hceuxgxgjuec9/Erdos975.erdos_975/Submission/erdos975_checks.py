#!/usr/bin/env python3
"""Finite checks for the arithmetic identities in Erdos975Research.md.

This is a sanity check, not a proof of any asymptotic statement.  It uses
only the Python standard library and leaves Spec.lean untouched.
"""

from cmath import exp, pi
from functools import lru_cache
from math import gcd, isqrt


@lru_cache(None)
def divisors(m: int) -> tuple[int, ...]:
    if m <= 0:
        return ()
    ds = []
    for d in range(1, isqrt(m) + 1):
        if m % d == 0:
            ds.append(d)
            if d * d != m:
                ds.append(m // d)
    return tuple(ds)


def check_partition(f, x: int) -> tuple[int, int, int, int]:
    fx = f(x)
    assert all(f(n) <= fx for n in range(1, x + 1))
    total = small = middle = band = remainder = bad_total = bad_small = 0
    diagonal_small = diagonal_middle = crossing = 0
    for n in range(1, x + 1):
        m = f(n)
        ds = divisors(m)
        if m <= 0:
            continue
        nsmall = sum(d <= x for d in ds)
        total += len(ds)
        small += nsmall
        assert m > n * n
        local_small = sum(d <= n for d in ds)
        local_middle = sum(n < d and n * d < m for d in ds)
        assert len(ds) == 2 * local_small + local_middle
        diagonal_small += local_small
        diagonal_middle += local_middle
        crossing += sum(n < d <= x for d in ds)
        band += sum(x < d and x * d <= fx for d in ds)
        middle += sum(x < d and x * d < m for d in ds)
        remainder += sum(r <= x and x * r < m and x * m <= fx * r for r in ds)
        if m <= x * x:
            bad_total += len(ds)
            bad_small += nsmall
        else:
            assert len(ds) == 2 * nsmall + sum(x < d and x * d < m for d in ds)
    assert total + 2 * bad_small + remainder == 2 * small + band + bad_total
    assert band == middle + remainder
    assert total == 2 * diagonal_small + diagonal_middle
    assert small - diagonal_small == crossing
    root_bound = sum(
        sum(f(r) % q == 0 for r in range(q)) for q in range(1, x + 1)
    )
    assert crossing <= root_bound
    return total, small, band, remainder


def check_fourier(f, x: int, q: int) -> None:
    assert 0 < x < q
    roots = [r for r in range(q) if f(r) % q == 0]
    nroots = sum(f(n) % q == 0 for n in range(1, x + 1))
    error = sum(
        sum(exp(2j * pi * h * r / q) for r in roots)
        * sum(exp(-2j * pi * h * n / q) for n in range(1, x + 1))
        / q
        for h in range(1, q)
    )
    assert abs(error - (nroots - x * len(roots) / q)) < 1e-9


def main() -> None:
    polynomials = {
        "Selmer cubic": lambda n: n**3 - n - 1,
        "Selmer quartic": lambda n: n**4 - n - 1,
        "nonmonic cubic": lambda n: 2 * n**3 - 3 * n + 5,
    }
    for name, f in polynomials.items():
        for x in range(3, 150):
            check_partition(f, x)
        print(f"{name}: exact divisor identities verified for 147 cutoffs")

    cubic = polynomials["Selmer cubic"]
    for x in range(2, 500):
        assert cubic(x) // x == x * x - 2
        ds = divisors(cubic(x))
        assert sum(x < d and x * d < cubic(x) for d in ds) == sum(
            x < d <= x * x - 2 for d in ds
        )
    # Exact Farey/unimodular formulation of all middle factor pairs.
    for n in range(2, 500):
        m = cubic(n)
        for q in divisors(m):
            if not (n < q and n * q < m):
                continue
            k = m // q
            a, r = divmod(q, n)
            b, s = divmod(k, n)
            assert 1 <= a and 1 <= b and 1 <= r < n and 1 <= s < n
            assert (r * s + 1) % n == 0
            t = (r * s + 1) // n
            assert 1 <= t < n and r * s - t * n == -1
            h = n - a * b
            assert 1 <= h <= a + b
            assert n * h == a * s + b * r + t + 1
            assert n*n*(h) - n*a*s - n*b*r - r*s == n + 1

    # Conversely enumerate the determinant equations for small n and recover
    # precisely the ordered middle factors, with no missing or extra points.
    for n in range(2, 70):
        m = cubic(n)
        direct = {q for q in divisors(m) if n < q and n*q < m}
        recovered = set()
        for a in range(1, n):
            for b in range(1, (n-1)//a + 1):
                h = n - a*b
                if h > a+b:
                    continue
                for r in range(1, n):
                    if gcd(r, n) != 1:
                        continue
                    s = (-pow(r, -1, n)) % n
                    t = (r*s+1) // n
                    if n*h == a*s + b*r + t + 1:
                        q, k = a*n+r, b*n+s
                        assert q*k == m and n < q and n < k
                        recovered.add(q)
        assert direct == recovered
    print('Cubic unimodular reciprocity verified in both directions through n=69')

    for x, q in [(5, 7), (10, 17), (11, 83), (30, 127)]:
        check_fourier(cubic, x, q)
    print("Cubic cutoff and four exact Fourier identities verified")


if __name__ == "__main__":
    main()
