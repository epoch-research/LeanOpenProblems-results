#!/usr/bin/env python3
"""Exact finite checks for Erdos975SquareRoot.md; not an asymptotic proof."""
from bisect import bisect_left
from functools import lru_cache
from math import gcd, isqrt


@lru_cache(None)
def divisors(m):
    if m <= 0:
        return ()
    ans = []
    for d in range(1, isqrt(m) + 1):
        if m % d == 0:
            ans.append(d)
            if d * d != m:
                ans.append(m // d)
    return tuple(sorted(ans))


def pointwise():
    for m in range(5000):
        D = divisors(m)
        for B in range(1, 60):
            L = m // B
            small = sum(d <= B for d in D)
            diagonal = sum(d * d == m for d in D)
            overshoot = sum(d <= B and d * d > m for d in D)
            half = sum(B < d and d * d <= m for d in D)
            band = sum(B < d <= L for d in D)
            switch = sum(d <= B and B < m // d <= L for d in D)
            square_above = sum(B < d and d * d == m for d in D)
            assert len(D) + diagonal + 2 * overshoot == 2 * small + 2 * half
            assert band + square_above == 2 * half + switch
    print('295,000 exact hyperbola and fixed-band identities checked')


def polynomials():
    polys = {
        'Selmer cubic': lambda n: n**3 - n - 1,
        'Selmer quartic': lambda n: n**4 - n - 1,
        'nonmonic cubic': lambda n: 2*n**3 - 3*n + 5,
    }
    for name, f in polys.items():
        for x in range(3, 81):
            values = [f(n) for n in range(1, x + 1)]
            assert values == sorted(values)
            S = A = R = square = over = T = switch = square_above = 0
            for m in values:
                if m <= 0:
                    continue
                D = divisors(m)
                S += len(D)
                A += sum(d <= x for d in D)
                R += sum(x < d and d * d <= m for d in D)
                square += int(isqrt(m)**2 == m)
                over += sum(d <= x and d * d > m for d in D)
                T += sum(x < d <= f(x) // x for d in D)
                switch += sum(d <= x and x < m // d <= f(x) // x for d in D)
                square_above += int(isqrt(m) > x and isqrt(m)**2 == m)
            assert S + square + 2 * over == 2 * A + 2 * R
            assert T + square_above == 2 * R + switch
            # Independent inversion of f(n)>=q^2 and direct congruence count.
            roots_R = 0
            for q in range(x + 1, isqrt(f(x)) + 1):
                first = bisect_left(values, q * q)
                roots_R += sum(values[j] % q == 0 for j in range(first, x))
            assert R == roots_R
        print(f'{name}: hyperbola identities and moving root boundary through x=80')


def cubic_bilinear():
    for n in range(2, 101):
        m = n**3 - n - 1
        direct = {q for q in divisors(m) if n < q and q*q <= m}
        recovered = set()
        for a in range(1, isqrt(n - 1) + 1):
            for b in range(a, (n - 1) // a + 1):
                if n > a*b + a + b:
                    continue
                for r in range(1, n):
                    if gcd(r, n) != 1:
                        continue
                    s = (-pow(r, -1, n)) % n
                    t = (r*s + 1) // n
                    if n*(n - a*b) != a*s + b*r + t + 1:
                        continue
                    q, k = a*n + r, b*n + s
                    if q <= k:
                        assert 1 <= t < n and q*k == m
                        recovered.add(q)
        assert direct == recovered, (n, direct, recovered)
    print('Cubic half-hyperbola and determinant-cell bijection through n=100')


def simple_root_classes():
    polys = [
        (lambda n: n**3 - n - 1, lambda n: 3*n*n - 1),
        (lambda n: n**4 - n - 1, lambda n: 4*n**3 - 1),
        (lambda n: 2*n**3 - 3*n + 5, lambda n: 6*n*n - 3),
    ]
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    tested = 0
    for f, derivative in polys:
        for p in primes:
            roots = [r for r in range(p) if f(r) % p == 0]
            if any(derivative(r) % p == 0 for r in roots):
                continue
            valuation_one = sum(f(r) % p == 0 and f(r) % (p*p) != 0
                                for r in range(p*p))
            assert valuation_one == len(roots) * (p - 1)
            tested += 1
    print(f'{tested} simple-root p-adic square-exclusion tests passed')


if __name__ == '__main__':
    pointwise()
    polynomials()
    cubic_bilinear()
    simple_root_classes()
