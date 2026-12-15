#!/usr/bin/env python3
"""Finite consistency checks for the three reflected factorial-product bands.

The limiting constants are proved in SpecialPrimeProductOrbits478.md; this
program checks finite identities and the ordered-root moments, not limits.
"""
from math import isqrt
from sys import argv


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def check(p):
    assert p > 3 and is_prime(p)
    q = p - 1
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    bands = [set(), set(), set()]
    for s in range(3):
        for n in range(s + 1, p):
            product = f[n] * f[p + s - n] % p
            falling = 1
            for j in range(s + 1):
                falling = falling * (n - j) % p
            signed = falling if (n - s) % 2 == 0 else (-falling) % p
            assert product == signed
            bands[s].add(product)
    evens = set(range(2, p, 2))
    assert bands[0] == evens

    minus = bytearray(p)
    plus = bytearray(p)
    cubic = bytearray(p)
    for n in range(1, p):
        t2 = n * (n - 1) % p
        if n % 2 == 0:
            minus[-t2 % p] += 1
            cubic[n * (n - 1) * (n - 2) % p] += 1
        else:
            plus[t2] += 1
    for t in range(1, p, 2):
        assert (minus[t] > 0 or plus[t] > 0) == (t in bands[1])
        assert (cubic[t] > 0) == (t in bands[2])

    squares = {x*x % p for x in range(p)}
    good = set()
    for t in range(1, p, 2):
        if (1 + 4*t) % p not in squares and (1 - 4*t) % p not in squares:
            good.add(t)
    assert not (good & bands[0] or good & bands[1])
    U = sum(cubic[t] for t in good)
    V = sum(cubic[t]*(cubic[t]-1) for t in good)
    W = sum(cubic[t]*(cubic[t]-1)*(cubic[t]-2) for t in good)
    T = sum(cubic[t] > 0 for t in good)
    assert U - V//2 + W//6 == T

    S2 = bands[0] | bands[1]
    S3 = S2 | bands[2]
    # The quadratic roots pair within the same parity, except possibly at
    # a single central root in either quadratic branch.
    odd2 = sum(t in bands[1] for t in range(1, p, 2))
    formula2 = sum(2*minus[t] + 2*plus[t] - minus[t]*plus[t]
                   for t in range(1, p, 2))
    assert abs(formula2 - 4*odd2) <= 8
    extra = sum(t in bands[2] and t not in bands[1]
                for t in range(1, p, 2))
    formula3 = sum((cubic[t] > 0)*(2-minus[t])*(2-plus[t])
                   for t in range(1, p, 2))
    assert abs(formula3 - 4*extra) <= 8
    visited = set()
    full = total = 0
    for a in range(1, p):
        if a in visited:
            continue
        ia = pow(a, -1, p)
        orbit = {a, -a % p, ia, -ia % p}
        visited |= orbit
        if len(orbit) == 4:
            total += 1
            full += orbit <= S3
    assert full >= len(S3) - 3*q/4 - 1

    maxerr = 0.0
    for k in range(1, 4):
        for s in range(2):
            for z in range(2):
                actual = 0
                for t in range(1, p, 2):
                    r = cubic[t]
                    falling = 1
                    for j in range(k):
                        falling *= r-j
                    actual += falling * (minus[t] if s else 1) * (plus[t] if z else 1)
                expected = p / 2**(k+s+z+1)
                maxerr = max(maxerr, abs(actual-expected) / p)
    print(f"p={p:8d}  |B0 U B1|/p={len(S2)/p:.9f}  "
          f"|B0 U B1 U B2|/p={len(S3)/p:.9f}  "
          f"full 4-orbits/p={full/p:.9f}  "
          f"largest root-moment error/p={maxerr:.6g}")
    print(f"  (U,V,W,T)/p=({U/p:.7f},{V/p:.7f},{W/p:.7f},{T/p:.7f}); "
          f"full={full}/{total}")


if __name__ == '__main__':
    ps = [int(x) for x in argv[1:]] or [101, 1009, 10007, 100003]
    for p in ps:
        check(p)
