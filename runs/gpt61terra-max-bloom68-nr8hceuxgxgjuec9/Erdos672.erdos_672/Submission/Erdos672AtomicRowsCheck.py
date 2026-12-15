#!/usr/bin/env python3
"""Finite independent checks only; the universal results are Lean theorems."""

from math import factorial, gcd, prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = 3
    while r * r <= n:
        if n % r == 0:
            return False
        r += 2
    return True


def nextprime(n):
    n += 1
    while not is_prime(n):
        n += 1
    return n


def primerange(a, b):
    return (n for n in range(a, b) if is_prime(n))


def v(n, r):
    assert n > 0
    z = 0
    while n % r == 0:
        n //= r
        z += 1
    return z

checks = 0
for k in range(4, 14):
    F = factorial(k - 1)
    # l >= k-1, including composite exponents as well as primes >= 5
    for ell in (k - 1, int(nextprime(k)), int(nextprime(2 * k))):
        rows = list(primerange(2, k))
        cols = [tuple((-v(F, r) if i == 0 else v(i, r)) % ell for r in rows)
                for i in range(k)]
        assert all(sum(col[j] for col in cols) % ell == 0 for j in range(len(rows)))
        assert len(set(cols)) == k, (k, ell)
        good = {mask for mask in range(1 << k)
                if all(sum(cols[i][j] for i in range(k) if (mask >> i) & 1) % ell == 0
                       for j in range(len(rows)))}
        expected = {0, 2, (1 << k) - 1, ((1 << k) - 1) ^ 2}
        assert good == expected, (k, ell, good)
        for m in range(2, k):
            for h in range(1, (k - 1) // (m - 1) + 1):
                for a in range(k - (m - 1) * h):
                    mask = sum(1 << (a + j * h) for j in range(m))
                    assert mask not in good
        # Increasing synthetic factors with all-prime constraints and exact gcds.
        x = max(F, k)
        primes = []
        for _ in range(k - 1):
            x = int(nextprime(x))
            primes.append(x)
        A = [F ** (ell - 1)] + [i * primes[i - 1] ** ell for i in range(1, k)]
        assert all(A[i] < A[i + 1] for i in range(k - 1))
        assert prod(A) == (F * prod(primes)) ** ell
        assert all(gcd(A[i], A[j]) == gcd(A[i], j - i)
                   for i in range(k) for j in range(i + 1, k))
        assert all(tuple(v(A[i], r) % ell for r in rows) == cols[i] for i in range(k))
        assert all(v(A[i], r) % ell == 0 for i in range(k) for r in primes)
        assert 2 * A[1] < A[0] + A[2]
        checks += 1
print(f'{checks} full atomic profile / synthetic factor tests (k=4..13): OK')

# Nonprimitive selected subprogressions, for many prime exponents and m < p.
for p in primerange(5, 54):
    for m in range(2, p):
        a = (-pow(m, -1, p)) % p
        b = (m * a + 1) // p
        c = factorial(m) ** a
        assert prod(c + i * c for i in range(m)) == (factorial(m) ** b) ** p
        assert gcd(c, c) == c > 1
        assert v(factorial(m), 2) < p
        assert any(v(factorial(m), r) % p for r in primerange(2, m + 1))
print('Nonprimitive normalization family, all p<=53 and 2<=m<p: OK')
print('Explicit fifth-power example:', [24**4,29**5,2*31**5,3*37**5,4*41**5])
