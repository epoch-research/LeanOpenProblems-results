#!/usr/bin/env python3
"""Finite exact checks of the sparse-exception refinement of the local model.

The analytic construction in the report uses a very slowly growing modulus
and Chebotarev to select globally distinct primes with <=1 cubic root.  This
finite test searches directly; it is not a proof of Chebotarev or asymptotics.
Root counts are computed exactly via gcd(X^p-X, X^3-X-1) over F_p and checked
against brute force for small primes.  All divisibility tests use integers.
"""
from math import gcd, isqrt, lcm

from erdos975_checks import divisors
from erdos975_local_model_checks import is_prime, smooth_rough


def trim(a: list[int], p: int) -> list[int]:
    a = [v % p for v in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def mul_mod_f(a: list[int], b: list[int], p: int) -> list[int]:
    """Product modulo X^3-X-1, represented in degrees 0,1,2."""
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    for k in (4, 3):
        c[k - 2] += c[k]
        c[k - 3] += c[k]
    return [v % p for v in c[:3]]


def rem_poly(a: list[int], b: list[int], p: int) -> list[int]:
    a, b = trim(a, p), trim(b, p)
    assert b
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] * inv % p
        for i, v in enumerate(b):
            a[i + shift] = (a[i + shift] - c * v) % p
        a = trim(a, p)
    return a


def root_count(p: int) -> int:
    assert is_prime(p)
    a, b, exp = [1, 0, 0], [0, 1, 0], p
    while exp:
        if exp & 1:
            a = mul_mod_f(a, b, p)
        b = mul_mod_f(b, b, p)
        exp //= 2
    a[1] -= 1
    a, b = [-1, -1, 0, 1], trim(a, p)
    while b:
        a, b = b, rem_poly(a, b, p)
    return len(trim(a, p)) - 1


def prime_in_class(threshold: int, modulus: int, residue: int,
                   original: int, used: set[int]) -> int:
    residue %= modulus
    p = (threshold // modulus) * modulus + residue
    if p <= threshold:
        p += modulus
    while (not is_prime(p) or p in used or original % p == 0 or root_count(p) > 1):
        p += modulus
    used.add(p)
    return p


def omega(n: int) -> int:
    result, p = 0, 2
    while p * p <= n:
        if n % p == 0:
            result += 1
            while n % p == 0:
                n //= p
        p += 1
    return result + int(n > 1)


def main(limit: int = 500) -> None:
    for p in range(2, 1000):
        if is_prime(p):
            assert root_count(p) == sum((n**3 - n - 1) % p == 0 for n in range(p))

    fvals = [1] * (limit + 1)
    models = [[1] * (limit + 1) for _ in range(3)]
    factors = [[1] * (limit + 1) for _ in range(3)]
    selected_prime = [0] * (limit + 1)
    used: set[int] = set()
    good_count = 0

    for n in range(2, limit + 1):
        f = n**3 - n - 1
        fvals[n] = f
        B = isqrt(n)  # finite exercise only; analytic theta is much smaller
        b = min(B, 5)
        M = lcm(*range(1, b + 1)) if b else 1
        r, h = smooth_rough(f, B)
        good = r <= isqrt(n)
        if good:
            good_count += 1
            P = prime_in_class(max(h, n + 1, r), M, h, f, used)
            t = max(isqrt(h), n + 1, r)
            p = prime_in_class(t, M, 1, f, used)
            q = prime_in_class(t, M, h, f, used)
            selected_prime[n] = p
            choices = (P, p * q, p * q if n % 2 else P)
            for j, s in enumerate(choices):
                models[j][n], factors[j][n] = r * s, s
            assert len({P, p, q}) == 3
            assert all(root_count(v) <= 1 for v in (P, p, q))
            assert all(f % v for v in (P, p, q))
            assert P > h and p * p > h and q * q > h
            assert all(models[j][n] % M == f % M for j in range(3))
            if n <= 80:
                dlow, dhigh, dbase = divisors(r * P), divisors(r * p * q), divisors(r)
                assert len(dlow) == 2 * len(dbase)
                assert len(dhigh) == 4 * len(dbase)
                assert [d for d in dlow if d <= n] == [d for d in dhigh if d <= n]
                assert sum(n < d and n < (r * P) // d for d in dlow) == 0
                assert sum(n < d and n < (r * p * q) // d for d in dhigh) == 2 * len(dbase)
        else:
            for j in range(3):
                models[j][n] = f
        for j in range(3):
            assert gcd(models[j][n], n * (n - 1) * (n + 1)) == 1
            for d in range(1, B + 1):
                assert (models[j][n] % d == 0) == (f % d == 0)

    for j in range(3):
        for n in range(2, limit + 1):
            for k in range(2, n):
                assert gcd(factors[j][n], factors[j][k]) == 1
        for q in range(1, limit + 1):
            roots = {n for n in range(q) if (n**3 - n - 1) % q == 0}
            exceptions = [n for n in range(1, limit + 1)
                          if models[j][n] % q == 0 and fvals[n] % q != 0]
            observed = {n % q for n in range(1, limit + 1) if models[j][n] % q == 0}
            assert len(exceptions) <= omega(q)
            assert len(observed) <= len(roots) + omega(q)
            if is_prime(q):
                assert len(observed) <= 3

    failures = 0
    for n in range(2, limit + 1):
        p = selected_prime[n]
        if p and n + p <= limit:
            assert models[1][n] % p == 0
            assert fvals[n] % p and fvals[n + p] % p
            assert models[1][n + p] % p
            failures += 1
    assert good_count and failures
    print(f"Exact finite-field root counts checked for every prime <1000; "
          f"{len(used)} distinct restricted replacement primes selected.")
    print(f"Sparse-exception, residue-count and all-prime cubic bounds checked "
          f"for q,n <= {limit} across three models.")
    print(f"Growing-prime zero-periodicity failures exhibited: {failures}.")


if __name__ == "__main__":
    main()
