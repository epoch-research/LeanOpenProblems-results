#!/usr/bin/env python3
"""Finite exact checks for the strengthened non-polynomial divisor model.

Primality is checked by trial division against an exact sieve. Floating point
is used only for the slowly varying rounding target; all divisor, congruence,
and coprimality checks use integers. This is a sanity check, not an asymptotic
proof of the model or of Erdős 975.
"""
from math import gcd, isqrt, log, sin, sqrt

from erdos975_checks import divisors
from erdos975_model_checks import primes_up_to


def stripped(n: int) -> int:
    r = 6 * n + 1
    for p in (5, 7):
        while r % p == 0:
            r //= p
    return r


def main(limit: int = 500) -> None:
    # All targets are at most 10(limit+2)^3; the extra margin covers the
    # explicitly checked finite prime searches.
    max_target = 10 * (limit + 2) ** 3 + 1_000_000
    small_primes = primes_up_to(isqrt(max_target) + 1)

    def prime(n: int) -> bool:
        assert n <= max_target
        if n < 2:
            return False
        for p in small_primes:
            if p * p > n:
                return True
            if n % p == 0:
                return n == p
        return True

    def next_prime(n: int) -> int:
        p = max(2, n + 1)
        while not prime(p):
            p += 1
        return p

    values = [0] * (limit + 1)
    bases = [stripped(n) for n in range(limit + 1)]
    divisor_lists: list[list[int]] = [[] for _ in range(limit + 1)]
    factors = [0] * (limit + 1)
    choices = [0] * (limit + 1)
    target = 0.0
    selected = 0
    maximum = 0
    values[1], divisor_lists[1] = 1, [1]
    common: dict[int, int] = {}

    for n in range(2, limit + 1):
        r = bases[n]
        assert r > 0 and r <= 6 * n + 1
        assert (6 * n + 1) % r == 0 and gcd(r, 210) == 1
        assert gcd(r, n * (n - 1) * (n + 1)) == 1
        ds = divisors(r)
        tau = len(ds)
        large = sum(d > n for d in ds)
        assert large <= 5
        maximum = max(maximum, tau)
        target += (0.5 + 0.5 * sin(sqrt(log(n)))) * tau
        e = int(selected < target)
        choices[n] = e
        selected += e * tau
        assert -1e-9 <= selected - target <= maximum + 1e-9

        if e:
            floor_t = isqrt((10 * n**3) // r)
            threshold = max(floor_t, n + 1, 7)
            p = next_prime(threshold)
            while r % p == 0:
                p = next_prime(p)
            q = next_prime(p)
            while r % q == 0:
                q = next_prime(q)
            assert p != q and p > n + 1 and q > n + 1
            assert prime(p) and prime(q) and r % p != 0 and r % q != 0
            multiplier = p * q
            roots = [1, p, q, p * q]
            factors[n] = p
        else:
            if r == 6 * n + 1:
                j = isqrt(n)
                N = (j + 1) ** 2
                if j not in common:
                    common[j] = next_prime((10 * N**3) // (6 * N + 1))
                p = common[j]
                if p <= max(n + 1, r, 7):  # finite early-index harmless adjustment
                    p = next_prime(max((10 * n**3) // r, n + 1, r, 7))
            else:
                p = next_prime(max((10 * n**3) // r, n + 1, r, 7))
            assert p > n + 1 and prime(p) and r % p != 0
            multiplier = p
            roots = [1, p]
            factors[n] = p

        m = r * multiplier
        vals = sorted(d * z for d in ds for z in roots)
        assert len(vals) == len(set(vals))
        assert all(m % d == 0 for d in vals)
        assert len(vals) == (2 + 2 * e) * tau
        assert sum(d <= n for d in vals) == tau - large
        assert n * n < m
        assert sum(n < d and n * d < m for d in vals) == 2 * e * tau + 2 * large
        assert gcd(m, n * (n - 1) * (n + 1)) == 1
        assert stripped(n + factors[n]) % factors[n] != 0
        if n <= 80:
            assert vals == sorted(divisors(m))
        values[n], divisor_lists[n] = m, vals

    # The fixed CRT root system is exact for every base and every q tested.
    for n in range(1, limit + 1):
        for q in range(1, limit + 1):
            crt = gcd(q, 210) == 1 and (6*n+1) % q == 0
            assert (bases[n] % q == 0) == crt
            if q <= n:
                assert (values[n] % q == 0) == crt

    # Check the uniform aggregate small-divisor error against the explicit
    # O(y) bound proved by counting d|r with n*d < y.
    for x in (30, 75, 150, 300, 500):
        freq_m = [0] * (x + 1)
        freq_base = [0] * (x + 1)
        for n in range(1, x + 1):
            for d in divisor_lists[n]:
                if d <= x:
                    freq_m[d] += 1
            for d in divisors(bases[n]):
                if d <= x:
                    freq_base[d] += 1
        actual = baseline = 0
        for y in range(1, x + 1):
            actual += freq_m[y]
            baseline += freq_base[y]
            bound = 3 * sum(y // (d*d) + 1 for d in range(1, isqrt(7*y) + 1))
            assert 0 <= actual - baseline <= bound

    # 10(X^3-X)-1 is irreducible mod 3 (degree three, no roots) and has
    # no roots modulo 2,3,5,7, so its local exclusions match the model.
    for p in (2, 3, 5, 7, 13):
        assert all((10*(a**3-a)-1) % p for a in range(p))

    assert gcd(13, 210) == 1 and (6 * 2 + 1) % 13 == 0
    print(f'Stripped model: exact divisor identities, coprimality and CRT tested through n={limit}.')
    print('Uniform small-divisor bounds checked at five cutoffs; cubic local exclusions and the model mismatch at 13 verified.')
    print(f'Finite model used {sum(choices)} double-prime and {limit-1-sum(choices)} single-prime choices.')


if __name__ == '__main__':
    main()
