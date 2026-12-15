#!/usr/bin/env python3
"""Exact arithmetic checks for Erdos672UniformOddSieve.md (stdlib only)."""
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path


def primes_below(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, isqrt(p)+1))]


def vp(x, p):
    x = abs(x)
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def deep(k, ell, p, j):
    r = [vp(i-j, p) % ell if i != j else 0 for i in range(k)]
    r[j] = -sum(r) % ell
    return tuple(r)


def coeffs(k, ell, labels):
    P = primes_below(k)
    rows = {p: deep(k, ell, p, labels[p]) if p in labels else (0,) * k for p in P}
    return rows, [prod(p**rows[p][i] for p in P) for i in range(k)]


def match_indices(a, Q, ell, indices, tau):
    x = [pow(a[i], (Q-1)//ell, Q) for i in indices]
    y = [1 if tau is None else pow((tau+i) % Q, (Q-1)//ell, Q) for i in indices]
    keep = [(u, v) for u, v in zip(x, y) if v]
    assert keep
    return all(u * keep[0][1] % Q == keep[0][0] * v % Q for u, v in keep)


def all_matches(a, Q, ell, indices):
    return [t for t in list(range(Q))+[None] if match_indices(a, Q, ell, indices, t)]


def main():
    # The general example uses a single shifted 11-row.  This finite check is
    # only a sanity check of the separately proved, uniform Bertrand argument.
    for k in (35, 36, 37, 39, 45, 70, 100):
        for ell in (3, 5, 7, 11, 13):
            P = primes_below(k)
            labels = {p: (1 if p == 11 else 0) for p in P}
            rows, _ = coeffs(k, ell, labels)
            big = next(p for p in P if 2*p > k and p != 11)
            assert [j for j in range(k) if deep(k, ell, big, j) == rows[big]] == [0]
            assert rows[11][12] == 1 and deep(k, ell, 11, 0)[12] == 0
            assert all(sum(row) % ell == 0 for row in rows.values())

    k = 35
    P = primes_below(k)
    R, a = coeffs(k, 3, {p: (1 if p == 11 else 0) for p in P})
    assert a == [83568116793575050, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 1,
                 132, 13, 14, 15, 2, 17, 18, 19, 20, 21, 2, 253, 3, 25,
                 26, 1, 28, 29, 30, 31, 4, 3, 374]
    assert prod(a) == 60649492215312000**3
    assert [j for j in range(k) if deep(k, 3, 19, j) == R[19]] == [0]
    assert [j for j in range(k) if deep(k, 3, 11, j) == R[11]] == [1]
    for Q in (37, 43, 61, 193):
        assert pow(11, (Q-1)//3, Q) == 1
        assert all(pow(a[i], (Q-1)//3, Q) == pow(i, (Q-1)//3, Q) for i in range(1, k))
        assert match_indices(a, Q, 3, range(k), 0)
    assert all_matches(a, 67, 3, (1, 2, 22)) == [3, 8, 9, 20, 26, 40, 63]
    assert not all_matches(a, 67, 3, (1, 2, 22, 24))
    assert (a[1], a[2], a[22], a[24]) == (1, 2, 2, 3)
    assert (pow(2, 22, 67), pow(3, 22, 67), pow(11, 22, 67)) == (37, 1, 29)
    # The profile in fact fails the full system at 7, not merely Q=67.
    assert a[1] == a[11] == 1 and R[7] != (0,)*k
    assert pow(11, 2, 7) != 1

    # One common positive primitive AP can realize the small rows and the
    # complete fixed-core local equations at 37,43,61.  193 divides the
    # first term to exponent one, so the product is certainly not a cube.
    n = 4613901043120183416349672559116309642997412593925341185415984410800000
    assert n > 0 and gcd(n, 1) == 1
    for p in P:
        got = tuple((vp(n+i, p) % 3 if (n+i) % p == 0 else 0) for i in range(k))
        assert got == R[p]
    for Q in (37, 43, 61):
        assert vp(n, Q) == 3
        assert (n//Q**3)*pow(a[0], -1, Q) % Q == 1
        for i in range(1, k):
            ratio = ((n+i) % Q)*pow(a[i], -1, Q) % Q
            assert ratio and pow(ratio, (Q-1)//3, Q) == 1
    assert vp(n, 193) == 1 and all((n+i) % 193 for i in range(1, k))
    # Yet the necessary character test at 193 still passes after omitting i=0.
    assert match_indices(a, 193, 3, range(k), 0)

    # A true four-cycle cancellation at Q=97, with no active row invisible
    # there; at Q=163 all four active primes are invisible.
    k2 = 39
    labels = {17: 23, 23: 0, 31: 37, 37: 0}
    R2, b = coeffs(k2, 3, labels)
    assert [(i, v) for i, v in enumerate(b) if v != 1] == [
        (0, 724201), (6, 527), (23, 6647), (37, 35557)]
    assert prod(b) == 448477**3
    assert [j for j in range(k2) if deep(k2, 3, 23, j) == R2[23]] == [0]
    assert [j for j in range(k2) if deep(k2, 3, 31, j) == R2[31]] == [37]
    assert all(pow(p, 54, 163) == 1 for p in labels)
    assert [pow(p, 32, 97) for p in (17, 23, 31, 37)] == [61, 61, 35, 35]
    assert 61*35 % 97 == 1 and all(pow(x, 32, 97) == 1 for x in b)
    assert match_indices(b, 97, 3, range(k2), None)
    assert match_indices(b, 163, 3, range(k2), None)
    assert all_matches(b, 43, 3, (0, 16, 24)) == [1, 2, 7, 19, 23]
    assert not all_matches(b, 43, 3, (0, 16, 24, 37))

    bound = 4*35**2*3**68
    assert bound == 1362829108274098205160700303535628900
    genus = 1 + 3**33*((3-1)*35-2*3)//2
    assert genus == 177889938129776737
    spec = Path(__file__).with_name('Spec.lean')
    digest = sha256(spec.read_bytes()).hexdigest()
    assert digest == '3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832'
    print('general mixed-profile samples: verified')
    print('k=35: Q=37,43,61,193 pass; Q=67 fails; CRT progression and 193-adic obstruction verified')
    print('k=39 four-cycle: Q=163,97 pass with nonzero active 97-characters; Q=43 fails')
    print(f'k=35 ell=3: sufficient large-Q bound={bound}, Kummer-curve genus={genus}')
    print(f'Spec.lean SHA-256={digest}')


if __name__ == '__main__':
    main()
