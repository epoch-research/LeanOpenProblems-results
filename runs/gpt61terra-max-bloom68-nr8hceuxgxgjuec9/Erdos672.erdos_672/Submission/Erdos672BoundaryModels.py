#!/usr/bin/env python3
"""Exact checks for the fixed-kernel adelic boundary models in the companion note."""
from math import factorial, isqrt, prod


def squarefree_kernel(n):
    assert n > 0
    out = 1
    p = 2
    while p*p <= n:
        parity = 0
        while n % p == 0:
            n //= p
            parity ^= 1
        if parity:
            out *= p
        p += 1
    return out*n


def is_square(n):
    return isqrt(n)**2 == n


def proper_square_aps(A):
    k = len(A)
    hits = []
    count = 0
    for h in range(1, (k-1)//3 + 1):
        for start in range(k-3*h):
            value = 1
            for last in range(start, k, h):
                value *= A[last]
                length = (last-start)//h + 1
                if 4 <= length < k:
                    count += 1
                    if is_square(value):
                        hits.append((start, h, length, value))
    return count, hits


def no_equal_four(A):
    k = len(A)
    return not any(len({A[a+j*h] for j in range(4)}) == 1
                   for h in range(1, (k-1)//3+1)
                   for a in range(k-3*h))


# The fixed coefficients at the rational boundary progression 0,1,...,k-1.
for k in (6, 35):
    A = [squarefree_kernel(factorial(k-1))] + [squarefree_kernel(i) for i in range(1, k)]
    assert is_square(prod(A))
    assert no_equal_four(A)
    if k == 6:
        assert A == [30, 1, 2, 3, 1, 5]
        assert proper_square_aps(A) == (5, [])
        print("k=6 kernels", A, "; no proper length>=4 square subproduct; no 4 equal kernels")
    else:
        assert A[0] == 64822395
        count, hits = proper_square_aps(A)
        assert count == 1089 and hits == [(10, 5, 5, 22500)]
        assert [i for i, a in enumerate(A) if a == 1] == [1, 4, 9, 16, 25]
        print("k=35: 1089 proper APs; sole square product is indices 10,15,20,25,30")
        print("at the boundary, division by 5 gives 2*3*4*5*6=720; the odd v_5 persists locally")
        assert prod((2, 3, 4, 5, 6)) == 720 and not is_square(720)
        n = A[0] * 5**10  # epsilon_5=5^5; d=1-n is a 5-adic unit
        def v5(x):
            e = 0
            while x % 5 == 0:
                x //= 5
                e += 1
            return e
        subvals = [v5(i - (i-1)*n) for i in (10, 15, 20, 25, 30)]
        assert subvals == [1, 1, 1, 2, 1]
        assert sum(subvals) - 5 == 1  # valuation after the forced gcd 5


# The analogous fixed-kernel boundary model for cubes at the first unsolved k.
def factorization(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def cube_kernel(n):
    return prod(p**(e % 3) for p, e in factorization(n).items())


def is_cube(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while lo < hi:
        m = (lo+hi)//2
        if m**3 < n:
            lo = m+1
        else:
            hi = m
    return lo**3 == n

k = 35
R3 = prod(p**((-e) % 3) for p, e in factorization(factorial(34)).items())
C = [R3] + [cube_kernel(i) for i in range(1, 35)]
assert R3 == 83568116793575050
assert prod(C) == 60649492215312000**3
cube_count = 0
for h in range(1, (k-1)//2+1):
    for a in range(k-2*h):
        value = 1
        for last in range(a, k, h):
            value *= C[last]
            length = (last-a)//h+1
            if 3 <= length < k:
                cube_count += 1
                assert not is_cube(value), (a, h, length)
assert cube_count == 1378
assert not any(C[a] == C[a+h] == C[a+2*h]
               for h in range(1, (k-1)//2+1) for a in range(k-2*h))
assert [i for i, a in enumerate(C) if a == 1] == [1, 8, 27]
# In the local construction choose epsilon_p to be a square and each
# perturbation to be a square too. These then are its exact squareclasses.
B = [squarefree_kernel(R3)] + [squarefree_kernel(i) for i in range(1, 35)]
assert B[0] == 442
assert proper_square_aps(B) == (1089, [(10, 5, 5, 22500)])
# At p=5, epsilon=5^10 is the explicit construction and v_5(n)>=3.
n = R3 * 5**30
subvals = []
for i in (10, 15, 20, 25, 30):
    x = i-(i-1)*n
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    subvals.append(v)
assert subvals == [1, 1, 1, 2, 1]
print("k=35 cubes: all 1378 proper AP products of length>=3 are noncubes")
print("no 3 equal cube kernels; squareclasses have the same sole, nonprimitive, square sub-AP")

