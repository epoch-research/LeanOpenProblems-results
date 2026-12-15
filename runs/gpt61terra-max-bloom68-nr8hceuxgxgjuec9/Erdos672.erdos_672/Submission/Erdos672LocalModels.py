#!/usr/bin/env python3
"""Exact, finite certificate for the valuation countermodel in Erdos672LocalModels.md.

Standard library only. This checks actual arithmetic progressions at the listed
small primes; it does NOT claim that the full product is a square or a cube.
"""
from math import gcd, isqrt, prod

K = 35
P = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
N = 371573161816091176229378128320735345825789452387372027201091103419109352

# Exact cube-free and squarefree kernels restricted to primes < 35.
CUBE = (
    7, 247, 2, 115, 12, 1, 22, 21, 10, 1, 18, 289, 4, 15, 182, 1, 3,
    11, 10, 9, 1444, 7, 6, 1, 1, 3, 1058, 13, 183260, 1, 2, 3, 1, 5, 6,
)
SQUARE = (
    14, 57, 2, 115, 3, 1, 22, 21, 5, 1, 2, 17, 1, 15, 182, 1, 6,
    11, 10, 1, 19, 7, 6, 1, 1, 3, 46, 13, 255, 1, 2, 3, 2, 5, 6,
)


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def is_cube(x):
    assert x > 0
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**3 < x:
            lo = mid + 1
        else:
            hi = mid
    return lo**3 == x


def proper_subaps(min_length):
    for h in range(1, (K - 1) // (min_length - 1) + 1):
        for a in range(K - (min_length - 1) * h):
            for length in range(min_length, (K - 1 - a) // h + 2):
                if length != K:
                    yield a, h, length


terms = [N + i for i in range(K)]
vp = [[valuation(x, p) for x in terms] for p in P]
product = prod(terms)
assert gcd(N, 1) == 1 and all(x > 0 for x in terms)

# The entire product is a sixth power in Q_p for every p < K. For p=2,
# a unit is a square iff 1 mod 8 and every odd unit is a cube; for p=3,
# a unit 1 mod 9 is both a square and a cube; at the other listed primes
# Hensel applies to x^6 when the unit is 1 mod p.
for p, row in zip(P, vp):
    exponent = sum(row)
    assert exponent % 6 == 0
    unit = product // p**exponent
    modulus = 8 if p == 2 else 9 if p == 3 else p
    assert unit % modulus == 1, (p, exponent, unit % modulus)

assert tuple(prod(p**(row[i] % 3) for p, row in zip(P, vp))
             for i in range(K)) == CUBE
assert tuple(prod(p**(row[i] % 2) for p, row in zip(P, vp))
             for i in range(K)) == SQUARE
assert prod(CUBE) == 6746328388800**3
assert prod(SQUARE) == 101194925832000**2

# A genuine integer tuple with precisely these finite-support valuation rows.
# It is NOT an arithmetic progression, despite matching one locally at every p.
model_terms = tuple(prod(p**row[i] for p, row in zip(P, vp)) for i in range(K))
assert model_terms == (
    56, 10681157097, 2, 115, 12, 1, 13086113062, 21, 80, 1, 18,
    1419857, 4, 15, 161525669942, 1, 24, 11, 10, 9, 9904396, 7, 6,
    15625, 4096, 3, 12872686, 13, 6585814620, 1, 2, 3, 8, 5, 6,
)
assert prod(model_terms) == 1732842634723200**6
assert all((j - i) % gcd(model_terms[i], model_terms[j]) == 0
           for i in range(K) for j in range(i + 1, K))
assert all((j - i) % gcd(CUBE[i], CUBE[j]) == 0
           for i in range(K) for j in range(i + 1, K))
assert all((j - i) % gcd(SQUARE[i], SQUARE[j]) == 0
           for i in range(K) for j in range(i + 1, K))

cube_count = 0
for a, h, length in proper_subaps(3):
    cube_count += 1
    z = prod(CUBE[a + j*h] for j in range(length))
    assert not is_cube(z), ("cube", a, h, length)
assert cube_count == 1378

square_count = 0
for a, h, length in proper_subaps(4):
    square_count += 1
    z = prod(SQUARE[a + j*h] for j in range(length))
    assert isqrt(z)**2 != z, ("square", a, h, length)
assert square_count == 1089

cube_good = [i for i, a in enumerate(CUBE) if a == 1]
square_good = [i for i, a in enumerate(SQUARE) if a == 1]
assert cube_good == [5, 9, 15, 23, 24, 29, 32]
assert square_good == [5, 9, 12, 15, 19, 23, 24, 29]
assert not any(CUBE[a] == CUBE[a+h] == CUBE[a+2*h]
               for h in range(1, 18) for a in range(K-2*h))
assert not any(SQUARE[a] == SQUARE[a+h] == SQUARE[a+2*h] == SQUARE[a+3*h]
               for h in range(1, 12) for a in range(K-3*h))

# The actual product is NOT a sixth power: this is not a counterexample to
# Erdős 672. p=37 > K divides only the index-23 term, to exponent one.
assert [valuation(x, 37) for x in terms] == [0]*23 + [1] + [0]*11

# These illustrate the distinction between valuation feasibility and the
# stronger, globally fixed-coefficient local equations.
assert SQUARE[:3] == (14, 57, 2)
assert CUBE[:3] == (7, 247, 2)
assert {pow(t, 3, 7) for t in range(1, 7)} == {1, 6}
assert 4 not in {pow(t, 3, 7) for t in range(1, 7)}

print("k=35, d=1: product is a sixth power in Q_p for all 11 primes p<35")
print("the finite-support valuation tuple has exact product 1732842634723200^6")
print("1378 proper sub-APs of length >=3: no cube product")
print("1089 proper sub-APs of length >=4: no square product")
print("candidate cube indices:", cube_good)
print("candidate square indices:", square_good)
print("no three equally cube-kernelled terms in AP; no four equally square-kernelled terms in AP")
print("the actual full product has v_37=1, so it is not a perfect power")
