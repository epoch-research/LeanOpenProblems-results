#!/usr/bin/env python3
"""Exact finite certificates for Erdos672Deletion.md (standard library only).

The asymptotic squarefree-kernel argument is in the note.  This checks its
finite exceptional range, the explicit rational inequalities, and two actual
CRT arithmetic progressions.  No computation here assumes a perfect-power
counterexample exists, and none changes Spec.lean.
"""
from math import comb, factorial, gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def primes_below(n):
    return [p for p in range(2, n) if prime(p)]


def squarefree(n):
    assert n > 0
    return all(n % (j*j) for j in range(2, isqrt(n) + 1))


def vp(n, p):
    assert n != 0 and prime(p)
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def is_square(n):
    return n >= 0 and isqrt(n)**2 == n


def M(k):
    # ceil(k/p), rounded DOWN to an even integer, at each prime p<k.
    return prod(p**(2 * (((k + p - 1)//p)//2)) for p in primes_below(k))


# All positive squarefree numbers needed for the finite part of Theorem 1.
b = []
x = 1
while len(b) < 109:
    if squarefree(x):
        b.append(x)
    x += 1
S = 1
exceptions = []
for k in range(1, 110):
    S *= b[k - 1]
    if k >= 4 and S <= M(k):
        exceptions.append(k)
assert exceptions == [4, 8]

# At k=8 the smallest eight squarefree integers supported on 2,3,5,7.
supported = []
for x in range(1, 15):
    z = x
    for p in (2, 3, 5, 7):
        while z % p == 0:
            z //= p
    if z == 1 and squarefree(x):
        supported.append(x)
assert supported == [1, 2, 3, 5, 6, 7, 10, 14]
assert prod(supported) == M(8) == 176400
assert sum(a % 2 == 0 for a in supported) == 4

# Exact inequalities used to turn the asymptotic comparison into k>=110.
assert 99**2 > 2 * 70**2                     # sqrt(2) < 99/70
assert 45**32 > 2 * 44**32                   # 2^(1/32) < 45/44
assert 81 * 6**27 > 7**27                    # 3^(4/27) > 7/6
assert 25 * 99 * 45 * 6 < 31 * 70 * 44 * 7 # ratio < 31/25
assert 101**25 < 5 * 95**25                  # 5^(1/25) > 101/95
assert 6 * 31 * 95 < 7 * 25 * 101           # ratio / 5^(1/25) < 7/6
assert 28**49 < 7 * 27**49                   # 7^(1/49) > 28/27
assert 10**110 * 4**11 > 5040 * 9**110 * 5**11

# Check the prime-by-prime binomial inequality in the finite range as a
# diagnostic.  The note proves it for every k.
for k in range(2, 110):
    E = 1
    for p in primes_below(k + 1):
        q = p*p
        while q <= k:
            E *= p**(k//q)
            q *= p
    L = k - k % 2
    assert M(k) * E <= factorial(k) * comb(L, L//2)
print('squarefree comparison: k=4..109 has exactly exceptions 4,8;')
print('k=8 handled by the 2-adic argument; exact asymptotic bounds pass')


def crt(congruences):
    x, m = 0, 1
    for r, modulus in congruences:
        assert gcd(m, modulus) == 1
        x += m * (((r - x) * pow(m, -1, modulus)) % modulus)
        m *= modulus
    return x, m


def nextprime(n):
    n += 1
    while not prime(n):
        n += 1
    return n


def boundary_progression(k, ell, B, lower=0, designated=False):
    """Construct the actual global CRT family from the note, with d=1.

    At each prime p<=B the full product is an ell-th power in Q_p.
    At a further prime q>B the product has valuation 1.  If designated is
    true, each term additionally contains its own distinct prime to exact
    exponent ell.  The return value is an ordinary positive integer n.
    """
    assert k >= 2 and ell >= 2 and B >= k
    congruences = []
    for p in primes_below(B + 1):
        vi = [vp(i, p) for i in range(1, k)]
        h = 2 * (vp(ell, p) if ell % p == 0 else 0) + 1
        e = max(vi) + h
        e += (-sum(vi) - e) % ell
        ph = p**h
        unit = prod((i // p**v) % ph for i, v in zip(range(1, k), vi)) % ph
        u = pow(unit, -1, ph)
        congruences.append((p**e * u, p**(e+h)))
    q = nextprime(max(B, k, ell))
    congruences.append((q, q*q))  # q divides n, but no other term
    markers = []
    if designated:
        p = q
        for i in range(k):
            p = nextprime(p)
            markers.append(p)
            congruences.append((p**ell - i, p**(ell + 1)))
    n, modulus = crt(congruences)
    if n <= lower:
        n += modulus * ((lower - n)//modulus + 1)
    terms = [n + i for i in range(k)]
    assert n > lower and all(t > 0 for t in terms)
    assert vp(terms[0], q) == 1 and all(t % q for t in terms[1:])
    for i, p in enumerate(markers):
        assert vp(terms[i], p) == ell
        assert all(terms[j] % p for j in range(k) if j != i)
    for p in primes_below(B + 1):
        vi = [vp(t, p) for t in terms]
        assert sum(vi) % ell == 0
        h = 2 * (vp(ell, p) if ell % p == 0 else 0) + 1
        ph = p**h
        unit = prod((t // p**v) % ph for t, v in zip(terms, vi)) % ph
        assert unit == 1
    small_primes = primes_below(k)
    assert all(vp(terms[0], p) > max(vp(t, p) for t in terms[1:])
               for p in small_primes)
    residual_smooth = prod(p**vp(t, p) for t in terms[1:] for p in small_primes)
    assert residual_smooth == factorial(k - 1)
    return n, q


for k, ell, B, markers in [(5, 2, 17, False), (8, 3, 23, True),
                            (35, 5, 41, True), (35, 7, 41, False)]:
    n, q = boundary_progression(k, ell, B, lower=10**30, designated=markers)
    assert n > 10**30 and q > B
print('CRT sharpness examples: k=5,8,35; exponents 2,3,5,7 pass')

# A different actual progression, designed to eliminate every pure-square
# candidate and every proper square-product sub-AP at k=35.  Its product is
# square in Q_p for p<35, but v_37(product)=1.
k = 35
N = 7247864672578252658676870719125970253043884102368
ps = primes_below(k)
terms = [N + i for i in range(k)]
A = [prod(p**(vp(t, p) % 2) for p in ps) for t in terms]
assert A == [58, 3, 190, 31, 3, 7, 2, 15, 2, 11, 26, 23, 35, 3, 2, 17,
             3, 5, 2, 7, 11, 19, 30, 13, 2, 3, 2, 5, 3, 29, 2, 3, 17, 7, 4278]
assert all(a > 1 and squarefree(a) for a in A)
Broot = 90974238322968000
assert prod(A) == Broot**2
radB = prod(p for p in ps if Broot % p == 0)
assert Broot**2 % radB == 0 and factorial(34) % (Broot**2 // radB) == 0
for p in ps:
    exponents = [vp(t, p) for t in terms]
    assert sum(exponents) % 2 == 0
    modulus = 8 if p == 2 else p
    unit = prod((t // p**e) % modulus for t, e in zip(terms, exponents)) % modulus
    assert unit == 1
assert [vp(t, 37) if t % 37 == 0 else 0 for t in terms] == [1] + [0]*34
count = 0
for h in range(1, (k-1)//3 + 1):
    for a in range(k - 3*h):
        for length in range(4, (k-1-a)//h + 2):
            if length == k:
                continue
            count += 1
            assert not is_square(prod(A[a+j*h] for j in range(length)))
assert count == 1089
assert A[0] % 3 == A[2] % 3 == 1 and A[1] % 3 == 0
print('k=35 actual AP: no unit small-prime kernels; all 1089 proper')
print('length>=4 index-AP kernel products nonsquare; v_37(F)=1')

# Full fixed-kernel, all-places model for the distinct seventh-power-free
# tuple [R,1,...,34].  Its local roots are proved to exist in the note.
f = factorial(34)
R = prod(p**((-vp(f, p)) % 7) for p in primes_below(35))
W = prod(p**((vp(f, p) + (-vp(f, p)) % 7)//7) for p in primes_below(35))
assert R == 56766290666001442601233073817247354873095981038838693144
assert W == 28880710578720 and R*f == W**7
radW = prod(p for p in primes_below(35) if W % p == 0)
assert W**7 % radW**6 == 0 and f % (W**7 // radW**6) == 0
assert R > 34 and len(set([R] + list(range(1, 35)))) == 35
assert R*R >= R and 7**7 * (R*R)**6 > 34**7  # real roots can all exceed 1
print('k=35, ell=7: distinct fixed coefficients, exact seventh-power product')
print('All exact certificates passed.')
