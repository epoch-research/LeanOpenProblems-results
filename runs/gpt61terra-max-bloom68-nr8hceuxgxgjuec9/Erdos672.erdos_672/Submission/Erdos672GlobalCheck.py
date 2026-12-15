#!/usr/bin/env python3
"""Exact finite certificates for Erdos672Global.md (no third-party packages)."""
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, isqrt, prod

K = 35
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out

def power(a, n):
    out = [1]
    for _ in range(n):
        out = multiply(out, a)
    return out

def index_poly(indices):
    # Coefficients in ascending order in X of product (X+i).
    ans = [1]
    for i in indices:
        ans = multiply(ans, [i, 1])
    return ans

def smooth(a):
    a = abs(a)
    assert a
    for p in PRIMES:
        while a % p == 0:
            a //= p
    return a == 1

def check_identity(p, residue, I0, I1, I2, c):
    groups = [I0, I1, I2]
    assert all(len(I) == len(I0) and len(set(I)) == len(I) for I in groups)
    assert all(0 <= i < K for I in groups for i in I)
    assert all(not (set(groups[i]) & set(groups[j]))
               for i in range(3) for j in range(i+1,3))
    marked = {i for i in range(K) if i % p == residue}
    assert set(I0) == marked and not (set(I1) | set(I2)) & marked
    assert all(ci and ci % p and smooth(ci) for ci in c)
    polys = [index_poly(I) for I in groups]
    assert all(sum(c[j] * polys[j][h] for j in range(3)) == 0
               for h in range(len(I0) + 1))

# The table also covers reflections and shifted copies explicitly.
for r in (0, 1):
    check_identity(11, r, [r,r+11,r+22,r+33], [r+6,r+13,r+20,r+27],
                   [r+7,r+15,r+18,r+26], [1,-7,6])
for r in (2, 3):
    check_identity(11, r, [r,r+11,r+22], [r-2,r+15,r+16],
                   [r+1,r+10,r+24], [3,-1,-2])
check_identity(11, 4, [4,15,26], [0,2,17], [5,8,18], [6,7,-13])
for r in (5, 6, 7, 8, 9):
    check_identity(11, r, [r,r+11,r+22], [r-5,r+6,r+12],
                   [r-2,r+9,r+13], [7,13,-20])
check_identity(11, 10, [10,21,32], [0,11,17], [5,12,16], [1,6,-7])

for r in (0, 1):
    check_identity(13, r, [r,r+13,r+26], [r+1,r+8,r+10],
                   [r+2,r+4,r+11], [-1,11,-10])
for r in (2, 3):
    check_identity(13, r, [r,r+13,r+26], [r-2,r+11,r+20],
                   [r-1,r+12,r+22], [2,3,-5])
for r in (4, 5):
    check_identity(13, r, [r,r+13,r+26], [r-4,r+9,r+17],
                   [r-1,r+12,r+21], [10,7,-17])
for r in (6, 7):
    check_identity(13, r, [r,r+13,r+26], [r-6,r+7,r+19],
                   [r-2,r+10,r+21], [9,10,-19])
check_identity(13, 8, [8,21,34], [0,13,26], [6,17,28], [1,1,-2])
check_identity(17, 0, [0,17,34], [1,16,30], [4,12,25], [-3,5,-2])
print('Frey identity certificates: all 21 residue cases verified')

# Generic degree-2 identity, all p >= 5, verified symbolically in p.
# This exact arithmetic check samples p=5,...,101; the proof in the text
# derives it directly from P_j-P_0=j(p-j)d^2.
for p in range(5, 102):
    I0, I1, I2 = [0,p], [1,p-1], [2,p-2]
    pols = list(map(index_poly, (I0,I1,I2)))
    c = [p-3, -2*(p-2), p-1]
    assert all(sum(c[j]*pols[j][h] for j in range(3)) == 0 for h in range(3))

# An additional 7-adic identity (four of the five marked positions).
I0,I1,I2 = [0,7,14,21], [-4,9,12,25], [3,5,16,18]
pols = list(map(index_poly, (I0,I1,I2)))
assert all(7*pols[0][h] - 2*pols[1][h] - 5*pols[2][h] == 0 for h in range(5))
print('Quadratic pair identity and auxiliary 7-adic quartic identity verified')

small = (2,3,5,7)
def good(primes, residues):
    return [i for i in range(K) if all(i % p != r for p,r in zip(primes,residues))]
def three_ap(indices):
    S = set(indices)
    return any(a+h in S and a+2*h in S
               for a in indices for h in range(1,18) if a+2*h < K)

for ps in combinations(small, 3):
    for rs in product(*(range(p) for p in ps)):
        assert three_ap(good(ps, rs)), (ps,rs)

# For j=0,...,11, these (a,h) supply a 3-AP j=a,a+h,a+2h
# avoiding j == u (mod 5) and j == v (mod 7), for all u,v.
# In the proof, i=b+3j, with b chosen not to hit the bad 3-class.
witness = [
    [(1,1),(2,1),(1,3),(1,3),(1,1),(1,1),(1,1)],
    [(2,1),(0,2),(0,4),(0,2),(0,5),(0,2),(0,2)],
    [(1,2),(0,3),(0,3),(0,4),(0,3),(0,3),(0,4)],
    [(1,4),(0,2),(0,5),(0,1),(0,1),(0,1),(0,1)],
    [(1,1),(0,3),(0,3),(0,1),(0,1),(0,1),(0,1)],
]
for u in range(5):
    for v in range(7):
        a,h = witness[u][v]
        js = [a,a+h,a+2*h]
        assert 0 <= a and a+2*h <= 11 and h > 0
        assert all(j%5 != u and j%7 != v for j in js)
        for b in (0,1):
            assert all(0 <= b+3*j < 35 for j in js)
print('Odd-prime-free 3-AP witness table: all 35 cases verified')

survivors = []
for rs in product(*(range(p) for p in small)):
    indices = good(small, rs)
    if not three_ap(indices):
        survivors.append((rs, indices))
    assert len(indices) >= 6
assert len(survivors) == 14 and min(len(x[1]) for x in survivors) == 7
# A v_2=1, 3,5,7-free term exists for all 4 possible residues modulo 4.
for r2,r3,r5,r7 in product(range(4), range(3), range(5), range(7)):
    # n+i*d divisible by 4 exactly for i == r2 (mod 4)
    assert any((i-r2) % 4 == 2 and i % 3 != r3 and i % 5 != r5
               and i % 7 != r7 for i in range(K))
print('Small-prime AP tests: all triples pass; 14 four-prime patterns survive')
print('At least 6 pure powers and one coefficient-2 term in every pattern')

# Check centered polynomial approximants and their strict tail bounds.
# P=X^35 * product_{a=2,4,...,34}(1-a^2 z), z=d^2/X^2.
B = [1]
for a in range(2,35,2):
    B = multiply(B, [1,-a*a])

def check_approx(ell, a, leading, bound):
    D = a[0]
    rem = power(a, ell)
    rem += [0]*max(0,len(B)-len(rem))
    for i,b in enumerate(B):
        rem[i] -= D**ell * b
    s = len(a)  # t+1 where t=len(a)-1
    assert rem[:s] == [0]*s and rem[s] == leading
    T = 1024
    H = sum(Fraction(abs(v), T**(2*i)) for i,v in enumerate(a) if i)
    tail = sum(Fraction(abs(v), T**(2*(i-s)))
               for i,v in enumerate(rem) if i>s)
    assert H <= Fraction(D,100)
    assert tail <= Fraction(leading,100)
    ratio = Fraction(101,100)*leading*Fraction(100,99*D)**(ell-1)
    assert ratio <= bound and bound >= T
    print('ell=',ell,'D=',D,'first nonzero remainder=',leading,
          'H< D/100 and tail < leading/100; X <=',bound,
          '*d^',2*s, sep='')

check_approx(5, [5,-7140,2479008,-209916544], 84333053280000, 141872558997)
check_approx(7, [1,-1020,146064], 89896000, 96438529)

primorial = 1
for p in PRIMES:
    primorial *= p
assert primorial == 200560490130
N11, N7 = 16*primorial//11, 16*primorial//7
assert (N11,N7) == (291724349280,458423977440)
assert 7*(N11+1) < 12*200_000_000_000
assert 5*(N7+1) < 12*200_000_000_000
# For a level dividing 2^8: mu(level) <= 384, 2*g_new <= 42.
# Thus Kraus's H(level) <= max(9^42,81) < 2^134.
assert 9**42 < 2**134 and 81 < 2**134
large_prime_product = 11*13*17*19*23*29*31
assert large_prime_product == 955049953
print('Modular exponent comparison and product:', large_prime_product)

# Fixed-kernel boundary twists for l=5,7: product of all 35 coefficients
# is an l-th power.  Hensel's lemma, not this finite check, gives local points.
def v_p(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

def kernel(i, ell):
    return prod(p**(v_p(i,p) % ell) for p in PRIMES)

for ell, expected_a0, expected_q in [
    (5, 217783386229805523632201659349387000, 288807105787200),
    (7, 56766290666001442601233073817247354873095981038838693144,
     28880710578720),
]:
    aa = [kernel(i,ell) for i in range(1,35)]
    a0 = prod(p**((-v_p(factorial(34),p)) % ell) for p in PRIMES)
    assert a0 == expected_a0
    assert a0 * prod(aa) == expected_q**ell
    assert all(i % a == 0 and any(b**ell == i//a for b in range(1,i+1))
               for i,a in enumerate(aa,1))
print('Fixed-kernel local-boundary coefficient identities for l=5,7 verified')
print('All exact certificates passed.')
