#!/usr/bin/env python3
"""Exact certificates for Erdos672LocalRigidity.md; standard library only.

The Hasse--Weil theorem, the geometric genus calculation, and Hensel's lemma
are mathematical inputs explained in the note; this program checks their
finite arithmetic hypotheses, not those theorems themselves.  No computation
here claims a positive global solution of the fixed cubic equations.
"""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

K = 4
P = (2, 3)
ZERO = (0,) * K


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def vp(n, p):
    assert n != 0 and prime(p)
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def row(ell, p, j):
    r = [vp(i-j, p) % ell if i != j else 0 for i in range(K)]
    r[j] = (-sum(r)) % ell
    return tuple(r)


def choices(ell, p):
    return tuple(dict.fromkeys([ZERO] + [row(ell, p, j) for j in range(K)]))


def anchor_set(ell, p, r):
    return (set(range(K)) if r == ZERO else
            {j for j in range(K) if row(ell, p, j) == r})


def coefficients(rows):
    return tuple(prod(p**r[i] for p, r in zip(P, rows)) for i in range(K))


def mixed_rows(ell):
    ans = []
    for rows in product(*(choices(ell, p) for p in P)):
        common = set(range(K))
        for p, r in zip(P, rows):
            common &= anchor_set(ell, p, r)
        if not common:
            ans.append((rows, coefficients(rows)))
    return ans


# Exhaustion of *actual* possible valuation rows in the k=4 setting.
# Deep residues give row(ell,p,j); this checks every remaining shallow
# residue z modulo the first p-power strictly larger than k-1.
for ell in (2, 3, 5):
    shallow = {}
    for p in P:
        q = p
        while q < K:
            q *= p
        kept = []
        for z in range(K, q):
            v = tuple(vp(z-i, p) for i in range(K))
            if sum(v) % ell == 0:
                kept.append(z)
                assert tuple(e % ell for e in v) in choices(ell, p)
        shallow[p] = kept
    assert shallow == ({2: [], 3: [6]} if ell == 2 else {2: [], 3: []})
    print(f'ell={ell}: option counts {[len(choices(ell,p)) for p in P]}, '
          f'non-common-anchor arrays {len(mixed_rows(ell))}, shallow {shallow}')

# Squares: every allowable pair of rows has a common anchor, even without
# imposing local unit conditions.
assert mixed_rows(2) == []

# Cubes: the necessary 3-adic unit test (derived in the note) excludes four
# of the six mixed arrays.  The other two are explicitly soluble everywhere.
expected3 = {
    (0, 3): ((12, 1, 2, 9), 4),
    (1, 0): ((9, 4, 1, 6), 8),
    (1, 3): ((3, 4, 1, 18), 5),
    (2, 0): ((18, 1, 4, 3), 5),
    (2, 3): ((6, 1, 4, 9), 8),
    (3, 0): ((9, 2, 1, 12), 4),
}
unit_cubes_mod9 = {pow(x, 3, 9) for x in range(1, 9) if x % 3}
assert unit_cubes_mod9 == {1, 8}
seen3 = {}
for (r2, r3), a in mixed_rows(3):
    j2 = next(j for j in range(K) if row(3, 2, j) == r2)
    j3 = next(j for j in range(K) if row(3, 3, j) == r3)
    # j3=0: 2*a_1/a_2; j3=3: 2*a_2/a_1, all in (Z/9)^*.
    numerator, denominator = (a[1], a[2]) if j3 == 0 else (a[2], a[1])
    residue = 2*numerator*pow(denominator, -1, 9) % 9
    seen3[j2, j3] = (a, residue)
assert seen3 == expected3
survivors3 = {a for a, c in seen3.values() if c in unit_cubes_mod9}
assert survivors3 == {(9, 4, 1, 6), (6, 1, 4, 9)}
print('ell=3: four of six mixed arrays fail the necessary 3-adic unit test;')
print('  the two survivors are (9,4,1,6) and its reversal (6,1,4,9)')

# Fifth powers: reduction mod 25 is necessary for 5-adic solubility.
# All coefficients are 5-units.  A 5-divisible x has x^5=0 mod 25;
# a 5-unit x has x^5 in H.  We exhaust every primitive (n,d) mod 25.
H5 = {pow(x, 5, 25) for x in range(25) if x % 5}
assert H5 == {1, 7, 18, 24}
expected5 = {
    (48, 1, 2, 81), (81, 16, 1, 6), (3, 16, 1, 162),
    (162, 1, 16, 3), (6, 1, 16, 81), (81, 2, 1, 48),
}
assert {a for _, a in mixed_rows(5)} == expected5
for _, a in mixed_rows(5):
    permitted = [{0} | {ai*h % 25 for h in H5} for ai in a]
    witnesses = [(n, d) for n in range(25) for d in range(25)
                 if (n % 5 or d % 5)
                 and all((n+i*d) % 25 in permitted[i] for i in range(K))]
    assert witnesses == [], (a, witnesses)
print('ell=5: all six mixed arrays fail mod 25 at the prime 5')

# The explicit signed rational point, the two incompatible rows, and reflection.
a = (9, 4, 1, 6)
n, d = 9, -5
x = (1, 1, -1, -1)
assert prod(a) == 6**3 and gcd(n, d) == 1
assert all(n+i*d == a[i]*x[i]**3 for i in range(K))
assert tuple(vp(ai, 2) for ai in a) == row(3, 2, 1) == (0, 2, 0, 1)
assert tuple(vp(ai, 3) for ai in a) == row(3, 3, 0) == (2, 0, 0, 1)
assert anchor_set(3, 2, row(3, 2, 1)) == {1}
assert anchor_set(3, 3, row(3, 3, 0)) == {0}
assert all((j-i) % gcd(a[i], a[j]) == 0 for i in range(K) for j in range(i+1, K))
assert tuple(reversed(a)) == (6, 1, 4, 9)
assert all((-6+5*i) == a[K-1-i]*x[K-1-i]**3 for i in range(K))
real_cubes = tuple(Fraction(1+i, ai) for i, ai in enumerate(a))
assert real_cubes == (Fraction(1, 9), Fraction(1, 2), Fraction(3), Fraction(2, 3))
assert all(z > 0 for z in real_cubes)

# For every prime below 521, verify an explicit primitive local point with
# d and every x_i a unit.  At p=5 use n=d=1 and lift the printed roots;
# the exact signed rational point works at all other p.  Character identities
# are checked as well at every relevant q in this finite range.
primes = [q for q in range(2, 521) if prime(q)]
assert len(primes) == 97
count_chars = 0
for q in primes:
    if q == 5:
        residues = (4, 2, 2, 4)
        assert all((a[i]*residues[i]**3 - (1+i)) % q == 0 for i in range(K))
        assert all((3*a[i]*residues[i]**2) % q for i in range(K))
    else:
        assert d % q and all(z % q for z in x)
        assert all((n+i*d-a[i]*x[i]**3) % q == 0 for i in range(K))
    if q >= 7 and q % 3 == 1:
        t = n*pow(d, -1, q) % q
        c = pow(d % q, (q-1)//3, q)
        assert all((t+i) % q for i in range(K))
        assert all(pow(a[i], (q-1)//3, q) ==
                   c*pow((t+i) % q, (q-1)//3, q) % q for i in range(K))
        count_chars += 1
assert count_chars == 45

# Genus via adjunction for a smooth (3,3) complete intersection, and a
# rational-integer check of the explicit Hasse--Weil cutoff.
degree = 3*3
genus = 1 + degree*(3+3-4)//2
excluded = 4*degree + 3**3
assert (genus, excluded) == (10, 63)
assert (521-62)**2 - 400*521 == 2281 > 0
# q -> (q-62)^2 - 400q is strictly increasing once q>262.
print('all 97 primes <521: primitive local witnesses verified;')
print('  45 relevant auxiliary character primes checked directly')
print('Hasse--Weil inputs: genus 10, at most 63 excluded points, cutoff q>=521')


def next_prime(n):
    n += 1
    while not prime(n):
        n += 1
    return n


def finite_test_progression(S):
    """Positive primitive AP locally matching a at S and noncube at marker q."""
    ps = sorted(set(S) | {2, 3})
    assert all(prime(p) for p in ps)
    q = next_prime(max(5, *ps))
    m0 = prod(p**5 for p in ps)
    h = ((q-4) * pow(m0, -1, q*q)) % (q*q)
    assert h > 0
    m = m0*h
    N, D = 9, m-5
    assert N > 0 and D > 0 and gcd(N, D) == 1
    terms = [N+i*D for i in range(K)]
    assert all(T > 0 for T in terms)
    for p in ps:
        assert vp(m, p) >= 5
        for i in range(1, K):
            # f_i(X)=X^3-(N+iD)/a_i at X=x_i, with f_i'(x_i)=3.
            assert terms[i] - a[i]*x[i]**3 == i*m
            assert vp(i*m, p)-vp(a[i], p) > 2*vp(3, p)
    assert terms[1] % (q*q) == q
    assert all(terms[i] % q for i in (0, 2, 3))
    return N, D, q

for S in ((7, 13, 19), (2, 3, 5, 7, 13, 19, 31)):
    N, D, q = finite_test_progression(S)
    print(f'finite-prime CRT example S={S}: n={N}, d has {len(str(D))} digits, '
          f'v_{q}(product)=1')

print('All exact certificates passed.')
