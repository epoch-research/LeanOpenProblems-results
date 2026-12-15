#!/usr/bin/env python3
"""Exact regressions for Erdos672UniformLocal.md (not a proof of it).

Only the Python standard library is used.  The label checks are finite
regressions; the general proof is the prime-label induction in the note.
The large-exponent example is checked with deterministic trial division,
modular exponentiation and exact Gaussian-integer arithmetic.
"""
from itertools import product
from math import gcd, isqrt, prod


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def primes_to(n):
    return [p for p in range(2, n + 1) if prime(p)]


def vp(n, p):
    n = abs(n)
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def fact_vp(n, p):
    ans = 0
    while n:
        n //= p
        ans += n
    return ans


def row(k, ell, p, j):
    r = [vp(i-j, p) % ell if i != j else 0 for i in range(k)]
    r[j] = (-fact_vp(j, p) - fact_vp(k-1-j, p)) % ell
    assert sum(r) % ell == 0
    return tuple(r)


def chi(x, q):
    assert q % 2 and prime(q) and x % q
    return 1 if pow(x, (q-1)//2, q) == 1 else -1


# Regression for the actual necessary conditions used in the proof:
# an active odd q sees every inactive p as a residue, and active 2
# forces inactive odd p to be 1 mod 8.  Nothing else is imposed.
for L in range(2, 37):
    ps = primes_to(L)
    passed = []
    for flags in product((0, 1), repeat=len(ps)):
        active = {p for p, f in zip(ps, flags) if f}
        ok = True
        for q in active:
            if q == 2:
                ok &= all(p % 8 == 1 for p in ps if p != 2 and p not in active)
            else:
                ok &= all(chi(p, q) == 1 for p in ps if p not in active)
        if ok:
            passed.append(active)
    assert passed == [set(), set(ps)], (L, passed)
print('active-place-only square label conditions: zero/full for every 2<=L<=36')

# Independent small-length check from the original modular equations,
# without the Legendre-label implications.  The finite tests are necessary
# for Q_q solubility; at odd q they are modulo q^2, at 2 modulo 8.
def has_modular_point(a, q):
    modulus = 8 if q == 2 else q*q
    squares = {x*x % modulus for x in range(modulus)}
    allowed = [{ai*x % modulus for x in squares} for ai in a]
    for d in range(modulus):
        for n in range(modulus):
            if n % q == d % q == 0:
                continue
            if all((n+i*d) % modulus in allowed[i] for i in range(len(a))):
                return True
    return False

for k in range(4, 13):
    ps = primes_to(k-1)
    profiles = set()
    for j in range(k):
        opts = [row(k, 2, p, j) for p in ps]
        for flags in product((0, 1), repeat=len(ps)):
            profiles.add(tuple(prod(p**r[i] for p, r, f in zip(ps, opts, flags) if f)
                               for i in range(k)))
    survivors = {a for a in profiles if all(has_modular_point(a, q) for q in ps)}
    def boundary(j):
        rs = [row(k, 2, p, j) for p in ps]
        return tuple(prod(p**r[i] for p, r in zip(ps, rs)) for i in range(k))
    assert survivors == {(1,)*k, boundary(0), boundary(k-1)}, (k, survivors)
print('independent direct modular common-profile regression: 4<=k<=12')

# Check elementary character inputs and the direction of reciprocity in samples.
for p in primes_to(500):
    if p == 2:
        continue
    r = next(q for q in primes_to(p-1) if chi(q, p) == -1)
    assert r < p
    if p % 8 == 1:
        assert chi(2, p) == 1 and r != 2
        assert chi(p, r) == chi(r, p) == -1
print('smaller-prime nonresidues and reciprocity: sampled through 500')

# Regression of the one-defect field map and its nonconstant character.
field_cases = 0
for p in primes_to(120):
    if p < 5:
        continue
    for exponent in primes_to(p-1):
        if (p-1) % exponent:
            continue
        for s in range(1, p):
            values = {i * pow((i-s) % p, -1, p) % p
                      for i in range(1, p) if i != s}
            assert values == set(range(2, p))
            assert len({pow(v, (p-1)//exponent, p) for v in values}) > 1
            field_cases += 1
print('one-defect field-map regression:', field_cases, 'cases')

# Independent direct modular checks of the deep-shift extension.  Only the
# explicitly used indices are needed; all primitive n,d residues are tested.
deep_cases = ((5, 2, 1, 5), (5, 2, 1, 10), (5, 2, 1, 45),
              (5, 2, 2, 25), (5, 2, 2, 75), (7, 3, 1, 7),
              (7, 3, 1, 14), (7, 2, 1, 28), (7, 6, 1, 35))
for p, exponent, depth, s in deep_cases:
    k = 2*p**(depth+1)
    assert vp(s, p) == depth
    side = 1 if k-1-s >= p**(depth+1) else -1
    assert max(s, k-1-s) >= p**(depth+1)
    indices = sorted({s + side*p**t for t in range(1, depth+2)} |
                     {p**depth*u for u in range(1, p)
                      if (u-s//p**depth) % p})
    assert all(0 < i < k and i != s for i in indices)
    ps = primes_to(k-1)
    coefficients = [p**(vp(i-s, p) % exponent) *
                    prod(q**(vp(i, q) % exponent)
                         for q in ps if q != p and i % q == 0)
                    for i in indices]
    modulus = p**(depth+1)
    powers = {pow(x, exponent, modulus) for x in range(modulus)}
    allowed = [{ai*x % modulus for x in powers} for ai in coefficients]
    assert not any((n % p or d % p) and
                   all((n+i*d) % modulus in vals
                       for i, vals in zip(indices, allowed))
                   for n, d in product(range(modulus), repeat=2))
print('deep-shift one-defect obstruction: 9 direct modular cases, including depth 2')

# A deep defect outside that radius can pass its own split prime: k=38.
k, exponent = 38, 3
ps = primes_to(k-1)
rows = {p: row(k, exponent, p, 37 if p == 37 else 0) for p in ps}
a = [prod(p**rows[p][i] for p in ps) for i in range(k)]
assert [j for j in range(k) if row(k, exponent, 31, j) == rows[31]] == [0]
assert [j for j in range(k) if row(k, exponent, 37, j) == rows[37]] == [37]
assert (a[0], a[2], a[7], a[37]) == (530060626519247460, 2, 7, 1369)
for i, ai in enumerate(a):
    term = 1332+i
    e, f = vp(term, 37), vp(ai, 37)
    assert e >= f and (e-f) % exponent == 0
    unit = (term//37**e) * pow(ai//37**f, -1, 37) % 37
    assert pow(unit, 12, 37) == 1
cubes7 = {pow(x, 3, 7) for x in range(7)}
assert not any((n or d) and
               all((n+i*d) % 7 in {a[i]*x % 7 for x in cubes7}
                   for i in (2, 7, 37))
               for n, d in product(range(7), repeat=2))
print('k=38 deep defect: exact Q_37 solubility and Q_7 obstruction')

# The square interior-anchor two-coordinate obstruction, modulo 9.
for d, x, y in product(range(9), repeat=3):
    if (x*x + 3*d - 2*y*y) % 9 == 0:
        assert x*x % 3 == 0 and d % 3 == 0
print('interior-anchor 3-adic obstruction: complete modulo-9 regression')

# The mixed, everywhere-local cubic k=4 example.
a = (9, 4, 1, 6)
assert tuple(vp(x, 2) % 3 for x in a) == row(4, 3, 2, 1) == (0, 2, 0, 1)
assert tuple(vp(x, 3) % 3 for x in a) == row(4, 3, 3, 0) == (2, 0, 0, 1)
assert not any(all(tuple(vp(x, p) % 3 for x in a) in
                   ((0,)*4, row(4, 3, p, j)) for p in (2, 3))
               for j in range(4))
assert tuple(9 - 5*i for i in range(4)) == tuple(a[i]*x**3 for i, x in enumerate((1, 1, -1, -1)))
assert prod(a) == 6**3
print('k=4 cubic tuple: mixed and exact signed rational witness verified')

# An odd complete interior profile is all-place, unlike the square case.
# Check its local construction at many places; the note proves all places.
k, ell, j = 35, 3, 1
ps = primes_to(k-1)
rows = {p: row(k, ell, p, j) for p in ps}
a = [prod(p**rows[p][i] for p in ps) for i in range(k)]
assert rows[19] != row(k, ell, 19, 0)
assert rows[19] != row(k, ell, 19, k-1)
for q in primes_to(43):
    N = max(vp(i-j, q) for i in range(k) if i != j) + 3
    n, d = -j + a[j]*q**(ell*N), 1
    for i, ai in enumerate(a):
        term = n + i*d
        e, f = vp(term, q), vp(ai, q)
        assert (e-f) % ell == 0
        ut, ua = term//q**e, ai//q**f
        if q == ell:
            assert ut * pow(ua, -1, 9) % 9 in (1, 8)
        else:
            u = ut * pow(ua, -1, q) % q
            assert pow(u, (q-1)//gcd(ell, q-1), q) == 1
print('k=35 odd interior complete profile: non-endpoint, sampled local construction')

# Exact split-prime cancellation: four individually visible rows cancel.
k = 39
ps = primes_to(k-1)
cycle = ((29, 0), (23, 6), (37, 0), (31, 6))
a = [1] * k
for p, j in cycle:
    for i, e in enumerate(row(k, 2, p, j)):
        a[i] *= p**e
assert {i: x for i, x in enumerate(a) if x != 1} == {0: 1073, 6: 713, 29: 667, 37: 1147}
assert prod(a) == 765049**2
assert not any(all(row(k, 2, p, jp) in ((0,)*k, row(k, 2, p, j))
                   for p, jp in cycle) for j in range(k))
assert all(chi(p, 61) == -1 for p, _ in cycle)
assert all(chi(x, 61) == 1 for x in a)
# Directly rule out the mod-9 equations at 3, without importing a SAT table.
sol = []
for n, d in product(range(9), repeat=2):
    if n % 3 == d % 3 == 0:
        continue
    if all((n+i*d) % 9 in {ai*x*x % 9 for x in range(9)}
           for i, ai in enumerate(a)):
        sol.append((n, d))
assert not sol
print('k=39 square cycle: four nonresidue rows cancel at 61, but fail at 3')

# The fixed defect 73 is invisible at the complete 2- and 3-adic places
# for every k>=75, but the indices 2 and 74 give a uniform obstruction at 5.
assert 73 % 8 == 1 and chi(73, 3) == 1 and chi(73, 5) == -1
for k in (75, 76, 110, 141, 142, 146, 147, 200):
    ps = primes_to(k-1)
    rows = {p: row(k, 2, p, 1 if p == 73 else 0) for p in ps}
    r = next(p for p in ps if 2*p > k and p != 73)
    rr = row(k, 2, r, 0)
    assert [j for j in range(k) if row(k, 2, r, j) == rr] == [0, r]
    assert rows[2] != row(k, 2, 2, r)
    assert rows[73][74] == 1 and row(k, 2, 73, 0)[74] == 0
    a = [prod(p**rows[p][i] for p in ps) for i in range(k)]
    assert (a[2], a[74]) == (2, 5402)
    assert rows[5][5] == 1 and chi(a[2] * pow(2, -1, 5), 5) == 1
    assert chi(a[74] * pow(74, -1, 5), 5) == -1
    for q in (2, 3):
        N = max(vp(i, q) for i in range(1, k)) + 4
        n = a[0] * q**(2*N)
        for i, ai in enumerate(a):
            term = n + i
            e, f = vp(term, q), vp(ai, q)
            assert (e-f) % 2 == 0
            ut, ua = term//q**e, ai//q**f
            if q == 2:
                assert ut % 8 == ua % 8
            else:
                assert chi(ut * ua, q) == 1
print('73-defect family: mixed, exact Q_2/Q_3 squareclasses, Q_5 obstruction sampled')

# Explicit large finite cutoff.  Primality is verified by trial division.
ell = 1645333507
Q = 6581334029
assert prime(ell) and prime(Q)
assert Q == 4*ell + 1 and (2*ell + 1) % 5 == 0
assert pow(5, ell-1, ell*ell) == 1
print('ell and Q prime; 2ell+1 composite; 5^(ell-1)=1 mod ell^2')

# 3u-8v+w cannot be zero in Gaussian integers when at most one of
# u,v,w is zero and all others are fourth roots of unity.
units = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))
norms = []
for u, v, w in product(units, repeat=3):
    if sum(t == (0, 0) for t in (u, v, w)) > 1:
        continue
    x = 3*u[0] - 8*v[0] + w[0]
    y = 3*u[1] - 8*v[1] + w[1]
    norms.append(x*x + y*y)
assert len(norms) == 112 and 0 < min(norms) <= max(norms) <= 144 < Q
# Independent direct check in the actual finite field: Q=5 mod 8, so
# 2^ell is a square root of -1, and the ell-power image is exactly mu_4.
sqrt_minus_one = pow(2, ell, Q)
assert sqrt_minus_one**2 % Q == Q-1
roots = (0, 1, Q-1, sqrt_minus_one, Q-sqrt_minus_one)
assert len(set(roots)) == 5
for u, v, w in product(roots, repeat=3):
    if sum(t == 0 for t in (u, v, w)) <= 1:
        assert (3*u - 8*v + w) % Q != 0
print('Gaussian obstruction: 112 triples, norms', min(norms), '..', max(norms), '< Q')

# Check the symbolic huge-exponent profile and its nonsplit local construction
# at sample places.  Only unit residues are materialized: the center valuation
# E can be of size ell, so the giant integer q^E is never constructed.
for k in (35, 39, 110):
    ps = primes_to(k-1)
    rows = {p: row(k, ell, p, 1 if p == 5 else 0) for p in ps}
    anchors = [j for j in range(k)
               if all(rows[p] in ((0,)*k, row(k, ell, p, j)) for p in ps)]
    assert not anchors
    r = next(p for p in ps if 2*p > k and p != 5)
    assert [j for j in range(k) if row(k, ell, r, j) == row(k, ell, r, 0)] == [0]
    assert rows[5][6] == 1 and row(k, ell, 5, 0)[6] == 0
    values = [prod(p**rows[p][i] for p in ps) for i in (3, 4, 5)]
    assert values == [3, 4, 1]
    for q in (2, 3, 5, 7, 11, 19, 31, 37, 61, 101, 1093):
        if not prime(q) or q == ell or (q-1) % ell == 0:
            continue
        if q < k:
            j = 1 if q == 5 else 0
            M = max(vp(i-j, q) for i in range(k) if i != j)
            center = rows[q][j]
            E = center + ell * max(0, (M + 1 - center + ell - 1)//ell)
            assert E > M and E % ell == center
        else:
            j = E = None
        for i in range(k):
            qa = rows[q][i] if q < k else 0
            unit_a = prod(pow(p, rows[p][i], q) for p in ps if p != q) % q
            if q >= k:
                e, unit_t = 0, 1
            elif i == j:
                e, unit_t = E, 1
            else:
                e = vp(i-j, q)
                unit_t = ((i-j)//q**e) % q
            assert (e-qa) % ell == 0
            target = unit_t * pow(unit_a, -1, q) % q
            root = pow(target, pow(ell, -1, q-1), q)
            assert pow(root, ell, q) == target
print('large-exponent rows and nonsplit-place construction: samples k=35,39,110')
print('All exact regression checks passed.')
