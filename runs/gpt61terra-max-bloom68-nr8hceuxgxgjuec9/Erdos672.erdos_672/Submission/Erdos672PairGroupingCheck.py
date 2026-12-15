#!/usr/bin/env python3
"""Exact certificates for Erdos672PairGrouping.md. Python standard library only.

The valuation models are NOT counterexamples and are NOT claimed to satisfy
all fixed-coefficient local unit equations.  Their explicit failures of those
equations are checked below.  Running this file takes a few seconds.
"""
from collections import Counter, defaultdict
from math import factorial, gcd, isqrt, prod


def primes_below(k):
    sieve = bytearray(b'\1') * k
    if k:
        sieve[0] = 0
    if k > 1:
        sieve[1] = 0
    for p in range(2, isqrt(k - 1) + 1):
        if sieve[p]:
            for m in range(p*p, k, p):
                sieve[m] = 0
    return [i for i in range(k) if sieve[i]]


def vp(n, p):
    assert n != 0
    n = abs(n)
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def squarefree_core(n):
    assert n > 0
    out, p = 1, 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e ^= 1
        if e:
            out *= p
        p += 1
    return out * n


def pair_groupings(k, length):
    """All ordered APs of pair polynomials with universally positive step.

    A pair (a,b), 0<=a<=b<k, represents
    (n+a*d)(n+b*d)=n^2+(a+b)*n*d+a*b*d^2.
    Its (sum,product) determines the unordered pair uniquely.  The two
    coordinate differences must both be nonnegative, and not both zero.
    Overlap and repeated indices are allowed.
    """
    pairs = sorted((a+b, a*b, a, b) for a in range(k) for b in range(a, k))
    by_coords = {(s, p): (a, b) for s, p, a, b in pairs}
    assert len(by_coords) == len(pairs)
    smax = 2*(k-1)
    for pos, (s, p, a, b) in enumerate(pairs):
        for t, q, c, d in pairs[pos+1:]:
            ds, dp = t-s, q-p
            if ds == 0 and dp == 0:
                continue
            if ds < 0 or dp < 0:
                continue
            if s+(length-1)*ds > smax:
                break  # later pairs have at least this sum
            tail = [by_coords.get((s+j*ds, p+j*dp)) for j in range(2, length)]
            if all(x is not None for x in tail):
                yield ((a,b), (c,d), *tail)


def xor_mask(group):
    z = 0
    for a, b in group:
        z ^= (1 << a) ^ (1 << b)
    return z


def proper_index_aps(k, minimum):
    for h in range(1, (k-1)//(minimum-1)+1):
        for start in range(k-(minimum-1)*h):
            for length in range(minimum, (k-1-start)//h+2):
                if length != k:  # only the complete step-one AP has length k
                    yield tuple(start+j*h for j in range(length))


def parity_model(k, ell, anchors):
    """Power-free coefficient rows with a maximal-valuation anchor per prime."""
    primes = primes_below(k)
    assert len(primes) == len(anchors)
    rows, full_rows = [], []
    for p, j in zip(primes, anchors):
        assert 0 <= j < k
        full = [vp(i-j, p) if i != j else 0 for i in range(k)]
        h = 2*vp(ell, p)+1 if ell % p == 0 else 1
        # Explicit finite representative for the arbitrarily high anchor.
        E = max(full) + h
        E += (-sum(full)-E) % ell
        full[j] = E
        assert sum(full) % ell == 0 and E >= max(full[:j]+full[j+1:])+h
        full_rows.append(full)
        rows.append([v % ell for v in full])
    A = [prod(p**row[i] for p, row in zip(primes, rows)) for i in range(k)]
    root = prod(p**(sum(row)//ell) for p, row in zip(primes, rows))
    integers = [prod(p**row[i] for p, row in zip(primes, full_rows)) for i in range(k)]
    integer_root = prod(p**(sum(row)//ell) for p, row in zip(primes, full_rows))
    assert prod(A) == root**ell and prod(integers) == integer_root**ell
    assert all((j-i) % gcd(A[i], A[j]) == 0
               and (j-i) % gcd(integers[i], integers[j]) == 0
               for i in range(k) for j in range(i+1, k))
    # The full maximal-anchor deletion inequality and the usual individual
    # factorial-power divisibility hold as well, not merely parity totals.
    deleted = set(anchors)
    for p, row in zip(primes, full_rows):
        assert sum(row[i] for i in range(k) if i not in deleted) <= vp(factorial(k-1),p)
    for i,a in enumerate(A):
        index_factorial = factorial(i)*factorial(k-1-i)
        assert index_factorial**(ell-1) % a == 0
    return primes, rows, full_rows, A, root


def crt_pair(x, m, r, s):
    assert gcd(m, s) == 1
    y = (r-x)*pow(m, -1, s) % s
    return x+m*y, m*s


def actual_crt_example(k, ell, anchors, primes, full_rows, A, q):
    """A positive primitive AP with the model's small-prime rows; v_q(F)=1.

    Its full product is NOT a power.  Independently changing d by a multiple
    of all congruence moduli makes d huge while preserving every condition.
    """
    assert q > k and all(q % p for p in range(2, isqrt(q)+1))
    n, modulus = 0, 1
    for p, j, row in zip(primes, anchors, full_rows):
        E = row[j]
        h = 2*vp(ell, p)+1 if ell % p == 0 else 1
        unitmod = p**h
        U = prod(((i-j)//(p**row[i])) % unitmod
                 for i in range(k) if i != j) % unitmod
        assert gcd(U, p) == 1
        u = pow(U, -1, unitmod)
        modp = p**(E+h)
        residue = (-j+p**E*u) % modp
        n, modulus = crt_pair(n, modulus, residue, modp)
    n, modulus = crt_pair(n, modulus, q, q*q)
    if n <= max(A):
        n += ((max(A)-n)//modulus+1)*modulus
    assert n > max(A)
    # d=1 (mod n*modulus) ensures primitivity and all local congruences.
    threshold = 64*k*(n+k+1)
    s = threshold//(n*modulus)+1
    d = 1+n*modulus*s
    assert d > threshold and gcd(n,d) == 1
    assert 4*(n+(k-2)*d) < d*d  # every possible block-height inequality
    if ell == 2:
        # The model even satisfies the coefficient-sensitive height for all
        # its repeated cores.  These are necessary inequalities only; the
        # small-prime cores need not be actual global cores of the terms.
        for i in range(k):
            for j in range(i+1,k):
                if A[i] == A[j]:
                    assert 4*A[i]*(n+i*d) < ((j-i)*d)**2
    for p, row in zip(primes, full_rows):
        terms = [n+i*d for i in range(k)]
        vals = [vp(t,p) for t in terms]
        assert vals == row and sum(vals) % ell == 0
        h = 2*vp(ell,p)+1 if ell % p == 0 else 1
        unit = prod((t//p**v) % (p**h) for t,v in zip(terms,vals)) % (p**h)
        assert unit == 1
    assert vp(n,q) == 1 and all((n+i*d) % q for i in range(1,k))
    return len(str(n)), len(str(d))


# Exact minimal equal-product pair patterns with three/four equally spaced sums.
def min_equal_product_pattern(max_index, length):
    D = defaultdict(list)
    for a in range(1,max_index+1):
        for b in range(a,max_index+1):
            D[a*b].append((a+b, a, b))
    candidates = []
    for P, rows in D.items():
        by_sum = {s: (a,b) for s,a,b in rows}
        sums = sorted(by_sum)
        for j,s in enumerate(sums):
            for t in sums[j+1:]:
                gap = t-s
                sums_ap = [s+i*gap for i in range(length)]
                if all(x in by_sum for x in sums_ap):
                    pairs = tuple(by_sum[x] for x in sums_ap)
                    candidates.append((max(max(x) for x in pairs), P, pairs))
    return min(candidates)


triple = min_equal_product_pattern(18,3)
four = min_equal_product_pattern(63,4)
assert triple == (18, 90, ((9,10),(6,15),(5,18)))
assert four == (63, 1008, ((28,36),(21,48),(18,56),(16,63)))
# A second minimal triple uses only five distinct positions.
assert 12*12 == 9*16 == 8*18 == 144
assert 12+12+8+18 == 2*(9+16)
assert (28+36,21+48,18+56,16+63) == (64,69,74,79)
# Exact rational inequality used in the all-large-k collision estimate.
assert 5040*5**11*9**105 < 4**11*10**105
print('equal-index-product minima: three pairs end at 18; four pairs end at 63')

# The k=35 full-unit square boundary tuple, previously exhibited at every
# place, survives ALL universal polynomial pair-group obstructions at k=35.
k = 35
R = squarefree_core(factorial(k-1))
assert R == 64822395
boundary = [R] + [squarefree_core(i) for i in range(1,k)]
assert isqrt(prod(boundary))**2 == prod(boundary)
groups35 = {xor_mask(g) for g in pair_groupings(k,4)}
assert Counter(mask.bit_count() for mask in groups35) == {4:187, 8:63}
for mask in groups35:
    z = prod(boundary[i] for i in range(k) if (mask>>i)&1)
    assert isqrt(z)**2 != z
sub35 = []
for I in proper_index_aps(k,4):
    z = prod(boundary[i] for i in I)
    if isqrt(z)**2 == z:
        sub35.append(I)
assert sub35 == [(10,15,20,25,30)]
print('k=35 full-unit square boundary: all 250 pair-group masks pass')

# The former k=110 boundary tuple evades the minimal-width eight-index
# pattern but fails the new equal-index-product pattern.
k = 110
old110 = [squarefree_core(factorial(k-1))] + [squarefree_core(i) for i in range(1,k)]
I8 = (16,18,21,28,36,48,56,63)
assert [old110[i] for i in I8] == [1,2,21,7,1,3,14,7]
assert prod(old110[i] for i in I8) == 294**2
canonical = (0,3,5,6,9,10,12,15)
checks = 0
for h in range(1,(k-1)//15+1):
    for a in range(k-15*h):
        z = prod(old110[a+h*i] for i in canonical)
        assert isqrt(z)**2 != z
        checks += 1
assert checks == 350
# The k=35 l=3,5,7 boundary systems all have index coefficients at the
# five new odd-power indices; rational roots can be re-scaled accordingly.
for ell in (3,5,7):
    for i in (8,9,12,16,18):
        a = prod(p**(vp(i,p)%ell) for p in primes_below(i+1) if i%p == 0)
        b = prod(p**(vp(i,p)//ell) for p in primes_below(i+1) if i%p == 0)
        assert i == a*b**ell
print('old k=110 boundary: 350 canonical tests pass, but new 8-index test fails')

# Square valuation model at the first untreated square length.  These rows
# can each be realized by a primitive p-adic AP with square product, but the
# same fixed coefficients fail the individual p=3 unit equations below.
k, ell = 110, 2
anchors2 = [84,99,105,74,36,102,8,42,61,74,43,33,42,29,6,
            94,66,30,56,66,90,2,86,104,48,40,5,67,25]
P2, rows2, full2, A2, root2 = parity_model(k,ell,anchors2)
assert root2 == 114318599578560377261492145171327447186623040005214519478467072000000000
assert len(set(A2)) == 59 and sum(c//2 for c in Counter(A2).values()) == 31
assert max(len(set(A2[a:a+73])) for a in range(k-72)) == 45
assert max(len(set(A2[a:a+81])) for a in range(k-80)) == 47
triples = [(a,a+h,a+2*h) for h in range(1,55) for a in range(k-2*h)
           if A2[a] == A2[a+h] == A2[a+2*h]]
assert len(triples) == 21
bits = [sum((row[i] << j) for j,row in enumerate(rows2)) for i in range(k)]
num_aps = 0
for I in proper_index_aps(k,4):
    z = 0
    for i in I:
        z ^= bits[i]
    assert z != 0
    num_aps += 1
assert num_aps == 17407
masks = {xor_mask(g) for g in pair_groupings(k,4)}
assert Counter(mask.bit_count() for mask in masks) == {4:1962, 6:158, 8:4006}
for mask in masks:
    z = 0
    for i in range(k):
        if (mask >> i) & 1:
            z ^= bits[i]
    assert z != 0
assert (A2[1], A2[4], A2[6]) == (41,133,6)
assert A2[1] % 3 == 2 and A2[4] % 3 == 1 and A2[6] % 3 == 0
size2 = actual_crt_example(k,ell,anchors2,P2,full2,A2,113)
print('k=110 square model: 31 pairs, 21 monochromatic triples,')
print('  all 17407 proper index APs and all 6126 pair-group masks pass')
print('  finite CRT realization has n,d digit lengths',size2,'and v_113(product)=1')
print('  nevertheless the fixed-unit equations fail at p=3 (indices 1,4,6)')

# A cube valuation model: all proper cube-subAPs and *all* universal
# polynomial three-pair equal-class obstructions pass, but the fixed-unit
# equations fail at p=7.  This is not the boundary tuple.
k, ell = 35, 3
anchors3 = [18,1,11,0,4,3,17,1,7,14,31]
P3, rows3, full3, A3, root3 = parity_model(k,ell,anchors3)
assert A3 == [51646,1805,2,13,66,1,20,11109,2,1,9,1,2,3,28,11,390,
              17,4,9,38,35,12,1,2,3,55,1,14,13,92,14415,2,1,102]
assert root3 == 418272360105600
aps3 = list(proper_index_aps(k,3))
assert len(aps3) == 1378
for I in aps3:
    assert any(sum(row[i] for i in I) % 3 for row in rows3)
all3 = list(pair_groupings(k,3))
assert len(all3) == 12439
for (a,b),(c,d),(e,f) in all3:
    assert any((row[a]+row[b])%3 != (row[c]+row[d])%3 or
               (row[c]+row[d])%3 != (row[e]+row[f])%3 for row in rows3)
assert A3[0] % 7 == 0 and A3[2] == 2 and A3[3] == 13
assert {x**3 % 7 for x in range(1,7)} == {1,6} and 4 not in {1,6}
size3 = actual_crt_example(k,ell,anchors3,P3,full3,A3,37)
print('k=35 cube model: all 1378 proper index APs and all 12439')
print('  three-pair groupings pass; CRT realization has v_37(product)=1')
print('  fixed-unit equations nevertheless fail at p=7 (indices 0,2,3)')
print('all exact pair-grouping certificates passed')
