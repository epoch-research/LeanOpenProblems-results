#!/usr/bin/env python3
"""Complete finite valuation certificate for k=35, exponent 7, <=2 anchors.

This checks the finite lemma explained in Erdos672PairGrouping.md.  It does
not establish the unrestricted theorem, and uses no external packages.
"""
from itertools import combinations
from math import isqrt

K, ELL = 35, 7
P = (2,3,5,7,11,13,17,19,23,29,31)
NP = len(P)
assert P == tuple(x for x in range(2,K)
                  if all(x % r for r in range(2, isqrt(x)+1)))


def capped_valuation(x,p,H):
    if x == 0:
        return H
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def deep_row(p,j):
    """Rows from an anchor with valuation > every index-gap valuation."""
    row = [0]*K
    for i in range(j % p, K, p):
        if i != j:
            x, e = abs(i-j), 0
            while x % p == 0:
                x //= p
                e += 1
            row[i] = e % ELL
    row[j] = (-sum(row)) % ELL
    assert sum(row) % ELL == 0
    return tuple(row)


# Complete shallow-row check.  H is the first exponent with p^H > K-1.
# For each residue z mod p^H, either z equals a unique index (the deep case)
# or the entire exact valuation row is already determined (the shallow case).
shallow2 = []
for p in P:
    H, power = 1, p
    while power <= K-1:
        H += 1
        power *= p
    assert power == p**H and power > K-1
    shallow = {}
    for z in range(power):
        row = tuple(capped_valuation((z-i) % power,p,H) for i in range(K))
        deep_positions = [i for i,v in enumerate(row) if v == H]
        assert len(deep_positions) <= 1
        if not deep_positions and sum(row) % ELL == 0:
            mx = max(row)
            maxima = tuple(i for i,v in enumerate(row) if v == mx)
            shallow[row] = (z,maxima)
    if p == 2:
        assert sorted((z, maxs) for z,maxs in shallow.values()) == [
            (40,(8,)), (42,(10,)), (49,(17,)), (56,(24,)), (58,(26,))]
        shallow2 = [(z,maxs[0],row) for row,(z,maxs) in shallow.items()]
    else:
        assert not shallow, (p, shallow)
assert len(shallow2) == 5

# A class vector is encoded in base 8: one digit per prime, in {0,...,6}.
# Adding a previously absent prime digit can never merge two distinct vectors.
def encode(rows):
    return tuple(sum(row[i] << (3*j) for j,row in enumerate(rows)) for i in range(K))


def distinct(v):
    return len(set(v)) == K


def gray_binary_profiles(options, fixed=None):
    """Enumerate all two-row choices, optionally holding p=2 fixed.

    On every Gray-code transition, update precisely the digit for one prime.
    Periodic direct recomputation checks the incremental enumeration itself.
    """
    offset = 0 if fixed is None else 1
    num = len(options)
    initial = [0]*K if fixed is None else list(fixed)
    A = [initial[i] + sum(options[q][0][i] << (3*(q+offset))
                         for q in range(num)) for i in range(K)]
    diffs = [[(options[q][1][i]-options[q][0][i]) << (3*(q+offset))
              for i in range(K)] for q in range(num)]
    previous = 0
    for z in range(1 << num):
        gray = z ^ (z >> 1)
        if z:
            changed = gray ^ previous
            q = changed.bit_length()-1
            sign = 1 if gray & changed else -1
            A = [x+sign*y for x,y in zip(A,diffs[q])]
        if z % 257 == 0:
            direct = tuple(initial[i] + sum(options[q][(gray>>q)&1][i] <<
                           (3*(q+offset)) for q in range(num)) for i in range(K))
            assert tuple(A) == direct
        if distinct(A):
            yield gray, tuple(A)
        previous = gray


def same_pair_class(v, ab, cd):
    a,b = ab
    c,d = cd
    for q in range(NP):
        shift = 3*q
        lhs = ((v[a]>>shift)&7) + ((v[b]>>shift)&7)
        rhs = ((v[c]>>shift)&7) + ((v[d]>>shift)&7)
        if (lhs-rhs) % ELL:
            return False
    return True


def forbidden_five(v, reflect=False):
    def ix(t):
        return 34-t if reflect else t
    pairs = ((ix(12),ix(12)), (ix(9),ix(16)), (ix(8),ix(18)))
    return same_pair_class(v,pairs[0],pairs[1]) and same_pair_class(v,pairs[0],pairs[2])


# First, every active prime has a deep row.  For any two allowed anchors,
# enumerate both choices at each prime, then delete arbitrary primes to cover
# p|d.  If a ternary row assignment has distinct coefficients, adding all
# missing prime digits arbitrarily preserves distinctness, so it occurs among
# these deletions of distinct binary completions.
binary = []
for a,b in combinations(range(K),2):
    options = [(deep_row(p,a), deep_row(p,b)) for p in P]
    for mask,A in gray_binary_profiles(options):
        binary.append((a,b,mask,A))
assert len(binary) == 120

all_distinct = set()
for a,b,mask,A in binary:
    for active in range(1 << NP):
        digitmask = sum(7 << (3*q) for q in range(NP) if active >> q & 1)
        v = tuple(x & digitmask for x in A)
        if distinct(v):
            all_distinct.add(v)
assert len(all_distinct) == 54
left = sum(forbidden_five(v) for v in all_distinct)
right = sum(forbidden_five(v,True) for v in all_distinct)
assert all(forbidden_five(v) or forbidden_five(v,True) for v in all_distinct)
assert (left,right) == (27,27)

# Then p=2 is one of the five shallow rows.  Its unique maximum must be one
# of the two anchors.  All active p>2 rows are deep.  Again, adding absent
# p>2 digits preserves distinctness, so it suffices to inspect binary
# completions for the other ten primes.  There are none with 35 distinct
# coefficients.
shallow_distinct = 0
for z,anchor,row2 in shallow2:
    for other in range(K):
        if other == anchor:
            continue
        a,b = sorted((anchor,other))
        options = [(deep_row(p,a),deep_row(p,b)) for p in P[1:]]
        shallow_distinct += sum(1 for _ in gray_binary_profiles(options,row2))
assert shallow_distinct == 0

print('k=35, exponent 7: complete p-adic valuation-row classification passed')
print('  shallow active rows: only p=2, five rows, unique maxima 8,10,17,24,26')
print('  <=2 anchors: 120 distinct binary completions; 54 distinct ternary tuples')
print('  all 54 violate the five-index grouping, 27 from each endpoint')
print('  no distinct completion with a shallow p=2 row')
