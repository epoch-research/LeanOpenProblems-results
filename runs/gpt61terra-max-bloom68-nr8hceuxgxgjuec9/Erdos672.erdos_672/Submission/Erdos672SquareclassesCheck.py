#!/usr/bin/env python3
"""Finite certificates for Erdos672Squareclasses.md; standard library only.

A check of a finite inequality or colouring is not an assertion that any
local valuation pattern is a global AP solution. No search here changes Spec.
"""
from itertools import combinations
from math import factorial, gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def nonresidue(q, p):
    assert prime(p) and p % 2 == 1 and q % p != 0
    return pow(q % p, (p - 1) // 2, p) == p - 1


def first_nonresidue_primes(p, count):
    result = []
    q = p + 1
    while len(result) < count:
        if prime(q) and nonresidue(q, p):
            result.append(q)
        q += 1
    return result


def capacity(N, p, q):
    r = (p - 1) // 2
    return min((N + q - 1) // q, r * ((N + p*q - 1) // (p*q)))


def squarefree_kernel(n):
    assert n > 0
    k = 1
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e ^= 1
        if e:
            k *= p
        p += 1
    return k*n


def is_square(n):
    return isqrt(n)**2 == n


def aps4(n):
    for h in range(1, (n - 1)//3 + 1):
        for a in range(n - 3*h):
            yield tuple(a + j*h for j in range(4))


def pattern8(n):
    indices = (0, 3, 5, 6, 9, 10, 12, 15)
    for h in range(1, (n - 1)//15 + 1):
        for a in range(n - 15*h):
            yield tuple(a + j*h for j in indices)


def validate_blocker(n, bad_count):
    # Every set of at most bad_count bad positions misses a four-term AP.
    # It suffices to test sets of exactly bad_count.
    assert bad_count <= n
    edges = [sum(1 << i for i in A) for A in aps4(n)]
    count = 0
    for bad in combinations(range(n), bad_count):
        mask = sum(1 << i for i in bad)
        assert any(mask & edge == 0 for edge in edges), (n, bad)
        count += 1
    return count


# Exact hitting-set statements used only for b<=8. For larger b we instead
# use b+1 disjoint blocks, which has an elementary non-computational proof.
blockers = {0: 4, 1: 7, 2: 11, 3: 12, 4: 14, 5: 16, 6: 18, 7: 20, 8: 22}
for b, n in blockers.items():
    count = validate_blocker(n, b)
    print(f'blockers: at most {b} bad indices among {n}: all {count} cases pass')

# b is the number of permitted odd squareclass primes; B is the required
# number of odd AP terms. For b>8 the fallback is 4(b+1) disjoint blocks.
thresholds = {
    0: 4, 1: 7, 2: 11, 3: 12, 4: 15, 5: 20, 6: 25, 7: 30,
    8: 33, 9: 40, 10: 44, 11: 55, 12: 55, 20: 100, 21: 105,
    30: 160, 50: 310,
}
for b, B in thresholds.items():
    base = blockers[b] if b in blockers else 4 * (b + 1)
    assert B >= base
    rows = []
    for p in range(3, 2*b, 2):
        if not prime(p):
            continue
        qs = first_nonresidue_primes(p, b-1)
        r = (p-1)//2
        witness = None
        for N in range(p, B+1):
            lower = (N//p)*r
            upper = sum(capacity(N, p, q) for q in qs)
            if lower > upper:
                witness = (p, N, lower, upper)
                break
        assert witness is not None, (b, B, p, qs)
        rows.append(witness)
    print(f'sieve: b={b:2}, B={B:3}; checked {len(rows)} odd primes; '
          f'worst N={max((row[1] for row in rows), default=0)}')
    if b in (4, 5, 6, 7, 12, 20):
        print('  (p,N,lower,upper):', rows)

# If d is even and the full product square, every active odd prime is <k=L.
# Hence the p>=L hitting-set case cannot occur. Verify the smaller C_b bounds
# using the same nonresidue inequalities, independently of the B_b checks.
even_thresholds = {
    0: 4, 1: 4, 2: 6, 3: 10, 4: 15, 5: 20, 6: 25, 7: 30,
    8: 33, 9: 35, 10: 42, 11: 55, 12: 55, 20: 100, 21: 105,
    30: 160, 50: 310,
}
assert even_thresholds.keys() == thresholds.keys()
for b, C in even_thresholds.items():
    assert 4 <= C <= thresholds[b]
    witnesses = []
    for p in range(3, 2*b, 2):
        if prime(p):
            qs = first_nonresidue_primes(p, b-1)
            r = (p-1)//2
            N = next((N for N in range(p, C+1)
                      if (N//p)*r > sum(capacity(N, p, q) for q in qs)), None)
            assert N is not None, (b, C, p, qs)
            witnesses.append((p, N))
    print(f'even-step sieve: b={b:2}, C={C:3}; checked {len(witnesses)} odd primes')

# Check the symbolic 4-product AP via its coefficients.
pairs = [(0,9), (3,10), (5,12), (6,15)]
assert [a+b for a,b in pairs] == [9,13,17,21]
assert [a*b for a,b in pairs] == [0,30,60,90]
assert sorted(x for ab in pairs for x in ab) == [0,3,5,6,9,10,12,15]

# Enumerate universal polynomial pair-product APs on eight distinct indices.
# Their pair sums and pair products must be APs. For their common difference
# to be positive for all x,d>0, the increments of both coefficients must be
# nonnegative and not both zero. With these conditions there is no width <15
# grouping, and the displayed one is unique on [0,15].
def universal_pair_groupings(width):
    lookup = {(a+b, a*b): (a,b) for a,b in combinations(range(width+1), 2)}
    for (s, p), first in lookup.items():
        for (t, q), second in lookup.items():
            ds, dp = t-s, q-p
            if ds < 0 or dp < 0 or ds+dp == 0 or len(set(first+second)) < 4:
                continue
            third = lookup.get((s+2*ds, p+2*dp))
            fourth = lookup.get((s+3*ds, p+3*dp))
            if third is not None and fourth is not None:
                if len(set(first+second+third+fourth)) == 8:
                    yield (first,second,third,fourth)

for width in range(7, 15):
    assert not list(universal_pair_groupings(width))
assert list(universal_pair_groupings(15)) == [tuple(pairs)]
print('universal 8-index pair grouping: minimal width 15, unique in [0,15]')

# Check the explicit step-only family and sample the elementary isolation
# equivalence against direct gcds of the complementary products.
k = 100
step = prod(p for p in range(2, 51) if prime(p))
missing = [p for p in range(2, k) if prime(p) and step % p]
assert missing == [53,59,61,67,71,73,79,83,89,97]
assert sum((k+p-1)//p for p in missing) == 20 < k//4
positions = 0
for k in range(1, 14):
    for n in range(1, 16):
        for d in range(1, 13):
            if gcd(n, d) != 1:
                continue
            terms = [n+i*d for i in range(k)]
            for i, term in enumerate(terms):
                direct = gcd(term, prod(terms[:i] + terms[i+1:])) == 1
                by_factorials = gcd(term, factorial(i)*factorial(k-1-i)) == 1
                by_small_primes = all(term % p for p in range(2, max(i,k-1-i)+1)
                                      if prime(p))
                assert direct == by_factorials == by_small_primes
                positions += 1
print(f'isolation equivalences: {positions} sample positions; k=100 step count 20<25')

# Exhaustive branch-and-bound proof for the zero-sum colour lemma. A colour is
# an element of F_2^2, encoded by 0..3; XOR is its addition. Normalizing the
# first colour to zero is valid because the forbidden patterns have even size.
V = [0]*26
nodes = [0]*27
fixed8 = (0,3,5,6,9,10,12,15)

def extend(i):
    nodes[i] += 1
    if i == len(V):
        return
    forbidden = 0
    # Any new zero-sum 4-AP must have its final index equal to i.
    for h in range(1, i//3 + 1):
        forbidden |= 1 << (V[i-h] ^ V[i-2*h] ^ V[i-3*h])
    # Likewise for the translated/dilated 8-index grouping pattern.
    for h in range(1, i//15 + 1):
        x = 0
        for j in fixed8[:-1]:
            x ^= V[i-(15-j)*h]
        forbidden |= 1 << x
    if i == 0:
        forbidden |= 0b1110
    for colour in range(4):
        if not (forbidden >> colour) & 1:
            V[i] = colour
            extend(i+1)

extend(0)
assert nodes[26] == 0 and nodes[25] == 96 and sum(nodes) == 286054
witness = [int(c) for c in '0001021222011303202333023']
assert len(witness) == 25 and witness[0] == 0
for indices in list(aps4(25)) + list(pattern8(25)):
    v = 0
    for i in indices:
        v ^= witness[i]
    assert v != 0, indices
print('F2^2 colour search: 286054 nodes, 96 length-25 solutions, none of length 26')

# The requested actual nonprimitive AP: the normalization changes an odd
# number of terms, so the common gcd cannot simply be discarded.
actual = [120, 240, 360, 480, 600]
assert actual == [120 + i*120 for i in range(5)]
assert gcd(actual[0], 120) == 120
assert prod(actual) == 1728000**2
assert [squarefree_kernel(a) for a in actual] == [30,15,10,30,6]
assert prod(a//120 for a in actual) == 120 and not is_square(120)
assert all(not is_square(prod(actual[i] for i in I)) for I in aps4(5))
print('nonprimitive 5-AP: product 1728000^2; normalized product 120, nonsquare')

# The full fixed-kernel boundary model, and the valuation model already in the
# companion note: every four-index AP and every new eight-index pattern still
# has nonsquare coefficient product. No assertion of global solubility.
model35 = (14,57,2,115,3,1,22,21,5,1,2,17,1,15,182,1,6,11,10,1,19,7,6,1,1,3,46,13,255,1,2,3,2,5,6)
for k in (6, 7, 35):
    model = [squarefree_kernel(factorial(k-1))] + [squarefree_kernel(i) for i in range(1,k)]
    assert is_square(prod(model))
    for I in aps4(k):
        assert not is_square(prod(model[i] for i in I)), (k, I)
    for I in pattern8(k):
        assert not is_square(prod(model[i] for i in I)), (k, I)
    print('fixed-kernel boundary k=',k,'passes all 4-AP and 8-pattern tests', sep='')
assert is_square(prod(model35))
assert all(not is_square(prod(model35[i] for i in I))
           for I in list(aps4(35)) + list(pattern8(35)))
print('k=35 adversarial valuation model passes all 4-AP and 8-pattern tests')
print('All certificates passed.')
