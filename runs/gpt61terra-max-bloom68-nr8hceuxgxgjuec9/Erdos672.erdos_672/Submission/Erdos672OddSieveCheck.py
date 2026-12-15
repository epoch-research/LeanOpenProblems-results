#!/usr/bin/env python3
"""Independent exact checks for Erdos672OddGlobal.md; standard library only.

The exhaustive 35-term check uses a direct Cartesian product, not the
branch-and-bound implementation in Erdos672OddSieve.cpp.  CRT examples
realize prescribed SMALL-prime valuation rows; their products are explicitly
not perfect powers, and fixed-coefficient local solubility is not asserted.
"""
from itertools import combinations, product
from math import gcd, isqrt, prod


def primes_below(k):
    return [p for p in range(2, k)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def vp(n, p):
    assert n != 0
    n = abs(n)
    r = 0
    while n % p == 0:
        n //= p
        r += 1
    return r


def close(bits):
    return bool((bits & (bits >> 1)) or (bits & (bits >> 2)))


# Central-window finite lemma, direct enumeration, without pruning.  Primes
# 29 and 31 have no pair of divisible terms meeting indices 6,...,28.
k = 35
P = [5, 7, 11, 13, 17, 19, 23]
assert primes_below(k) == [2, 3] + P + [29, 31]
W = sum(1 << i for i in range(6, 29))
rows = {}
for p in P:
    rows[p] = [sum(1 << i for i in range(r, k, p))
               for r in range(min(p, k - p))]
    assert all(z.bit_count() >= 2 for z in rows[p])
    for i in range(k):
        has_companion = any(j != i and (j - i) % p == 0 for j in range(k))
        assert has_companion == (i % p < min(p, k - p))
for p in (29, 31):
    assert all(not any(j != i and (j - i) % p == 0 for j in range(k))
               for i in range(6, 29))
count = 0
for a, b, c, d, e, f in product(*(rows[p] for p in P[:-1])):
    base = a | b | c | d | e | f
    for g in rows[23]:
        count += 1
        if not close(W & ~(base | g)):
            raise AssertionError(('uncovered close pair missing', a, b, c, d, e, f, g))
assert count == 5 * 7 * 11 * 13 * 17 * 16 * 12 == 16336320
print('k=35 central cover: all 16,336,320 choices checked directly')

# Verify the explicit sharpness/barrier examples independently of the C++.
R35 = dict(zip([5,7,11,13,17,19,23,29,31], [1,3,8,2,13,15,0,5,2]))
good35 = [i for i in range(35) if all(i % p != r for p, r in R35.items())]
assert good35 == [4,7,9,12,14,18,20,22,25,27,29,32]
assert min(b-a for a, b in zip(good35, good35[1:])) == 2
P44 = [p for p in primes_below(44) if p >= 5]
R44 = dict(zip(P44, [0,0,1,11,0,8,18,4,0,1,2,0]))
assert P44 == [5,7,11,13,17,19,23,29,31,37,41,43]
good44 = [i for i in range(44) if all(i % p != r for p, r in R44.items())]
assert good44 == [3,6,9,13,16,19,22,26,29,32,36,39]
assert min(b-a for a, b in zip(good44, good44[1:])) == 3
assert (3, 6, 9) == tuple(good44[:3])
print('sharpness models: k=35 has no adjacent free pair; k=44 has gap >=3')


def crt(a, m, b, n):
    assert gcd(m, n) == 1
    return (a + m * ((b - a) * pow(m, -1, n) % n)) % (m*n), m*n


def construct_local_rows(k, ell, anchors, outside):
    """Actual AP n+6i; local product ell-powers for p<k; v_outside(F)=1.

    At each p>=5 below k, the chosen index has very high valuation E and
    all other valuations equal v_p(i-j).  Its unit is selected so the unit
    of the full product is 1 mod p^(2*v_p(ell)+1).
    """
    ps = [p for p in primes_below(k) if p >= 5]
    assert list(anchors) == ps and outside >= k
    assert outside in primes_below(outside + 1)
    n, modulus = 1, 6
    data = {}
    for p in ps:
        j = anchors[p]
        assert 0 <= j < k
        val = [0 if i == j else vp(i-j, p) for i in range(k)]
        h = 2 * (1 if p == ell else 0) + 1
        E = max(val) + h
        E += (-sum(val) - E) % ell
        val[j] = E
        assert E > max(v for i, v in enumerate(val) if i != j)
        assert E - max(v for i, v in enumerate(val) if i != j) >= h
        assert sum(val) % ell == 0
        modunit = p**h
        U = prod((6*(i-j) // p**val[i]) % modunit
                 for i in range(k) if i != j) % modunit
        assert gcd(U, p) == 1
        u = pow(U, -1, modunit)
        pm = p**(E+h)
        n, modulus = crt(n, modulus, (-6*j + p**E*u) % pm, pm)
        data[p] = (j, val, h)
    n, modulus = crt(n, modulus, outside, outside**2)
    if n == 0:
        n += modulus
    assert n > 0 and gcd(n, 6) == 1
    terms = [n+6*i for i in range(k)]
    kernels = [1] * k
    for p, (j, expected, h) in data.items():
        actual = [vp(t, p) for t in terms]
        assert actual == expected and sum(actual) % ell == 0
        unit = prod((t // p**e) % p**h for t, e in zip(terms, actual)) % p**h
        assert unit == 1
        for i, e in enumerate(actual):
            kernels[i] *= p**(e % ell)
    assert vp(terms[0], outside) == 1
    assert all(t % outside for t in terms[1:])
    assert vp(prod(terms), outside) == 1
    assert all(t % 2 and t % 3 for t in terms)
    return n, terms, kernels, data


def fixed_unit_failure_29(k, anchor, coefficients):
    """Two incompatible unit 7th-power characters, for any primitive d.

    The anchor coefficient is 29-divisible.  For a primitive local solution,
    d is therefore a unit and n=-anchor*d (mod 29).  At an unmarked index i,
    ((i-anchor)/a_i)^4 must be the SAME for all i, since the seventh-power
    subgroup of F_29^* is the kernel of z -> z^4.
    """
    assert coefficients[anchor] % 29 == 0
    values = {}
    for i in range(k):
        if i == anchor or (i-anchor) % 29 == 0:
            continue
        assert coefficients[i] % 29
        u = ((i-anchor) * pow(coefficients[i], -1, 29)) % 29
        values.setdefault(pow(u, 4, 29), i)
    assert len(values) >= 2
    chars = list(values)
    return values[chars[0]], values[chars[1]], chars[0], chars[1]


# r is also an eligible anchor index in each residue class.  The remaining
# large prime 37 or 47 is a genuine exponent-one obstruction to a power.
for k, anchors, q, expected_free in [
    (35, R35, 37, good35),
    (44, R44, 47, good44),
]:
    n, terms, A, data = construct_local_rows(k, 7, anchors, q)
    core_free = [i for i, a in enumerate(A) if a == 1]
    assert set(expected_free) <= set(core_free)
    if k == 35:
        # The 5-anchor exponent happens to be 0 modulo 7, so one extra
        # index has trivial small-prime kernel; the cover was an overestimate.
        assert core_free == [1] + good35
    else:
        assert core_free == good44
    assert min(b-a for a, b in zip(core_free, core_free[1:])) >= (2 if k == 35 else 3)
    exponents = {p: sum(vp(a, p) for a in A) for p in anchors}
    assert all(e % 7 == 0 for e in exponents.values())
    model_root = prod(p**(e//7) for p, e in exponents.items())
    assert prod(A) == model_root**7
    # At p=2,3, the 7th-power map on units is bijective. At all p>=5 below k
    # the explicit unit congruence and valuation conditions give local powers.
    print(f'k={k}, d=6: CRT n has {len(str(n))} digits; local product 7th powers '
          f'at p<{k}, but v_{q}(F)=1')
    # These are valuation/product-power models only, not full-unit adelic
    # points.  This unit failure holds for every primitive 29-adic d, not
    # merely for the CRT representative d=6.
    i, j, ci, cj = fixed_unit_failure_29(k, anchors[29], A)
    print('  fixed-coefficient 29-adic unit failure at indices '
          f'{i},{j} (characters {ci},{cj})')

# Larger, actually realized SMALL-prime valuation models.  At k=65, the
# uncovered positions evade both the close-pair and ordinary 3-AP tests but
# fail a polynomial three-pair grouping.  At k=70 they even evade every
# universal polynomial three-pair test whose six terms are all uncovered.
R65 = dict(zip([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61],
               [3,6,9,11,12,16,17,1,25,15,21,2,2,4,5,0]))
R70 = dict(zip([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67],
               [0,3,0,8,12,18,19,28,23,14,0,26,1,9,2,6,1]))
G65 = [7,10,14,19,22,26,32,36,39,44,47,51,60]
G70 = [4,7,13,16,27,32,36,39,43,49,53,58,64]


def select_deep_anchors(k, residues):
    out = {}
    for p, r in residues.items():
        I = list(range(r, k, p))
        # Non-anchor valuations are < 7 at these lengths.  Choosing a
        # nonzero anchor residue makes the kernel support exactly the row.
        options = [j for j in I if sum(vp(i-j, p) for i in I if i != j) % 7]
        assert options
        out[p] = options[0]
    return out


def all_good_polynomial_groups(G):
    # A pair (a,b) gives n^2+(a+b)nd+ab*d^2.  APs of these polynomials
    # with ds,dp>=0 have positive step for every n,d>0.
    pairs = sorted((a+b, a*b, a, b) for z, a in enumerate(G) for b in G[z:])
    lookup = {(s, p): (a, b) for s, p, a, b in pairs}
    out = []
    for z, (s, p, a, b) in enumerate(pairs):
        for t, q, c, d in pairs[z+1:]:
            ds, dp = t-s, q-p
            if ds < 0 or dp < 0:
                continue
            e = lookup.get((s+2*ds, p+2*dp))
            if e is not None:
                out.append(((a,b), (c,d), e))
    return out


for k, R, G, q in [(65, R65, G65, 67), (70, R70, G70, 71)]:
    assert list(R) == [p for p in primes_below(k) if p >= 5]
    assert all(0 <= r < min(p, k-p) for p, r in R.items())
    assert [i for i in range(k) if all(i % p != r for p, r in R.items())] == G
    assert min(b-a for a,b in zip(G,G[1:])) >= 3
    assert not any(a+c == 2*b for a,b,c in combinations(G,3))
    A = select_deep_anchors(k, R)
    n, terms, kernels, data = construct_local_rows(k, 7, A, q)
    assert [i for i, a in enumerate(kernels) if a == 1] == G
    exponents = {p: sum(vp(a,p) for a in kernels) for p in R}
    assert all(e % 7 == 0 for e in exponents.values())
    root = prod(p**(e//7) for p, e in exponents.items())
    assert prod(kernels) == root**7
    i, j, ci, cj = fixed_unit_failure_29(k, A[29], kernels)
    print(f'  fixed-coefficient 29-adic unit failure at {i},{j} '
          f'(characters {ci},{cj})')
    groups = all_good_polynomial_groups(G)
    if k == 65:
        assert ((7,26),(19,32),(22,47)) in groups
        assert ((14,47),(19,44),(26,39)) in groups
        assert (7+26, 19+32, 22+47) == (33,51,69)
        assert (7*26, 19*32, 22*47) == (182,608,1034)
        assert len(groups) == 2
    else:
        assert not groups
    print(f'k={k}: actual d=6 CRT model, {len(G)} small-kernel-one indices; '
          f'{len(groups)} all-good polynomial triple groupings; '
          f'v_{q}(F)=1, n has {len(str(n))} digits')

# The d=6 local-product construction for ell=3 at the exceptional prime 3.
assert prod(7+6*i for i in range(35)) % 9 == 1
assert {pow(x,7,29) for x in range(1,29)} == {
    x for x in range(1,29) if pow(x,4,29) == 1
}

# Actual two-term powers test the close-pair prime and the lost ell factor.
# k=2 is intentionally outside the length-35 central-window theorem.
assert gcd(1,342) == 1 and 1*(1+342) == 7**3
assert 342 == 2 * 3**2 * 19 and 19 % 3 == 1
assert 7-1 == 2*3  # W = d/(3*19), not d or d/19
assert gcd(1,127) == 1 and 1*(1+127) == 2**7
assert 127 in primes_below(128) and 127 % 7 == 1  # odd step allowed

# Numerical corollaries of 2V > ell^ell*(3W)^(ell-1).
C3 = 3**3 * 6**2
C7 = 7**7 * 18**6
assert C3 == 972 and C7 == 28010528989632
assert 2*3*7**2 <= C3 < 2*3*7**3
assert 2*7*29**8 <= C7 < 2*7*29**9
assert C7//2+1 == 14005264494817
assert C7//14+1 == 2000752070689
print('numeric cube/seventh-power consequences checked exactly')
