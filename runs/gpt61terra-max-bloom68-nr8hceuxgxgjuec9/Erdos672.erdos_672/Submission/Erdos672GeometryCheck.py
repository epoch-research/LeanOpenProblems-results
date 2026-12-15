#!/usr/bin/env python3
"""Exact checks for the geometric counterexample and the k=35,...,41 square sieve.

No floating-point arithmetic or external package is used.  The field sieve
exhausts all 0/R(p,j) rows via an independent 4+4 meet-in-the-middle, then
checks every survivor by direct Legendre arithmetic.  See the companion note.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, gcd, isqrt, prod


def valuation(n, p):
    assert n
    n = abs(n)
    ans = 0
    while n % p == 0:
        ans += 1
        n //= p
    return ans


def row(k, p, ell, j):
    r = [valuation(i-j, p) % ell if i != j else 0 for i in range(k)]
    r[j] = -sum(r) % ell
    return tuple(r)


def boundary_check():
    A = (9, 4, 1, 6)
    n, d, X = 9, -5, (1, 1, -1, -1)
    assert prod(A) == 6**3 and gcd(n, d) == 1
    assert all(n+i*d == A[i]*X[i]**3 for i in range(4))
    assert tuple(valuation(a, 2) if a % 2 == 0 else 0 for a in A) == row(4, 2, 3, 1)
    assert tuple(valuation(a, 3) if a % 3 == 0 else 0 for a in A) == row(4, 3, 3, 0)
    assert [j for j in range(4) if row(4, 2, 3, j) == row(4, 2, 3, 1)] == [1]
    assert [j for j in range(4) if row(4, 3, 3, j) == row(4, 3, 3, 0)] == [0]
    assert all((j-i) % gcd(A[i], A[j]) == 0 for i in range(4) for j in range(i+1,4))
    # If X_j=0 then all A_i/(i-j), i!=j, share one rational cube class.
    pairs = ((1,3),(0,2),(0,1),(0,1))
    ratios = tuple(Fraction(A[i]*(h-j), A[h]*(i-j)) for j,(i,h) in enumerate(pairs))
    assert ratios == (Fraction(2), Fraction(-9), Fraction(9,8), Fraction(3,2))
    for r, p in zip(ratios, (2,3,3,3)):
        assert (valuation(r.numerator,p)-valuation(r.denominator,p)) % 3
    # If d=0, A_1/A_2 must be a rational cube, but it is 4.
    assert Fraction(A[1],A[2]) == 4 and valuation(4,2) % 3
    roots5 = (4,2,2,4)
    assert all((A[i]*roots5[i]**3 - i-1) % 5 == 0 for i in range(4))
    assert all((3*A[i]*roots5[i]**2) % 5 for i in range(4))
    assert all(Fraction(i+1,A[i]) > 0 for i in range(4))
    assert [Fraction(1,i) for i in (12,6,4,3)] == [Fraction(j,12) for j in (1,2,3,4)]
    assert [Fraction(1,i) for i in (6,3,2)] == [Fraction(j,6) for j in (1,2,3)]
    print('cubic counterexample: rows, rational point, all four boundary obstructions,')
    print('  p=5 Hensel residues, and the reciprocal-index identities verified')


def bitmask(r):
    return sum(int(v & 1) << i for i,v in enumerate(r))


def normalize(mask, allbits):
    return mask ^ (allbits if mask & 1 else 0)


def legendre(a, q):
    a %= q
    if not a:
        return 0
    b = pow(a, (q-1)//2, q)
    assert b in (1, q-1)
    return 1 if b == 1 else -1


def targets(k, q):
    """Normalized possible character profiles, filling at most one zero."""
    allbits = (1 << k)-1
    out = {0}  # d=0 modulo q
    for t in range(q):
        chars = [legendre(t+i,q) for i in range(k)]
        zeros = [i for i,c in enumerate(chars) if not c]
        assert len(zeros) <= 1
        for fill in ((-1,1) if zeros else (0,)):
            cc = chars[:]
            if zeros:
                cc[zeros[0]] = fill
            raw = sum((cc[i] == -1) << i for i in range(k))
            out.add(normalize(raw,allbits))
    return out


def direct_match(rows, q):
    """Independent direct Legendre comparison, without packed signatures."""
    k = len(next(iter(rows.values())))
    c = [legendre(prod(pow(p,rows[p][i],q) for p in rows),q) for i in range(k)]
    assert all(c)
    for t in range(q+1):
        v = [1 if t == q else legendre(t+i,q) for i in range(k)]
        ref = next(i for i in range(k) if v[i])
        if all(not v[i] or c[i]*v[ref] == c[ref]*v[i] for i in range(k)):
            return True
    return False


def square110_two_field_barrier():
    # A mixed array passing Q=113,127, but not the coupled Q_3 equations.
    k = 110
    r2 = row(k,2,2,107)
    r11 = row(k,11,2,10)
    assert [j for j in range(k) if row(k,2,2,j) == r2] == [107]
    assert [j for j in range(k) if row(k,11,2,j) == r11] == list(range(10,110,11))
    assert (sum(r2),sum(r11)) == (38,10)
    A = tuple(2**x * 11**y for x,y in zip(r2,r11))
    assert A[:2] == (1,2) and all(a % 3 for a in A)
    assert prod(A) == 84437106688**2
    assert all((j-i) % gcd(A[i],A[j]) == 0 for i in range(k) for j in range(i+1,k))
    assert all(legendre(p,q) == 1 for p in (2,11) for q in (113,127))
    assert direct_match({2:r2,11:r11},113)
    assert direct_match({2:r2,11:r11},127)
    assert not direct_match({2:r2,11:r11},131)
    print('k=110 mixed 2/11 array: locally soluble at 113 and 127;')
    print('  a_0=1, a_1=2 and the zero 3-row force insolubility at 3')


# (auxiliary primes; visible matches; hidden extensions; two-field survivors; mixed)
COUNTS = {
    35: ((37,41,43),1028,23760,56,20),
    36: ((37,41,43),1060,17024,60,23),
    37: ((37,41,43),790,17472,56,18),
    38: ((41,43,47),110,200448,384,339),
    39: ((41,43,47),106,341496,459,410),
    40: ((41,43,47),98,498960,540,487),
    41: ((41,43,47),88,950950,627,570),
}


def square_sieve(k):
    qs, visible_count, hidden_count, second_count, mixed_count = COUNTS[k]
    q1,q2,q3 = qs
    P = tuple(p for p in range(2,k) if all(p % d for d in range(2,isqrt(p)+1)))
    allbits = (1 << k)-1
    # Each option is (row tuple, normalized row mask, set of possible anchors).
    opt = {}
    for p in P:
        anchor_masks = {(0,)*k: allbits}
        for j in range(k):
            r = row(k,p,2,j)
            if any(r):
                anchor_masks[r] = anchor_masks.get(r,0) | (1 << j)
        opt[p] = [(r,normalize(bitmask(r),allbits),anchors)
                  for r,anchors in anchor_masks.items()]
    T1,T2,T3 = (targets(k,q) for q in qs)
    assert tuple(map(len,(T1,T2,T3))) == tuple(q+k+1 for q in qs)
    # These fixed row splits are different from the C++ automatic partition.
    if k <= 37:
        L,R,H = (2,13,19,29), (5,17,23,31), (3,7,11)
    else:
        L,R,H = (3,7,13), (11,17,19,29), (2,5,23,31,37)
    assert set(L+R+H) == set(P)
    assert all(legendre(p,q1) == -1 for p in L+R)
    assert all(legendre(p,q1) == 1 for p in H)
    weights = {p: tuple(legendre(p,q) == -1 for q in qs) for p in P}

    def combine(ps, selection):
        a = allbits
        chars = [0,0,0]
        for p,o in zip(ps,selection):
            _,rm,am = o
            a &= am
            for j,w in enumerate(weights[p]):
                if w:
                    chars[j] ^= rm
        return tuple(chars),a

    left = defaultdict(list)
    for v in product(*(opt[p] for p in L)):
        chars,anchors = combine(L,v)
        left[chars[0]].append((v,chars,anchors))
    visible = []
    for v in product(*(opt[p] for p in R)):
        cR,aR = combine(R,v)
        for target in T1:
            for u,cL,aL in left.get(cR[0]^target,()):
                visible.append((u+v,tuple(x^y for x,y in zip(cL,cR)),aL&aR))
    assert len(visible) == visible_count
    hidden = [(v,*combine(H,v)) for v in product(*(opt[p] for p in H))]
    assert len(hidden) == hidden_count
    second = []
    test2 = T2.__contains__
    for vv,cc,aa in visible:
        for hh,hc,ha in hidden:
            if test2(cc[1]^hc[1]):
                rows = {p:o[0] for p,o in zip(L+R+H,vv+hh)}
                assert direct_match(rows,q1) and direct_match(rows,q2)
                third_direct = direct_match(rows,q3)
                assert third_direct == ((cc[2]^hc[2]) in T3)
                second.append((rows,aa&ha,third_direct))
    assert len(second) == second_count
    assert sum(not anchors for _,anchors,_ in second) == mixed_count
    final = [rows for rows,_,ok in second if ok]
    assert len(final) == 3
    key = lambda rows: tuple(rows[p] for p in P)
    expected = {tuple((0,)*k for p in P)}
    expected |= {tuple(row(k,p,2,j) for p in P) for j in (0,k-1)}
    assert {key(rows) for rows in final} == expected
    for rows in final:
        A = [prod(p**rows[p][i] for p in P) for i in range(k)]
        assert isqrt(prod(A))**2 == prod(A)
        if any(rows[p] != (0,)*k for p in P):
            # Identify the endpoint; away from it the coefficient is sf(distance).
            endpoint = 0 if key(rows) == tuple(row(k,p,2,0) for p in P) else k-1
            for i,a in enumerate(A):
                if i == endpoint:
                    continue
                r = abs(i-endpoint)
                assert a == prod(p**(valuation(r,p)%2) for p in P if r % p == 0)
            quotient = factorial(k-1)//A[endpoint]
            assert quotient*A[endpoint] == factorial(k-1)
            assert isqrt(quotient)**2 == quotient
    print(f'k={k}, Q={qs}: visible={visible_count}, hidden={hidden_count}, '
          f'two-field={second_count}, mixed={mixed_count}, '
          f'three-field=3 endpoints/zero',flush=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--all',action='store_true',help='also audit k=36,...,41')
    parser.add_argument('--k',type=int,choices=COUNTS,default=35)
    args = parser.parse_args()
    boundary_check()
    square110_two_field_barrier()
    for k in (COUNTS if args.all else (args.k,)):
        square_sieve(k)
    print('All independent exact checks passed.')
