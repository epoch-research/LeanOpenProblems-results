#!/usr/bin/env python3
"""Exact finite checks for Erdos672LongGrouping.md; standard library only.

The k=110 coefficients are a finite squareclass/valuation model, not a
primitive square-product AP.  The asserted p=3 unit obstruction is checked
explicitly.  In particular no global square-product witness is claimed.
"""
from collections import Counter
from math import factorial, gcd, isqrt, prod


def primes_below(k):
    return [p for p in range(2, k)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def coefficients(group):
    """Coefficients below the leading 1 for (X+a)(X+b)(X+c)."""
    a, b, c = group
    return (a+b+c, a*b+a*c+b*c, a*b*c)


def model():
    k = 110
    primes = primes_below(k)
    anchors = [84,99,105,74,36,102,8,42,61,74,43,33,42,29,6,
               94,66,30,56,66,90,2,86,104,48,40,5,67,25]
    assert len(primes) == len(anchors) == 29
    rows = []
    for p, j in zip(primes, anchors):
        row = [vp(abs(i-j), p) % 2 if i != j else 0 for i in range(k)]
        row[j] = sum(row) % 2
        assert sum(row) % 2 == 0
        assert sum(row) <= 2 * (((k+p-1)//p)//2)
        rows.append(row)
    bits = [sum(row[i] << h for h, row in enumerate(rows)) for i in range(k)]
    cores = [prod(p**row[i] for p, row in zip(primes, rows)) for i in range(k)]
    root = prod(p**(sum(row)//2) for p, row in zip(primes, rows))
    assert prod(cores) == root**2
    assert root == 114318599578560377261492145171327447186623040005214519478467072000000000
    assert all((j-i) % gcd(cores[i], cores[j]) == 0
               for i in range(k) for j in range(i+1, k))
    assert all((factorial(i)*factorial(k-1-i)) % cores[i] == 0
               for i in range(k))
    counts = Counter(cores)
    assert len(counts) == 59
    assert sum(c//2 for c in counts.values()) == 31
    assert sum(c*(c-1)//2 for c in counts.values()) == 241
    mismatch = []
    for j in range(k):
        incompatible = 0
        for p, row in zip(primes, rows):
            inactive_off_j = all(row[i] == 0 for i in range(k) if i != j)
            anchored = all(row[i] == vp(abs(i-j), p) % 2
                           for i in range(k) if i != j)
            incompatible += not (inactive_off_j or anchored)
        mismatch.append(incompatible)
    assert min(mismatch) == 20 and max(mismatch) == 23

    # This is a fatal coupled local-unit failure, not merely a failed search.
    assert (cores[1], cores[4], cores[6]) == (41, 133, 6)
    assert (cores[1] % 3, cores[4] % 3, cores[6] % 3) == (2, 1, 0)
    print('k=110 squareclass model: square total, 59 cores, 31 disjoint pairs,')
    print('  241 collision pairs, support/incidence/gcd/factorial checks pass')
    print('  fixed-coefficient local equations fail at 3 (indices 1,4,6)')
    return primes, rows, bits, cores


def crt_product_square_realization(primes, anchors, cores):
    """Actual primitive AP realizing all prescribed small-p rows.

    Its product is a square locally at every p<110, and 113 has exponent
    one.  In the 3-adically compatible model it also realizes all individual
    coefficient equations over Q_3.  This is not a global square product.
    """
    k = 110
    n, modulus = 0, 1
    desired = []
    for p,j in zip(primes,anchors):
        e = [vp(abs(i-j),p) if i != j else 0 for i in range(k)]
        h = 3 if p == 2 else 1
        E = max(e)+h
        E += (-sum(e)-E)%2
        e[j] = E
        desired.append(e)
        u_mod = p**h
        off = prod(((i-j)//p**e[i])%u_mod for i in range(k) if i != j)%u_mod
        unit = pow(off,-1,u_mod)
        local_mod = p**(E+h)
        residue = (-j+p**E*unit)%local_mod
        n += modulus*((residue-n)*pow(modulus,-1,local_mod)%local_mod)
        modulus *= local_mod
    q = 113
    residue, local_mod = q, q*q
    n += modulus*((residue-n)*pow(modulus,-1,local_mod)%local_mod)
    modulus *= local_mod
    if n <= max(cores):
        n += ((max(cores)-n)//modulus+1)*modulus
    threshold = 64*k*(n+k+1)
    d = 1+n*modulus*(threshold//(n*modulus)+1)
    assert n>0 and d>0 and gcd(n,d)==1 and d>threshold
    terms = [n+i*d for i in range(k)]
    for p,row in zip(primes,desired):
        val = [vp(t,p) for t in terms]
        assert val == row and sum(val)%2 == 0
        h = 3 if p==2 else 1
        unit = prod((t//p**e)%(p**h) for t,e in zip(terms,val))%(p**h)
        assert unit == 1
    for i in range(k):
        for j in range(i+1,k):
            if cores[i] == cores[j]:
                assert 4*cores[i]*terms[i] < ((j-i)*d)**2
    assert vp(terms[0],q)==1 and all(t%q for t in terms[1:])
    for t,a in zip(terms,cores):
        e_t,e_a = vp(t,3),vp(a,3)
        assert (e_t-e_a)%2==0 and (t//3**e_t)%3==(a//3**e_a)%3
    assert (len(str(n)),len(str(d))) == (174,348)
    print('  CRT AP: n,d have 174,348 digits; small-p rows and local products pass')
    print('  its fixed-core 3-adic equations pass, but v_113(F)=1')


def model_p3():
    """Second grouping model, with all individual 3-adic units correct."""
    k = 110
    primes = primes_below(k)
    anchors = [0,0,0,0,0,0,0,95,0,0,93,0,0,0,0,
               0,0,61,67,0,73,107,0,0,107,0,103,0,109]
    rows = []
    for p,j in zip(primes,anchors):
        r = [vp(abs(i-j),p)%2 if i != j else 0 for i in range(k)]
        r[j] = sum(r)%2
        assert sum(r)%2 == 0
        assert sum(r) <= 2*(((k+p-1)//p)//2)
        rows.append(r)
    bits = [sum(r[i]<<h for h,r in enumerate(rows)) for i in range(k)]
    cores = [prod(p**r[i] for p,r in zip(primes,rows)) for i in range(k)]
    root = prod(p**(sum(r)//2) for p,r in zip(primes,rows))
    assert root == 186412351737365757508203618068201416676673088888302056376303709104183378432000000000
    assert prod(cores) == root**2
    assert all((j-i)%gcd(cores[i],cores[j]) == 0
               for i in range(k) for j in range(i+1,k))
    assert all((factorial(i)*factorial(k-1-i))%cores[i] == 0 for i in range(k))
    counts = Counter(cores)
    assert (len(counts),sum(c//2 for c in counts.values()),
            sum(c*(c-1)//2 for c in counts.values())) == (69,28,128)

    # n=2*3^7,d=1 gives a simultaneous nonzero primitive 3-adic solution:
    # t_i/a_i has even valuation and a unit congruent to 1 modulo 3.
    n,d = 4374,1
    for i,a in enumerate(cores):
        t = n+i*d
        e_t,e_a = vp(t,3),vp(a,3)
        assert (e_t-e_a)%2 == 0
        assert (t//3**e_t)%3 == (a//3**e_a)%3
    # This actual AP is not a square-product witness: 113 occurs once.
    assert n+33*d == 39*113 and vp(n+33*d,113)==1
    assert all((n+i*d)%113 for i in range(k) if i != 33)

    # But no primitive 2-adic fixed-core solution exists.  The three values
    # force n even and d odd, while square terms at 1 and 79 have difference
    # 78*d, not divisible by 8.
    assert (cores[1],cores[2],cores[79]) == (1,2,1)
    for n2 in (0,2,4,6):
        for d2 in (1,3,5,7):
            assert not ((n2+d2)%8 == 1 and (n2+79*d2)%8 == 1)
    print('second k=110 model: 69 cores, 28 disjoint pairs, 128 collision pairs')
    print('  all 110 fixed-core equations have a primitive 3-adic solution')
    print('  fixed-core equations fail at 2 (indices 1,2,79)')
    crt_product_square_realization(primes, anchors, cores)
    return bits


def test_cubic_patterns(bits, expected_primes):
    seeds = [
        ((0,49,62), (7,44,70), (14,40,77), (22,35,84)),
        ((0,34,53), (18,40,55), (25,48,66), (27,50,88)),
        ((0,38,61), (22,40,63), (33,48,70), (35,54,88)),
        ((0,41,88), (8,48,91), (13,56,96), (16,63,104)),
    ]
    assert coefficients(seeds[0][0]) == (111,3038,0)
    assert tuple(coefficients(seeds[0][1])[i] - coefficients(seeds[0][0])[i]
                 for i in range(3)) == (10,840,21560)
    total = 0
    for groups in seeds:
        indices = sum((list(group) for group in groups), [])
        assert len(set(indices)) == 12
        c = list(map(coefficients, groups))
        delta = tuple(c[1][i]-c[0][i] for i in range(3))
        assert all(x >= 0 for x in delta) and any(x > 0 for x in delta)
        assert all(tuple(c[j][i]-c[0][i] for i in range(3)) ==
                   tuple(j*x for x in delta) for j in range(4))
        for a in range(110-max(indices)):
            z = 0
            for i in indices:
                z ^= bits[a+i]
            assert z != 0
            total += 1
    assert total == 76
    mask = [0,49,62,7,44,70,14,40,77,22,35,84]
    z = 0
    for i in mask:
        z ^= bits[i]
    primes = primes_below(110)
    assert [p for h,p in enumerate(primes) if (z>>h)&1] == expected_primes
    print('12-index identity and all 76 primitive cubic translates: PASS')
    print('  shortest seed nonzero class support:', expected_primes)


def test_anchor_templates():
    """Every j at k=66 is covered by a mirror 4-AP or an endpoint 8-group."""
    k = 66
    pairs = ((28,36),(21,48),(18,56),(16,63))
    assert [a*b for a,b in pairs] == [1008]*4
    assert [a+b for a,b in pairs] == [64,69,74,79]
    for j in range(k):
        if 3 <= j <= k-4:
            ix = [j-3, j-1, j+1, j+3]
        elif j < 3:
            ix = [j+x for pair in pairs for x in pair]
        else:
            ix = [j-x for pair in pairs for x in pair]
        assert all(0 <= i < k and i != j for i in ix)
        z = prod(abs(i-j) for i in ix)
        assert isqrt(z)**2 == z
    print('common-anchor squareclass obstruction: all 66 anchor positions checked')


def determinant_mod(matrix, p):
    a = [row[:] for row in matrix]
    determinant = 1
    for col in range(len(a)):
        pivot = next((r for r in range(col, len(a)) if a[r][col] % p), None)
        if pivot is None:
            return 0
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            determinant = -determinant
        u = a[col][col] % p
        determinant = determinant*u % p
        inverse = pow(u, -1, p)
        for row in range(col+1, len(a)):
            scale = a[row][col]*inverse % p
            for j in range(col+1, len(a)):
                a[row][j] = (a[row][j]-scale*a[col][j]) % p
    return determinant % p


def multiply_linear_repeated(factors, p, exponent):
    """Return prod (a+b X)^exponent in F_p[X], by exact convolution."""
    f = [1]
    for a,b in factors:
        for _ in range(exponent):
            f.append(0)
            for j in range(len(f)-1, 0, -1):
                f[j] = (a*f[j]+b*f[j-1]) % p
            f[0] = a*f[0] % p
    return f


def curve_points(f, p):
    # Both curves used here have even degree and leading coefficient 1,
    # hence two rational points at infinity.
    total = 2
    for x in range(p):
        y = f(x) % p
        if y == 0:
            total += 1
        elif pow(y,(p-1)//2,p) == 1:
            total += 2
    return total


def test_frobenius_obstruction():
    p, k, g = 113, 110, 54
    assert p in primes_below(p+1) and p > k-1 and (k-2)//2 == g
    ec = curve_points(lambda x: x*(x+1)*(x+2)*(x+3), p)
    assert ec == 96
    trace = p+1-ec
    assert trace == 18
    ncurve = curve_points(lambda x: prod(x+i for i in range(k)), p)
    assert ncurve == 118
    # The alternative odd-degree model is obtained by X -> 1/X and
    # Y -> Y*X^55.  Both computations yield the same characteristic data.
    for factors, degree in [([(i,1) for i in range(k)], 6160),
                             ([(1,i) for i in range(1,k)], 6104)]:
        c = multiply_linear_repeated(factors, p, (p-1)//2)
        assert len(c)-1 == degree
        H = [[c[p*i-j] for j in range(1,g+1)] for i in range(1,g+1)]
        assert sum(H[i][i] for i in range(g)) % p == (p+1-ncurve) % p == 109
        M = [[(H[i][j]-(trace if i == j else 0)) % p
              for j in range(g)] for i in range(g)]
        assert determinant_mod(M,p) == 98
    print('Frobenius certificate at p=113: #E=96, a_p=18, #C=118')
    print('  det(Cartier_C - 18 I) = 98 mod 113 in both coordinate models')
    print('  hence no E quotient and no one-shot full-product four-grouping')


if __name__ == '__main__':
    _, _, bits, _ = model()
    test_cubic_patterns(bits, [3,11,23,37,59])
    bits3 = model_p3()
    test_cubic_patterns(bits3, [2,7,19,29,59,61,67,71,73,83,89,101,103,107,109])
    test_anchor_templates()
    test_frobenius_obstruction()
    print('all finite checks passed (not an unrestricted proof)')
