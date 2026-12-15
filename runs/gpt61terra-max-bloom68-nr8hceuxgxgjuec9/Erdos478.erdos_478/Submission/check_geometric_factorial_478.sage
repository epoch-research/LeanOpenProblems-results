# Independent Sage finite cross-checks for GeometricFactorialNew478.md.
# sage Submission/check_geometric_factorial_478.sage
# These computations do not prove the asymptotic claims.

R7.<x> = PolynomialRing(GF(7))
A = x^7 - x
G3 = x^3 + 3*x^2 + 6*x + 6
H3 = x^3 + 2*x^2 + 2*x + 6
G4 = x^3 + x^2 + x + 2
H4 = x^3 + 3*x + 5
G5 = x^3 + 4*x^2 + 1
H5 = x^3 + 4*x + 1
G2 = x^3 + 3*x^2 + 4
H2 = x^3 + 6*x^2 + 2*x + 3
for d, G, H, expect in [
        (2677, G3, H3, G3), (2909, G4, H4, G4),
        (3841, G5, H5, G5), (20599, G5, H5, G5), (12917, G2, H2, G2),
        (5702, G4, H4, G4*H4), (9194, G3, H3, G3*H3)]:
    k, r = divmod(d, 7)
    B = prod(x+i for i in range(1, r+1))
    F = A^k*B - 1
    assert gcd(F, F.derivative()).monic() == expect.monic()
    print('direct mod-7 gcd: degree d =', d, 'gcd degree', expect.degree())

R.<t> = PolynomialRing(QQ)
S.<X> = PolynomialRing(R)
for d in range(3, 13):
    if d % 2:
        P = prod(X+i for i in range(1, d+1))
        D = (P-t).resultant(P.derivative())
        assert gcd(D, D.derivative()).degree() == 0
    else:
        m = d//2
        Q = prod(X-(2*i-1)^2 for i in range(1, m+1))
        D = (Q-t).resultant(Q.derivative())
        assert gcd(D, D.derivative()).degree() == 0
        assert D(Q(0)) != 0
    print('characteristic-0 critical-value certificate d =', d, 'passed')

Biv.<u,v> = PolynomialRing(QQ, 2)
for d in range(3, 11):
    C = prod(u+i for i in range(1, d+1))-prod(v+i for i in range(1, d+1))
    fac = list(C.factor())
    assert all(e == 1 for f,e in fac)
    degrees = sorted(f.total_degree() for f,e in fac)
    want = sorted([1, d-1] if d % 2 else [1, 1, d-2])
    assert degrees == want
    print('generic pair-fiber factor degrees d =', d, ':', degrees)

QQx.<X> = PolynomialRing(QQ)
for d, expected_order in [(6, 24), (10, 3840)]:
    F = prod(X+i for i in range(1, d+1))-1
    assert F.galois_group(pari_group=True).order() == expected_order
    print('PARI actual Galois order d =', d, ':', expected_order)

# The wreath derived subgroup is perfect for pair degree at least five.
for m in [5, 7]:
    gens = [[(2*i+1, 2*i+2)] for i in range(m)]
    for i in range(m-1):
        gens.append([(2*i+1, 2*(i+1)+1), (2*i+2, 2*(i+1)+2)])
    group = PermutationGroup(gens)
    ds = group.derived_series()
    assert len(ds) == 2 and ds[1].order() == 2^(m-1)*factorial(m)//2
    print('perfect wreath derived group m =', m, 'order', ds[1].order())

for m in [3, 5, 7, 11, 13, 17, 19, 23, 31, 37]:
    r = Integers(m)(2).multiplicative_order()
    K.<z> = GF(2^r)
    zeta = K.multiplicative_generator()^((2^r-1)//m)
    assert zeta != 1 and zeta^m == 1
    bits = []
    for i in range(m):
        y = zeta^i
        tr = sum(y^(2^j) for j in range(r))
        assert tr in [K(0), K(1)]
        bits.append(ZZ(tr))
    assert 0 < sum(bits) < m and sum(bits) % 2 == 0
    print('2-adic Frobenius trace vector m =', m, 'weight', sum(bits))

for p, degrees in [(1009, range(3, 9)), (10007, range(3, 9))]:
    K = GF(p)
    for d in degrees:
        counts = [0]*p
        for a in range(p):
            y = K(1)
            for i in range(1, d+1):
                y *= K(a+i)
            counts[ZZ(y)] += 1
        moment = sum(c*(c-1)//2 for c in counts[1:])/(p-1)
        print('finite target average p =', p, 'd =', d, 'binomial moment =', RR(moment))
print('ALL SAGE FINITE CHECKS PASSED (not an asymptotic proof).')
