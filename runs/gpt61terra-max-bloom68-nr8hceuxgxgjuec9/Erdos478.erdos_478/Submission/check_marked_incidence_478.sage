# Exact finite checks for the incidence section of MarkedRootSum478.md.
# The checks are not a proof of the characteristic-uniform or asymptotic claims.
from collections import defaultdict
from sage.all import *


def order_at(poly, a):
    """Order of vanishing of a nonzero univariate polynomial at a."""
    x = poly.parent().gen()
    j = 0
    while poly(a) == 0:
        poly, rem = poly.quo_rem(x - a)
        assert rem == 0
        j += 1
    return j


def check_rational_obstruction():
    total = 0
    examples_with_critical_roots = []
    for p in prime_range(3, 105):
        Fp = GF(p)
        R = PolynomialRing(Fp, 'x')
        x = R.gen()
        K = R.fraction_field()
        for h in range(1, min(8, p)):
            for r in range(1, min(8, p-h)):
                F = prod(x+j for j in range(1, h+1))
                G = prod(x+j for j in range(h+1, h+r+1))
                L = -K(F.derivative())/F
                M = K(G.derivative())/G
                Q = M/L-1
                D = -Q.derivative()/(Q*M)
                assert D.derivative() != 0 or not D.is_constant()
                for j in range(1, h+1):
                    a = Fp(-j)
                    k = order_at(G.derivative(), a)
                    assert D(a) == Fp(-(k+1)), (p, h, r, a, D(a), k)
                    if k:
                        examples_with_critical_roots.append((p, h, r, 'F', j, k))
                for j in range(1, r+1):
                    a = Fp(-h-j)
                    k = order_at(F.derivative(), a)
                    assert D(a) == Fp(k+1), (p, h, r, a, D(a), k)
                    if k:
                        examples_with_critical_roots.append((p, h, r, 'G', j, k))
                assert D(Fp(-1)) != D(Fp(-h-1))
                total += 1
    return total, examples_with_critical_roots[:8]


def elimination_curve(p, h, r, b, c):
    """An F_p polynomial defining the image of G(s)=(b/c)G(t)."""
    Fp = GF(p)
    R = PolynomialRing(Fp, names=('u', 'v', 't', 's'), order='degrevlex')
    u, v, t, s = R.gens()
    F = lambda z: prod(z+j for j in range(1, h+1))
    G = lambda z: prod(z+j for j in range(h+1, h+r+1))
    A = F(t)-Fp(b)*u
    B = F(s)-Fp(c)*v
    C = Fp(b)*G(t)-Fp(c)*G(s)
    result = A.resultant(B.resultant(C, s), t)
    R2 = PolynomialRing(Fp, names=('u', 'v'), order='degrevlex')
    coeff = {}
    for exponent, value in result.dict().items():
        assert exponent[2] == 0 and exponent[3] == 0
        coeff[(exponent[0], exponent[1])] = value
    return R2(coeff)


def check_component_bound():
    records = []
    for p, h, r in [(7,1,1), (7,1,2), (7,2,1), (7,2,2),
                    (11,1,1), (11,1,2), (11,2,1), (11,2,2),
                    (11,1,3), (11,3,1), (11,2,3)]:
        appearances = defaultdict(set)
        for b in range(1, p):
            for c in range(1, p):
                if b == c:
                    continue
                poly = elimination_curve(p, h, r, b, c)
                assert poly != 0
                irreducibles = []
                for fac, _mult in poly.factor():
                    normalized = fac/fac.lc()
                    irreducibles.append(normalized)
                    appearances[normalized].add((b, c))
                assert sum(fac.total_degree() for fac in irreducibles) <= h*r
        maximum = max(map(len, appearances.values()), default=0)
        assert maximum <= h+r, (p, h, r, maximum)
        records.append((p, h, r, len(appearances), maximum))
    return records


def check_inverted_curve():
    records = []
    for p, h, r in [(7,1,1), (7,1,2), (7,2,1), (7,2,2),
                    (7,3,3), (11,1,3), (11,3,1), (11,2,3),
                    (11,4,4), (17,3,2), (31,2,3)]:
        # The (7,3,3) and (11,4,4) cases also have hr > p.
        Fp = GF(p)
        R = PolynomialRing(Fp, names=('u', 'v', 't'), order='degrevlex')
        u, v, t = R.gens()
        F = prod(t+j for j in range(1, h+1))
        G = prod(t+j for j in range(h+1, h+r+1))
        poly = (u*F^r-1).resultant(v*G^h-1, t)
        k = h*r
        factors = list(poly.factor())
        assert len(factors) == 1 and factors[0][1] == 1
        assert poly.total_degree() == 2*k
        assert poly.degree(u) == k and poly.degree(v) == k
        terms = poly.dict()
        order = min(e[0]+e[1] for e in terms)
        assert order == k
        tangent = sum(coef*u^e[0]*v^e[1] for e, coef in terms.items()
                      if e[0]+e[1] == order)
        ratio, rem = tangent.quo_rem((u-v)^k)
        assert rem == 0 and ratio.is_constant() and ratio != 0
        records.append((p, h, r, poly.total_degree(), order))
    return records


def check_subgroup_counts():
    cases = 0
    for p in prime_range(3, 101):
        Fp = GF(p)
        primitive = Fp.multiplicative_generator()
        for size in divisors(p-1):
            if 2*size > p^(3/4):
                continue
            group = {primitive^(j*(p-1)//size) for j in range(size)}
            for h in range(1, min(p,5)):
                for r in range(1, min(p-h,5)):
                    good = 0
                    for x in Fp:
                        f = prod(x+j for j in range(1,h+1))
                        g = prod(x+j for j in range(h+1,h+r+1))
                        good += f in group and g in group
                    assert good <= 100*(h*r)^5*RR(size)^(2/3)
                    cases += 1
    return cases


count, crit = check_rational_obstruction()
print('finite-characteristic nonconstant-invariant checks:', count)
print('sample critical-root cases:', crit)
print('component tests (p,h,r,number,max multiplicity):')
for record in check_component_bound():
    print(' ', record)
print('inverse-power curve (p,h,r,total degree,tangent degree):')
for record in check_inverted_curve():
    print(' ', record)
print('subgroup root-count tests:', check_subgroup_counts())
print('All exact checks passed; they do not prove a uniform incidence estimate.')
