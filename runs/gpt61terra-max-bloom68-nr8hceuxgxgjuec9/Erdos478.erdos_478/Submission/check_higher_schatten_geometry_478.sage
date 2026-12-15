# Finite geometry checks for HigherSchattenFactorial478.md.
# The valuation, point-count and component arguments in the report are the
# proofs; these examples are only independent error checks.
from sage.all import *


def P(x, d):
    return prod(x + j for j in range(1, d + 1))


def no_factorization_over_tested_extensions(p, left, right):
    # If an F_p-irreducible plane polynomial splits geometrically, Frobenius
    # permutes its geometric irreducible factors transitively.  Their number
    # r is at most the total degree D, and they are defined over F_(p^r).
    D = max(sum(left), sum(right))
    for k in range(1, D + 1):
        K = GF(p ** k, 'z')
        R = PolynomialRing(K, names=('x', 'y'))
        x, y = R.gens()
        f = prod(P(x, d) for d in left) - prod(P(y, e) for e in right)
        fac = f.factor()
        assert len(fac) == 1 and fac[0][1] == 1, (p, left, right, k, fac)


pairs = [((1, 1, 1), (1, 1, 2)),
         ((1, 1, 2), (1, 2, 2)),
         ((1, 2, 2), (1, 2, 3))]
count_irred = 0
for p in (5, 7, 11):
    for a, b in pairs:
        assert gcd(sum(a), sum(b)) == 1
        no_factorization_over_tested_extensions(p, a, b)
        count_irred += 1

# An explicit family with two forced components after aligning centres.
for p in (13, 29, 101):
    R = PolynomialRing(GF(p), names=('x', 'y'))
    x, y = R.gens()
    d = (2, 4, 6)
    D = max(d)
    Qx = prod(P(x + (D - e) // 2, e) for e in d)
    Qy = prod(P(y + (D - e) // 2, e) for e in d)
    divisor = (x - y) * (x + y + D + 1)
    f = Qx - Qy
    assert f == divisor * (f // divisor)

# The adjacent-degree curve is irreducible despite d singular nodes.
for p, d in ((5, 2), (7, 3), (11, 3)):
    for k in (1, 2, 3):
        R = PolynomialRing(GF(p ** k, 'z'), names=('x', 'y'))
        x, y = R.gens()
        f = y ** 2 - P(x, d) * P(x, d + 1)
        fac = f.factor()
        assert len(fac) == 1 and fac[0][1] == 1, (p, d, k, fac)
        # The indicated nodes lie at x=-j,y=0.
        for j in range(1, d + 1):
            assert f(x=-j, y=0) == 0
            assert f.derivative(x)(x=-j, y=0) == 0
            assert f.derivative(y)(x=-j, y=0) == 0

# A six-variable product hypersurface.  A few extension checks supplement,
# but do not replace, the general simple-pole irreducibility proof.
for p in (5, 7):
    for k in (1, 2, 3):
        R = PolynomialRing(GF(p ** k, 'z'),
                           names=('x1', 'x2', 'x3', 'y1', 'y2', 'y3'))
        x1, x2, x3, y1, y2, y3 = R.gens()
        f = P(x1, 2) * P(x2, 2) * P(x3, 1) - P(y1, 2) * P(y2, 1) * P(y3, 1)
        fac = f.factor()
        assert len(fac) == 1 and fac[0][1] == 1, (p, k, fac)

print('certified', count_irred, 'coprime-total plane curves through all relevant extension degrees')
print('verified three reflected-product factorizations')
print('checked adjacent-degree singular irreducible curves and six-variable examples over extensions')
print('Finite checks do not replace the general proofs.')
