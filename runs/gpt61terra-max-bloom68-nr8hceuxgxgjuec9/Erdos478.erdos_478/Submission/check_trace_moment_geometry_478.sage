# Independent finite checks for the curve-component lemmas.  Asymptotic
# statements and the Burnside/ramification argument are proved in the note.
from sage.all import *

# Symbolic verification of the universal coefficient identity in (65).
R = PolynomialRing(QQ, 'L')
L = R.gen()
m = (L - 1) / 2
A = -m * (m + 1) * (2 * m + 1) / 6
sum4 = m * (m + 1) * (2 * m + 1) * (3 * m ** 2 + 3 * m - 1) / 30
B = (A ** 2 - sum4) / 2
assert A == -L * (L ** 2 - 1) / 24
assert 2 * L * B - (L - 3) * A ** 2 == (
    -L ** 2 * (L - 3) * (L - 1) * (L + 1) * (L + 3) / 960
)


def gap_poly(z, d):
    return prod(z + j for j in range(1, d + 1))


def check_prime_gap(p, d):
    # If an F_p-irreducible degree-(d-1) polynomial becomes reducible over
    # the algebraic closure, its Frobenius orbit of geometric factors has
    # length at most d-1.  Thus testing every extension of these degrees is
    # a complete absolute-irreducibility test for this finite example.
    for k in range(1, max(2, d)):
        A = PolynomialRing(GF(p ** k, 'z'), names=('x', 'y'))
        x, y = A.gens()
        H = (gap_poly(x, d) - gap_poly(y, d)) // (x - y)
        factors = H.factor()
        assert len(factors) == 1 and factors[0][1] == 1, (p, d, k, factors)


def check_coprime_pair(p, d, e):
    # Same finite-field certification for degree max(d,e).
    for k in range(1, max(d, e) + 1):
        A = PolynomialRing(GF(p ** k, 'z'), names=('x', 'y'))
        x, y = A.gens()
        F = gap_poly(x, d) - gap_poly(y, e)
        factors = F.factor()
        assert len(factors) == 1 and factors[0][1] == 1, (p, d, e, k, factors)


def check_component_cap(p, d, e, k):
    A = PolynomialRing(GF(p ** k, 'z'), names=('x', 'y'))
    x, y = A.gens()
    factors = (gap_poly(x, d) - gap_poly(y, e)).factor()
    assert all(exponent == 1 for _, exponent in factors)
    assert len(factors) <= gcd(d, e), (p, d, e, k, factors)


nprime = 0
for d in (2, 3, 5, 7, 11):
    eligible = list(prime_range(max(5, d + 1), 45))[:7]
    if d == 5:
        eligible = sorted(set(eligible + [29]))
    for p in eligible:
        check_prime_gap(int(p), int(d))
        nprime += 1

ncoprime = 0
for p in (11, 17, 29):
    for d in range(1, 7):
        for e in range(d + 1, 7):
            if gcd(d, e) == 1:
                check_coprime_pair(p, d, e)
                ncoprime += 1

ncap = 0
for p in (11, 17, 29):
    for d in range(1, 7):
        for e in range(1, 7):
            for k in (1, 2, 3):
                check_component_cap(p, d, e, k)
                ncap += 1

A = PolynomialRing(GF(29), 'x')
x = A.gen()
f = prod(x + j for j in range(-2, 3))
assert f.derivative() == 5 * (x ** 2 - 16) ** 2
check_prime_gap(29, 5)  # geometrically irreducible despite non-Morse derivative

print('verified the universal rational coefficient identity in (65)')
print('certified finite prime-gap quotient examples:', nprime)
print('certified finite coprime-degree curve examples:', ncoprime)
print('finite component-cap/extension checks:', ncap)
print('p=29, d=5: derivative is 5(x^2-16)^2; quotient is absolutely irreducible')
print('These examples do not replace the general proofs.')
