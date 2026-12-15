#!/opt/sage/bin/python
"""Exact finite-field checks for GeneratingFunctionsNew478.md.

Run: PATH=/opt/sage/bin:$PATH /opt/sage/bin/python \
     Submission/check_generating_functions_new478_sage.py
Finite checks are not proofs of asymptotic claims.
"""
from sage.all import GF, PolynomialRing, matrix, vector, identity_matrix, prod, primes


def check_prime(p):
    K = GF(p)
    q, m = p - 1, (p - 1) // 2
    R = PolynomialRing(K, 'z'); z = R.gen()
    facts = [K(1)]
    for n in range(1, p):
        facts.append(facts[-1] * K(n))
    F = sum((facts[n] * z**n for n in range(p)), R(0))
    assert facts[-1] == -K(1)
    assert z**2 * F.derivative() + (z - 1) * F + 1 == 0
    E = sum((facts[n]**-1 * z**n for n in range(p)), R(0))
    reversed_E = -sum(((-K(1))**n / facts[n] * z**(q-n) for n in range(p)), R(0))
    assert F == reversed_E
    assert E.derivative() == E + z**q
    assert E.discriminant() == (-K(1))**m
    assert F.gcd(F.derivative()).degree() == 0
    assert F.derivative().gcd(F.derivative(2)).degree() == 0
    assert F.discriminant() == (-K(1))**m

    # The special value F(z)=1 corresponds to rational critical points of E.
    J = sum((facts[n] * z**(n-1) for n in range(1, p)), R(0))
    ED = E.derivative()
    reversed_ED = -sum((ED[n] * (-K(1))**n * z**(q-1-n) for n in range(q)), R(0))
    assert z * J == F - 1 and J == reversed_ED
    assert J.gcd(J.derivative()).degree() == 0
    assert J.discriminant() == (-K(1))**(m-1)
    assert len(J.factor()) % 2 == 1
    H = ED.gcd(z**q - 1)
    assert H == (E + 1).gcd(z**q - 1)
    assert (E + 1) % H**2 == 0 and H.degree() <= m
    assert sum(int(F(a) == 1) for a in K) == 1 + H.degree()
    if p == 11:
        assert ED(K(4)) == ED(K(10)) == 0
        assert E(K(4)) == E(K(10)) == -1

    # Hypergeometric equations for coefficient power sums (small k).
    def Bk(P, k):
        for _ in range(k):
            P = z * P.derivative() + P
        return z * P
    for k in range(1, min(q, 6) + 1):
        Fk = sum((facts[n]**k * z**n for n in range(p)), R(0))
        assert Fk - Bk(Fk, k) == 1
        assert Fk(1) - 1 == sum((a**k for a in facts[1:]), K(0))
        if p <= 31:
            term, Neumann = R(1), R(0)
            for _ in range(p):
                Neumann += term
                term = Bk(term, k)
            assert term == 0 and Neumann == Fk

    QT = PolynomialRing(K, 't'); t = QT.gen()
    occupancy = prod((t - a for a in facts[1:]), QT(1))
    assert occupancy.gcd(t**q - 1).degree() == len(set(facts[1:]))
    power_sums = [None] + [sum((a**k for a in facts[1:]), K(0))
                           for k in range(1, min(q, 10) + 1)]
    for j in range(1, min(q, 10) + 1):
        assert K(j) * occupancy[q-j] == -sum(
            (occupancy[q-j+k] * power_sums[k] for k in range(1, j+1)), K(0))

    der = [K(1), K(0)]
    for n in range(2, p):
        der.append(K(n) * der[-1] + (-K(1))**n)
    D = sum((der[n] * z**n for n in range(p)), R(0))
    assert D == sum((facts[n] * z**n * (1 + z)**(q-n) for n in range(p)), R(0))
    assert z**2 * D.derivative() + (z - 1) * D + (1 + z)**q == 0
    W = sum((der[n] * z**(n-2) for n in range(2, p)), R(0)) - z**(p-2)
    assert z**2 * W == D - 1 - z**p
    assert z**2 * W.derivative() + (3*z - 1) * W + (1 + z)**q == 0
    assert W.degree() == p - 2 and W[0] == 1 and W(-1) == -1
    assert W.gcd(W.derivative()).degree() == 0
    assert W.discriminant() == (-K(1))**(m-1)
    # Frobenius sign of the factorization of F and W.
    f_count, w_count = len(F.factor()), len(W.factor())
    assert F.discriminant().is_square() == (m % 2 == 0)
    assert W.discriminant().is_square()
    assert f_count % 2 == m % 2
    assert w_count % 2 == 1

    if p <= 31:
        T = PolynomialRing(K, 't'); t = T.gen()
        TZ = PolynomialRing(T, 'Z'); Z = TZ.gen()
        Ft = sum((T(facts[n]) * Z**n for n in range(p)), TZ(0))
        disc = (Ft - t).discriminant()
        expected = (-K(1))**(m+1) * (sum((T(der[n]) * (t-1)**(n-2) for n in range(2,p)), T(0)) - (t-1)**(p-2))
        assert disc == expected
        assert disc.gcd(disc.derivative()).degree() == 0
        assert disc.discriminant() == (-K(1))**(m-1)

    # Cyclic representative of F and its weighted shift B.
    if p <= 101:
        I = identity_matrix(K, q)
        BB = matrix(K, q, q)
        for n in range(q):
            BB[(n+1) % q, n] = K(n+1)
        assert BB**q == -I and BB**p == -BB
        xx = BB.charpoly().parent().gen()
        assert BB.charpoly() == xx**q + 1
        h = vector(K, [0] + facts[1:q])
        rhs = vector(K, [1,1] + [0]*(q-2))
        assert (I - BB) * h == rhs
        assert (I - BB).inverse() == sum((BB**j for j in range(q)), matrix(K,q,q)) / K(2)
        assert [sum((facts[n] * K(a)**n for n in range(p)), K(0)) for a in K if a] == [sum((h[n] * K(a)**n for n in range(q)), K(0)) for a in K if a]

    # Circulant spectrum, occupancy polynomial, and Krylov rank.
    if p <= 71:
        g = K.multiplicative_generator()
        powers = [g**i for i in range(q)]
        C = matrix(K, q, q, lambda i,j: F(powers[(i-j) % q])-1)
        eigs = [facts[q]] + facts[1:q]
        for k in range(q):
            v = vector(K, [g**(i*k) for i in range(q)])
            assert C*v == -eigs[k]*v
        T = C.charpoly().parent(); t = T.gen()
        assert C.charpoly() == prod((t + a for a in eigs), T(1))
        v = vector(K, [1] + [0]*(q-1)); cols = []
        for _ in range(q):
            cols.append(v)
            v = C*v
        krylov = matrix(K, cols).transpose()
        support = len(set(facts[1:]))
        assert krylov.rank() == support
        assert C.minimal_polynomial().degree() == support
        for j in range(1, min(q, 5) + 1):
            Sj = sum((a**j for a in facts[1:]), K(0))
            assert (C**j).trace() == (-K(1))**j * Sj
        if p <= 23:
            for a in K:
                if a:
                    assert q - (C + a*identity_matrix(K,q)).rank() == sum(int(x == a) for x in eigs)

    # Full monodromy cannot control coefficient-value sets: exact dilations.
    if p >= 5 and p <= 101:
        G1 = (z-1)**q - 2*z**q
        g = K.multiplicative_generator()
        for a in K:
            if not a:
                continue
            Ga = (z-a)**q - 2*z**q
            assert Ga == G1(z/a)
            order = int(a.multiplicative_order())
            coeff_support = len(set(Ga.list()))
            assert coeff_support == order + int(order % 2 == 1)
            if a == 1:
                assert coeff_support == 2
            if a == g:
                assert coeff_support == q
                assert all(c != 0 for c in Ga.list())
                assert sorted(int(Ga(b)) for b in K) == sorted(int(G1(b)) for b in K)
        if p <= 31:
            T = PolynomialRing(K, 't'); t = T.gen()
            TZ = PolynomialRing(T, 'Z'); Z = TZ.gen()
            Gt = (Z-1)**q - 2*Z**q
            branch = (Gt-t).discriminant()
            assert branch.gcd(branch.derivative()).degree() == 0
            Ggt = (Z-T(g))**q-2*Z**q
            assert (Ggt-t).discriminant() == branch

    if p <= 31:
        # p-curvature operator and the explicit solution L^(p-1)(1).
        def L(P):
            return z**2*P.derivative() + (z-1)*P
        h = R(1)
        for _ in range(p-1):
            h = L(h)
        assert h == F and L(h) == -1
        Fr = R.fraction_field(); zz = Fr(z)
        a = (zz-1)/zz**2
        derivative = a
        for _ in range(p-1):
            derivative = derivative.derivative()
        assert a**p + derivative == -zz**(-2*p)
        # A nonreduced simple differential ring K[Y]/((Y-1)^p).
        S = PolynomialRing(Fr, 'Y'); Y = S.gen()
        modulus = Y**p - 1
        def deriv_poly(P):
            P = P % modulus
            return S([P[j].derivative() - j*a*P[j] for j in range(p)]) % modulus
        for j in range(p):
            v = Y**j
            for _ in range(p):
                v = deriv_poly(v)
            assert v == (j*zz**(-2*p)*Y**j) % modulus
        assert (Y-1)**p % modulus == 0 and (Y-1) % modulus != 0
    return F.degree(), len(set(facts[1:])), f_count, w_count


def main():
    count = 0
    for p in primes(3, 200):
        degree, support, nf, nw = check_prime(int(p))
        count += 1
        if p <= 31 or p in [101, 199]:
            print(f'p={p:3} deg(F)={degree:3} coeff-support={support:3} irreducible-factors(F)={nf:2} irreducible-factors(W)={nw:2}')
    print(f'OK: exact algebraic checks for {count} odd primes below 200; larger matrix/resultant checks restricted as stated in source.')

if __name__ == '__main__':
    main()
