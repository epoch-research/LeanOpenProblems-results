#!/opt/sage/bin/python
"""Independent exact Sage checks of the occupancy-polynomial identities.

Run with PATH=/opt/sage/bin:$PATH /opt/sage/bin/python
Submission/check_occupancy_polynomial_478_sage.py
"""
from collections import Counter
from sage.all import GF, ZZ, PolynomialRing, matrix, prod, primes
from check_occupancy_polynomial_478 import factorials, synthetic_reflected_pair


def dickson_and_second(R, upto):
    u = R.gen()
    D = [R(2), u]
    P = [R(1), u]
    for _ in range(1, max(1, upto)):
        D.append(u * D[-1] - D[-2])
        P.append(u * P[-1] - P[-2])
    return D, P


def compress_even(S, p):
    K = GF(p)
    q, m = p - 1, (p - 1) // 2
    U = PolynomialRing(K, 'u')
    u = U.gen()
    D, P = dickson_and_second(U, m)
    F = U(1) - sum((S[2 * j] * D[j] for j in range(1, (m - 1) // 2 + 1)), U(0))
    if m % 2 == 0:
        F -= S[m] * D[m // 2] / K(2)
        Kpoly = P[m // 2 - 1]
        fixed = u**2 - 4
    else:
        s = (m - 1) // 2
        Kpoly = P[s] + (P[s - 1] if s else 0)
        fixed = u - 2
    assert D[m] - 2 == fixed * Kpoly**2
    assert Kpoly.is_squarefree()
    return U, F, Kpoly


def check_one_prime(p):
    K = GF(p)
    q, m = p - 1, (p - 1) // 2
    f_int = factorials(p)
    f = [K(a) for a in f_int]
    counts = Counter(f_int[1:])
    A = len(counts)
    assert all(1 <= r < p for r in counts.values())

    R = PolynomialRing(K, 't')
    t = R.gen()
    Q = prod((t - f[n] for n in range(1, q + 1)), R(1))
    field_poly = t**q - 1
    S = [sum((a**j for a in f[1:]), K(0)) for j in range(q)]
    H = sum((S[j] * t**(q - 1 - j) for j in range(q)), R(0))
    assert field_poly * Q.derivative() == H * Q
    D = Q // Q.gcd(Q.derivative())
    assert D == Q.gcd(field_poly) and D.degree() == A
    assert q - H.gcd(field_poly).degree() == A
    Rocc = (-t * H) % field_poly
    for a in range(1, p):
        assert Rocc(K(a)) == K(counts[a])

    # Exact ordered first-hit transfer and its coefficient recurrence.
    mask = R(1)
    kills_one = 1 + sum((t**j for j in range(q)), R(0))
    hits = 0
    for n in range(1, q + 1):
        coeff = [mask[j] for j in range(q)]
        hit = mask(K(n))
        assert hit in (K(0), K(1))
        assert int(hit) == int(f_int[n] not in set(f_int[1:n]))
        new_mask = (kills_one * mask(K(n) * t)) % field_poly
        for j in range(q):
            assert new_mask[j] == K(n)**j * coeff[j] + hit
        hits += int(hit)
        mask = new_mask
    assert hits == A and mask == Q(-t)**q % field_poly
    assert mask**2 % field_poly == mask

    # Hankel rank and its nonsingular largest principal minor.
    hankel = matrix(K, q, q, lambda i, j: S[(i + j) % q])
    assert hankel.rank() == A
    minor = hankel[:A, :A].det()
    assert minor == prod((K(r) for r in counts.values()), K(1)) * D.discriminant()

    # Product/reciprocity identity for Q(t)Q(-t).
    eps = K(-1)**(m + 1)
    product = prod(f[1:], K(1))
    assert product == K(-1)**(m * (m + 1) // 2) * f[m]
    assert product**2 == eps
    Sq = PolynomialRing(K, 'X')
    X = Sq.gen()
    Bs = prod((X - a**2 for a in f[1:]), Sq(1))
    rhs = (X - 1) * (X - eps)
    for n in range(1, m):
        h = f[n]**2 + f[n]**(-2)
        rhs *= X**2 - h * X + 1
    assert Bs == rhs
    assert list(reversed(Bs.list())) == list((eps * Bs).list())
    assert Q * Q(-t) == Bs(t**2)
    quadratic_factor = t - f[m]
    for n in range(m):
        if n % 2:
            quadratic_factor *= t**2 - (f[n] + f[n]**(-1)) * t + 1
        else:
            quadratic_factor *= t**2 - (f[n] - f[n]**(-1)) * t - 1
    assert quadratic_factor == (t - 1) * Q

    # Explicit quarter-degree even polynomial and half-degree sign polynomial.
    assert all(S[(q - 2 * j) % q] == S[2 * j] for j in range(1, m))
    U, F, Kpoly = compress_even(S, p)
    d = int(Kpoly.gcd(F).degree())
    Xring = PolynomialRing(K, 'x')
    x = Xring.gen()
    Xquot = Xring.quotient(x**m - 1, 'xx')
    xx = Xquot.gen()
    G = -sum((S[q - 2 * j - 1] * xx**j for j in range(m)), Xquot(0))
    F_eval = sum((K(c) * (xx + xx**(-1))**j for j, c in enumerate(F)), Xquot(0))
    P_eval = F_eval**2 - xx * G**2
    g = int((x**m - 1).gcd(P_eval.lift()).degree())
    assert A == q - 2 * d - g
    both_missing = sum(a not in counts and p - a not in counts for a in range(1, p))
    both_occupied = sum(a in counts and p - a in counts for a in range(1, p))
    assert both_missing == 4 * d and both_occupied == 2 * (m - g)
    assert F(K(2)) != 0 and (p % 4 != 1 or F(K(-2)) != 0)
    for a in range(1, p):
        aa = K(a)
        assert F(aa**2 + aa**(-2)) == K(counts[a] + counts[p - a]) / K(2)

    # Frobenius projectors in the two split quotient algebras.
    if Kpoly.degree() > 0:
        u = U.gen()
        Uquot = U.quotient(Kpoly, 'uu')
        projected = Uquot(F)**q
        assert projected**2 == projected
        actual_trace = sum((projected.lift()(z) for z, _ in Kpoly.roots()), K(0))
        assert actual_trace == K(Kpoly.degree() - d)
    projected = P_eval**q
    assert projected**2 == projected
    square_roots = [K(a)**2 for a in range(1, p)]
    square_roots = set(square_roots)
    actual_trace = sum((projected.lift()(z) for z in square_roots), K(0))
    assert actual_trace == K(m - g)

    # Parity-trace factorization and the conic resultant, with u=0 correction.
    U = PolynomialRing(K, 'u')
    u = U.gen()
    B = prod((u - (f[n] - f[n]**(-1)) for n in range(0, m + 1, 2)), U(1))
    C = prod((u - (f[n] + f[n]**(-1)) for n in range(1, m + 1, 2)), U(1))
    B0, C0 = B // B.gcd(B.derivative()), C // C.gcd(C.derivative())
    beta, gamma = B0.degree(), C0.degree()
    even_set = {f_int[n] for n in range(0, q + 1, 2)}
    odd_set = {f_int[n] for n in range(1, q + 1, 2)}
    eps_even = B0.gcd(u**2 + 4).degree()
    eps_odd = C0.gcd(u**2 - 4).degree()
    assert len(even_set) == 2 * beta - eps_even
    assert len(odd_set) == 2 * gamma - eps_odd
    V = PolynomialRing(U, 'v')
    v = V.gen()
    Cres = V([U(c) for c in C0.list()])
    resultant = U(Cres.resultant(v**2 - u**2 - 4))
    h = B0.gcd(resultant).degree() + B0.gcd(resultant).gcd(resultant.derivative()).degree()
    h -= int(C0(K(-2)) != 0)
    assert h == len(even_set & odd_set)
    assert A == 2 * beta + 2 * gamma - eps_even - eps_odd - h

    if p <= 43:
        # Resultant and collision-Gram determinant both have degree exactly A.
        Z = PolynomialRing(K, 'z')
        z = Z.gen()
        expected = prod((1 + K(r) * z for r in counts.values()), Z(1))
        T = PolynomialRing(Z, 'T')
        Tgen = T.gen()
        Ht = sum((Z(S[j]) * Tgen**(q - 1 - j) for j in range(q)), T(0))
        actual = (Tgen**q - 1).resultant(1 - z * Tgen * Ht)
        assert actual == expected and actual.degree() == A
        Gram = matrix(Z, q, q, lambda i, j: int(f_int[i + 1] == f_int[j + 1]))
        assert (matrix.identity(Z, q) + z * Gram).det() == expected

        # Bordered determinant and Smith invariant over the integers.
        L = matrix(ZZ, q, q, lambda i, j: int(i >= j and f_int[i + 1] == f_int[j + 1]))
        Bordered = matrix(ZZ, q + 1, q + 1)
        for i in range(q):
            for j in range(q):
                Bordered[i, j] = L[i, j]
            Bordered[i, q] = Bordered[q, i] = 1
        assert Bordered.det() == -A
        smith = Bordered.smith_form()[0]
        assert list(smith.diagonal()) == [1] * q + [A]
        if p <= 23:
            W = PolynomialRing(ZZ, 'w')
            w = W.gen()
            factor = prod((sum((w**j for j in range(r + 1)), W(0)) for r in counts.values()), W(1))
            assert (L.change_ring(W) + w * L.transpose().change_ring(W)).det() == factor
            assert factor[1] == A
    return A, d, g


def check_countermodels():
    for p in (13, 29, 37, 101):
        high, low, _ = synthetic_reflected_pair(p)
        K = GF(p)
        q, m = p - 1, (p - 1) // 2
        Shigh = [sum((K(a)**j for a in high[1:]), K(0)) for j in range(q)]
        Slow = [sum((K(a)**j for a in low[1:]), K(0)) for j in range(q)]
        assert Shigh[::2] == Slow[::2]
        U, Fhigh, Km = compress_even(Shigh, p)
        _, Flow, _ = compress_even(Slow, p)
        assert Fhigh == Flow == 1 - U.gen() * Km
        assert Km.gcd(Fhigh).degree() == 0
        assert q - len(set(high[1:])) == 1
        assert q - len(set(low[1:])) == m - 1
        T = PolynomialRing(K, 't')
        t = T.gen()
        qh = prod((t - K(a) for a in high[1:]), T(1))
        ql = prod((t - K(a) for a in low[1:]), T(1))
        assert qh * qh(-t) == ql * ql(-t)
        assert qh * qh(-t) * (t**2 + 1) == (t**q - 1)**2 * (t**2 - 1)
        for parity in (0, 1):
            eh = prod((t - K(high[n]) for n in range(parity, q + 1, 2)), T(1))
            el = prod((t - K(low[n]) for n in range(parity, q + 1, 2)), T(1))
            assert eh * eh(-t) == el * el(-t)
    print('synthetic same-even-polynomial countermodels checked at p=13,29,37,101')



def check_medium_gcd():
    """Run the literal compressed polynomial gcds at p=1009 as a scale check."""
    p, q, m = 1009, 1008, 504
    f = factorials(p)
    raw = [0] * q
    for a in f[1:]:
        x = 1
        for j in range(q):
            raw[j] = (raw[j] + x) % p
            x = x * a % p
    K = GF(p)
    S = [K(a) for a in raw]
    U, F, Kpoly = compress_even(S, p)
    d = int(Kpoly.gcd(F).degree())
    X = PolynomialRing(K, 'x')
    x = X.gen()
    L = X.quotient(x**m - 1, 'z')
    z = L.gen()
    G = -sum((S[q - 2 * j - 1] * z**j for j in range(m)), L(0))
    Fz = sum((K(c) * (z + z**(-1))**j for j, c in enumerate(F)), L(0))
    P = (Fz**2 - z * G**2).lift()
    g = int((x**m - 1).gcd(P).degree())
    assert (Kpoly.degree(), F.degree(), d, g, q - 2 * d - g) == (251, 252, 41, 311, 615)
    assert q - 2 * d - g == len(set(f[1:]))
    print('p=1009 literal gcds: deg(K)=251, deg(F)=252, d=41, g=311, A=615')


def main():
    ps = [int(p) for p in primes(3, 132)]
    for p in ps:
        check_one_prime(p)
    print(f'occupancy, transfer, Hankel, Wilson, compressed-gcd, Frobenius, and parity-resultant checks: {len(ps)} odd primes below 132')
    print('Gram/resultant and bordered Smith checks: all odd primes <=43; cyclotomic determinant: <=23')
    check_countermodels()
    check_medium_gcd()


if __name__ == '__main__':
    main()
