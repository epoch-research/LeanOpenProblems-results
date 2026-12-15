# Finite checks only; the degree formula is proved in PrimeAveragesNew478.md.
for d in range(1, 21):
    K = CyclotomicField(2*d)
    R = PolynomialRing(K, 'T'); T = R.gen()
    factors = (T^d-2).factor()
    e = d//2 if d%4 == 0 else d
    assert all(g.degree() == e and mult == 1 for g,mult in factors)
    nd = K.degree()*e
    w = QQ(1)/2 if d%4 == 2 else QQ(1)
    assert euler_phi(d)/nd == w/d
print('OK: exact Kummer degrees for d=1,...,20')
