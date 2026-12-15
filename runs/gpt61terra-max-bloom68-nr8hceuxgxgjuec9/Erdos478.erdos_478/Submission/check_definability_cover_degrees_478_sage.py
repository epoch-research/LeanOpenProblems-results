#!/opt/sage/bin/python
"""Exact Sage checks of the degree barriers in DefinabilitySupportCovers478.md.

Run with PATH=/opt/sage/bin:$PATH /opt/sage/bin/python
Submission/check_definability_cover_degrees_478_sage.py
"""
from collections import Counter
from sage.all import GF, PolynomialRing, primes


def factorials(p):
    ans = [1]
    for n in range(1, p):
        ans.append(ans[-1] * n % p)
    return ans


def check(p):
    p = int(p)
    q, m, iota = p - 1, (p - 1) // 2, int(p % 4 == 1)
    Fp = GF(p)
    vals = factorials(p)
    r = Counter(vals[1:])
    P = PolynomialRing(Fp, 'u')

    # Interpolate from the Wilson four-orbit labels, independently of the
    # power-sum construction in OccupancyPolynomial478.md.
    pairs = {}
    for a in range(1, p):
        aa = Fp(a)
        label = aa**2 + aa**(-2)
        value = (Fp(r[a]) + Fp(r[(-a) % p])) / 2
        if label in pairs:
            assert pairs[label] == value
        pairs[label] = value
    F = P.lagrange_polynomial(list(pairs.items()))
    d = int(F.degree())
    assert d > 0 and 20 * d >= q - 4 * (1 + iota)
    assert d <= q // 4
    if p % 8 == 5:
        assert d == q // 4

    # G(x) is reconstructed on x=a^2 from the odd occupancy component.
    P2 = PolynomialRing(Fp, 'x')
    square_pairs = {}
    for a in range(1, p):
        aa = Fp(a)
        x = aa**2
        g = (Fp(r[a]) - Fp(r[(-a) % p])) / (2 * aa)
        if x in square_pairs:
            assert square_pairs[x] == g
        square_pairs[x] = g
    G = P2.lagrange_polynomial(list(square_pairs.items()))
    if G:
        assert 20 * int(G.degree()) >= q - 10
    if p % 8 == 5:
        assert G
        product = Fp(1)
        for n in range(1, p):
            product *= Fp(vals[n])
        assert product**((p - 1) // 2) == -1

    E = {Fp(vals[n]) - Fp(vals[n])**(-1) for n in range(0, m + 1, 2)}
    O = {Fp(vals[n]) + Fp(vals[n])**(-1) for n in range(1, m + 1, 2)}
    assert 16 * len(E)**2 >= q
    assert 16 * len(O)**2 >= q - 2
    return d, (int(G.degree()) if G else None), len(E), len(O)


def main():
    checked = 0
    for p in primes(5, 300):
        d, g, e, o = check(p)
        checked += 1
        if int(p) in (13, 101, 199, 293):
            print(f"p={p}: deg F={d}, deg G={g}, parity trace degrees E/O={e}/{o}")
    print(f"Checked F/G and parity-trace degree barriers for {checked} primes below 300")


if __name__ == '__main__':
    main()
