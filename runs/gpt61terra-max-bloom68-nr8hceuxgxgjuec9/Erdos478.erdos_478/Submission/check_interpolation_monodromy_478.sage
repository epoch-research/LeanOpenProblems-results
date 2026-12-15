#!/usr/bin/env sage
"""Finite checks for InterpolationMonodromy478.md (not a proof).

Run: sage Submission/check_interpolation_monodromy_478.sage [upper-bound]
The default checks all odd primes below 200; 1000 was also checked.
"""
from sage.all import *
import sys

bound = int(sys.argv[1]) if len(sys.argv) > 1 else 200


def is_morse(P):
    """Test simple critical points and pairwise-distinct critical values."""
    R = P.parent()
    K = R.base_ring()
    x = R.gen()
    derivative = P.derivative()
    if derivative.degree() != P.degree() - 1:
        return False
    if derivative.gcd(derivative.derivative()).degree() != 0:
        return False
    values_seen = set()
    for factor, multiplicity in derivative.factor():
        if multiplicity != 1:
            return False
        if factor.degree() == 1:
            root = -factor[0] / factor[1]
            minimal = (x - P(root)).monic()
        else:
            extension = K.extension(factor, 'z')
            critical_value = P(extension.gen())
            minimal = R(critical_value.minpoly())
        # The first condition prevents collisions within one Frobenius orbit;
        # the second prevents collisions between different orbits.
        if minimal.degree() != factor.degree() or minimal in values_seen:
            return False
        values_seen.add(minimal)
    return True


exceptions = []
count = 0
for p in prime_range(3, bound):
    count += 1
    K = GF(p)
    R = PolynomialRing(K, 'x')
    x = R.gen()
    vals = []
    factorial = 1
    derangement = 1
    for n in range(p):
        if n:
            factorial = factorial * n % p
            derangement = (n * derangement + (-1)**n) % p
        vals.append(factorial)
    moments = [sum(vals[n] * pow(n, j, p) for n in range(p)) % p
               for j in range(p - 1)]
    P = R([1] + [-moments[p - 1 - j] for j in range(1, p)])
    left_factorial = sum(vals) % p
    assert left_factorial == derangement
    assert P[p-1] == -K(left_factorial)
    assert P[p-2] == 1
    assert P.degree() == (p-1 if left_factorial else p-2)
    assert P(x+1) - (x+1)*P == (1-(x+1)**(p-1)
                                      + K(left_factorial)*(x**p-x))
    assert all(P(K(n)) == vals[n] for n in range(p))
    # Wilson's symmetric occupancy relation for the full index set.
    frequencies = [0] * p
    for value in vals:
        frequencies[value] += 1
    for a in range(1, p):
        inv = pow(a, -1, p)
        assert frequencies[a] + frequencies[-a % p] == (
            frequencies[inv] + frequencies[-inv % p])
    if not is_morse(P):
        exceptions.append(p)
    # Construct the Newton polynomial and OGF independently for small p.
    if p < 80:
        newton = R.zero()
        binom = R.one()
        d = 1
        for j in range(p):
            if j:
                binom = binom * (x - (j-1)) / K(j)
                d = (j*d + (-1)**j) % p
            newton += K(d) * binom
        assert newton == P
        T = PolynomialRing(K, 't')
        t = T.gen()
        series = T(vals)
        assert t**2 * series.derivative() + (t-1)*series + 1 == 0
        # Directly test D^p = -1 on a few inputs.
        def D(G):
            return t**2 * G.derivative() + (t-1)*G
        for G in [T.one(), t, t**2]:
            image = G
            for _ in range(p):
                image = D(image)
            assert image == -G
    # Explicit S_(p-1) examples in the note.
    if p >= 7:
        low = 2-3*(x-2)**(p-1)+2*(x+1)**(p-1)
        high = x+1-x**(p-1)
        assert low[p-1] == high[p-1] == -1
        assert low(0) == high(0) == low(1) == high(1) == 1
        assert low(-1) == high(-1) == -1
        assert all(low(z) and high(z) for z in K)
        assert len({low(z) for z in K}) == 3
        assert len({high(z) for z in K}) == p-1
        assert is_morse(low) and is_morse(high)
    if p >= 11:
        low2 = 2-4*(x-2)**(p-1)+3*(x-3)**(p-1)
        high2 = (x+1)/K(2) + 1-(x+1)**(p-1)
        assert low2[p-1] == high2[p-1] == -1
        assert low2[p-2] == high2[p-2] == 1
        assert low2(1) == high2(1) == 1
        assert all(low2(z) and high2(z) for z in K)
        assert len({low2(z) for z in K}) == 3
        assert len({high2(z) for z in K}) == p-1
        assert len({high2(K(n)) for n in range(1,p)}) == p-2
        assert is_morse(low2) and is_morse(high2)
# Test the variable-leading-coefficient construction for every admissible
# K in the smaller fields. Its proof works for all p>=13.
parameter_checks = 0
for p in prime_range(13, min(bound, 44)):
    F = GF(p)
    R = PolynomialRing(F, 'x')
    x = R.gen()
    for kval in F:
        if kval in (F(0), F(-1)):
            continue
        A = next(a for a in F if a not in
                 (F(0), kval, kval/F(2), F(-1), kval+1))
        B = kval-A
        a = next(a for a in F if a not in
                 (F(0), F(1), -1/kval, -1/A, (-1-B)/A))
        b = (-1-A*a)/B
        low = 1+kval-A*(x-a)**(p-1)-B*(x-b)**(p-1)
        a0 = -1/kval
        alpha = kval/(kval+1)
        high = alpha*(x-a0)+kval*(1-(x-a0)**(p-1))
        assert low[p-1] == high[p-1] == -kval
        assert low[p-2] == high[p-2] == 1
        assert low(0) == low(1) == high(1) == 1
        assert all(low(z) and high(z) for z in F)
        assert len({low(z) for z in F}) == 3
        assert len({high(z) for z in F}) == p-1
        assert is_morse(low) and is_morse(high)
        parameter_checks += 1
print('Checked', count, 'odd primes below', bound)
print('Factorial-interpolant Morse exceptions:', exceptions)
print('Variable-leading-coefficient examples checked:', parameter_checks)
print('All interpolation, reflection, OGF, p-curvature and example checks passed.')
