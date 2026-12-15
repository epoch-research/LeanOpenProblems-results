# Finite checks of the Carlitz and ordered-polynomial function-field statements.
from itertools import product, combinations
from math import comb

cases = 0
field_intervals = 0
for q, maxd in [(2, 6), (3, 4)]:
    R = PolynomialRing(GF(q), 't')
    t = R.gen()
    for d in range(1, maxd + 1):
        primes = []
        for c in product(range(q), repeat=d):
            P = t**d + sum(GF(q)(c[i]) * t**i for i in range(d))
            if P.is_irreducible():
                primes.append(P)
                K = R.quotient(P, 'z')
                z = K(t)
                D = [K(1)]
                for i in range(1, d):
                    D.append(prod(z**(q**i) - z**(q**j) for j in range(i)))
                    assert D[-1] != 0
                vals = []
                for n in range(q**d):
                    nn = n
                    v = K(1)
                    for i in range(d):
                        v *= D[i]**(nn % q)
                        nn //= q
                    vals.append(v)
                assert all(v != 0 for v in vals)
                assert all(vals[q*k] == vals[q*k+r]
                           for k in range(q**(d-1)) for r in range(q))
                assert len(set(vals[1:])) <= q**(d-1)
                cases += 1
        # A different, true product-of-an-ordered-sequence model.
        elems = [sum(GF(q)(c[i]) * t**i for i in range(d))
                 for c in product(range(q), repeat=d)]
        units = [f for f in elems if f != 0 and f.degree() == 0]
        rest = [f for f in elems if f.degree() > 0]
        b = units + rest
        if len(b) < 2:
            continue
        pref = []
        for P in primes:
            K = R.quotient(P, 'z')
            value = K(1)
            v = [value]
            for x in b:
                value *= K(x)
                v.append(value)
            pref.append(v)
        for m in range(len(units), len(b)):
            for n in range(1, min(6, len(b)-m) + 1):
                total = 0
                for v in pref:
                    w = v[m:m+n]
                    total += sum(1 for i, j in combinations(range(n), 2) if w[i] == w[j])
                assert total <= comb(n, 3)
                field_intervals += 1
print('Carlitz prime-polynomial examples:', cases)
print('ordered-polynomial interval estimates:', field_intervals)
print('All finite function-field checks passed.')
