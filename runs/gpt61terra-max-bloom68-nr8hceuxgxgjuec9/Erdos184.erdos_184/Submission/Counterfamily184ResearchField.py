#!/usr/bin/env python3
"""Small finite fields and Singer difference sets for Counterfamily184Research.

Pure Python; intended only for finite diagnostics.  The general difference-set
and decomposition claims are proved in Counterfamily184Research.md, not by
finite-field enumeration.  Elements of GF(p^e) are encoded by base-p digits,
and elements of its cubic extension by triples over GF(p^e).
"""

from itertools import product


def prime_factors(n):
    """Distinct prime factors, by exact trial division."""
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def prime_power(q):
    fs = prime_factors(q)
    if q < 2 or len(fs) != 1:
        raise ValueError(f"{q} is not a prime power")
    p = fs[0]
    e, x = 0, q
    while x % p == 0:
        e += 1
        x //= p
    assert x == 1
    return p, e


def poly_remainder(f, g, p):
    """Return f mod monic g, in increasing coefficient order."""
    f = list(f)
    m = len(g) - 1
    for i in range(len(f) - 1, m - 1, -1):
        c = f[i] % p
        if c:
            for j in range(m + 1):
                f[i - m + j] = (f[i - m + j] - c * g[j]) % p
    return f[:m]


def irreducible_monic(p, e):
    """Find an irreducible monic degree-e polynomial in F_p[x]."""
    if e == 1:
        return (0, 1)  # x, giving F_p in the constant coefficient
    divisors = []
    for d in range(1, e // 2 + 1):
        for coeff in product(range(p), repeat=d):
            divisors.append(tuple(coeff) + (1,))
    for coeff in product(range(p), repeat=e):
        if coeff[0] == 0:
            continue
        f = tuple(coeff) + (1,)
        if all(any(poly_remainder(f, g, p)) for g in divisors):
            return f
    raise AssertionError("finite fields have irreducible polynomials")


class SmallField:
    def __init__(self, q):
        self.q = q
        self.p, self.e = prime_power(q)
        self.modulus = irreducible_monic(self.p, self.e)
        self.coeffs = [self._digits(a) for a in range(q)]
        self.add = [[self._add(a, b) for b in range(q)] for a in range(q)]
        self.mul = [[self._mul(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0)
                    for a in range(q)]
        assert all(self.mul[a][1] == a for a in range(q))
        assert all(any(self.mul[a][b] == 1 for b in range(q))
                   for a in range(1, q))

    def _digits(self, a):
        out = []
        for _ in range(self.e):
            out.append(a % self.p)
            a //= self.p
        return tuple(out)

    def _pack(self, v):
        x, place = 0, 1
        for a in v:
            x += (a % self.p) * place
            place *= self.p
        return x

    def _add(self, a, b):
        return self._pack((x + y for x, y in zip(self.coeffs[a], self.coeffs[b])))

    def _mul(self, a, b):
        v = [0] * (2 * self.e - 1)
        for i, x in enumerate(self.coeffs[a]):
            for j, y in enumerate(self.coeffs[b]):
                v[i + j] = (v[i + j] + x * y) % self.p
        return self._pack(poly_remainder(v, self.modulus, self.p))


class CubicExtension:
    """F[x]/(irreducible cubic), with exact arithmetic over F."""
    def __init__(self, field):
        self.F = field
        q, add, mul = field.q, field.add, field.mul
        for c0, c1, c2 in product(range(1, q), range(q), range(q)):
            # A cubic over a field is irreducible iff it has no root.
            if all(add[add[mul[mul[t][t]][t]][mul[c2][mul[t][t]]]][
                       add[mul[c1][t]][c0]] != 0 for t in range(q)):
                self.modulus = (c0, c1, c2, 1)
                break
        else:
            raise AssertionError("finite fields have irreducible cubics")
        self.zero = (0, 0, 0)
        self.one = (1, 0, 0)

    def add(self, a, b):
        tab = self.F.add
        return tuple(tab[x][y] for x, y in zip(a, b))

    def mul(self, a, b):
        F, add, mul = self.F, self.F.add, self.F.mul
        c = [0] * 5
        for i in range(3):
            for j in range(3):
                c[i+j] = add[c[i+j]][mul[a[i]][b[j]]]
        for k in (4, 3):
            top = c[k]
            if top:
                for j in range(3):
                    term = mul[top][self.modulus[j]]
                    c[k-3+j] = add[c[k-3+j]][F.neg[term]]
        return tuple(c[:3])

    def power(self, a, n):
        x = self.one
        while n:
            if n & 1:
                x = self.mul(x, a)
            a = self.mul(a, a)
            n >>= 1
        return x

    def primitive(self):
        q = self.F.q
        order = q**3 - 1
        factors = prime_factors(order)
        for z in range(1, q**3):
            a = (z % q, (z // q) % q, z // (q*q))
            if all(self.power(a, order // p) != self.one for p in factors):
                assert self.power(a, order) == self.one
                return a
        raise AssertionError("finite-field multiplicative group is cyclic")


def singer_difference_set(q):
    """Return (v,D,metadata) for the projective plane of order q.

    D consists of exponents i mod v for which Tr(alpha^i)=0.  The primitive
    element alpha lives in GF(q^3), and scalar multiplication by GF(q)^*
    preserves trace zero.
    """
    F = SmallField(q)
    E = CubicExtension(F)
    alpha = E.primitive()
    v = q*q + q + 1
    aq, aq2 = E.power(alpha, q), E.power(alpha, q*q)
    x = y = z = E.one
    D = []
    for i in range(v):
        tr = E.add(E.add(x, y), z)
        assert tr[1:] == (0, 0)
        if tr == E.zero:
            D.append(i)
        x, y, z = E.mul(x, alpha), E.mul(y, aq), E.mul(z, aq2)
    assert x[1:] == (0, 0) and x[0] != 0
    assert len(D) == q + 1
    return v, tuple(D), (F.modulus, E.modulus, alpha)


def validate_difference_set(v, D):
    counts = [0] * v
    for a in D:
        for b in D:
            if a != b:
                counts[(a - b) % v] += 1
    assert counts[0] == 0
    assert all(x == 1 for x in counts[1:])
    return counts


if __name__ == "__main__":
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
        v, D, metadata = singer_difference_set(q)
        validate_difference_set(v, D)
        print(f"q={q:2d} v={v:3d} D={D} fields={metadata}")
