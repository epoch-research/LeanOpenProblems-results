#!/usr/bin/env python3
"""Exact finite sanity checks for CoherentOddFieldTower.md.

These checks use only the Python standard library.  They do not replace the
Weil, prefix-distribution, or all-scale proofs in the accompanying note.
"""

from collections import Counter
from random import Random


def trim(poly):
    poly = list(poly)
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def polynomial_gcd(a, b, p):
    a, b = trim(a), trim(b)
    while b != [0]:
        r = a[:]
        while r != [0] and len(r) >= len(b):
            factor = r[-1] * pow(b[-1], p - 2, p) % p
            shift = len(r) - len(b)
            for i, c in enumerate(b):
                r[i + shift] = (r[i + shift] - factor * c) % p
            r = trim(r)
        a, b = b, r
    return a


def prime_divisors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


class FiniteField:
    """F_p[X]/P, with elements encoded as little-endian base-p integers."""

    def __init__(self, p, lower_modulus):
        self.p = p
        self.mod = lower_modulus[:]
        self.n = len(self.mod)
        self.q = p ** self.n
        self.place = [p ** i for i in range(self.n)]
        self.digits = []
        for value in range(self.q):
            z, row = value, []
            for _ in range(self.n):
                row.append(z % p)
                z //= p
            self.digits.append(row)
        assert self.n >= 2
        x = p
        assert self.power(x, self.q) == x
        for d in prime_divisors(self.n):
            r = self.sub(self.power(x, p ** (self.n // d)), x)
            gcd = polynomial_gcd(self.mod + [1], self.digits[r], p)
            assert len(gcd) == 1 and gcd[0] != 0

    def add(self, a, b):
        p = self.p
        return sum(((x + y) % p) * w for x, y, w in
                   zip(self.digits[a], self.digits[b], self.place))

    def sub(self, a, b):
        p = self.p
        return sum(((x - y) % p) * w for x, y, w in
                   zip(self.digits[a], self.digits[b], self.place))

    def scale(self, a, coefficient):
        p = self.p
        return sum((x * coefficient % p) * w for x, w in
                   zip(self.digits[a], self.place))

    def mul(self, a, b):
        p, n = self.p, self.n
        c = [0] * (2 * n - 1)
        for i, x in enumerate(self.digits[a]):
            if x:
                for j, y in enumerate(self.digits[b]):
                    c[i + j] += x * y
        for i in range(2 * n - 2, n - 1, -1):
            lead = c[i] % p
            if lead:
                for j, coefficient in enumerate(self.mod):
                    c[i - n + j] -= lead * coefficient
        return sum((c[i] % p) * self.place[i] for i in range(n))

    def power(self, a, exponent):
        value = 1
        while exponent:
            if exponent & 1:
                value = self.mul(value, a)
            a = self.mul(a, a)
            exponent //= 2
        return value

    def inv(self, a):
        assert a
        value = self.power(a, self.q - 2)
        assert self.mul(a, value) == 1
        return value

    def chi(self, a):
        if not a:
            return 0
        value = self.power(a, (self.q - 1) // 2)
        assert value in (1, self.p - 1)
        return 1 if value == 1 else -1


def digitwise_add(a, b, p, n):
    out, place = 0, 1
    for _ in range(n):
        out += ((a % p + b % p) % p) * place
        a //= p
        b //= p
        place *= p
    return out


def signs_on_prime_field(p):
    if p in (3, 5):
        return [1] + [-1] * (p - 1)
    return [1] + [1 if pow(a, (p - 1) // 2, p) == 1 else -1
                  for a in range(1, p)]


def check_signs():
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        g = signs_on_prime_field(p)
        c = [sum(g[a] * g[(h - a) % p] for a in range(p))
             for h in range(p)]
        total = sum(abs(v) for v in c)
        expected = (5 if p == 3 else 9 if p == 5 else
                    3 * p - (2 if p % 4 == 1 else 4))
        assert total == expected and total * total < p ** 3
        jmax = 5 if p == 3 else 3 if p == 5 else 2
        for j in range(1, jmax + 1):
            s = p ** j
            f = []
            for z in range(s):
                value, u = 1, z
                for _ in range(j):
                    value *= g[u % p]
                    u //= p
                f.append(value)
            conv = [0] * s
            for a in range(s):
                for b in range(s):
                    conv[digitwise_add(a, b, p, j)] += f[a] * f[b]
            assert sum(abs(x) for x in conv) == total ** j
            if j > 1:
                assert all(f[z] == (signs_on_product(z, p, j - 1, g))
                           for z in range(p ** (j - 1)))
    print('tensor signs: exact autocorrelations and restrictions verified')


def signs_on_product(z, p, j, g):
    value = 1
    for _ in range(j):
        value *= g[z % p]
        z //= p
    return value


def check_exhaustive_discriminant():
    # An independently checked small field lets us test every target.
    field = FiniteField(3, [2, 2, 0])  # X^3+2X+2
    p, q = field.p, field.q
    beta = next(z for z in range(p, q)
                if all(field.chi(field.add(1, field.scale(z, a))) == -1
                       for a in (1, 2)))
    E = [field.scale(beta, a) for a in range(p)]
    f = [field.chi(field.add(1, t)) for t in E]
    denoms = [field.add(1, t) for t in E]
    conv = [sum(f[a] * f[(h - a) % p] for a in range(p))
            for h in range(p)]
    points = [(x, field.mul(field.mul(x, x), field.inv(d)))
              for x in range(1, q) for d in denoms]
    assert len(set(points)) == p * (q - 1)
    counts = Counter((field.add(x, x1), field.add(y, y1))
                     for x, y in points for x1, y1 in points)
    inverse = [0] + [field.inv(v) for v in range(1, q)]
    corrections = 0
    for u in range(q):
        for v in range(q):
            if not u and not v:
                expected = 0
            else:
                u2 = field.mul(u, u)
                expected = p * p
                for h, coefficient in enumerate(conv):
                    argument = field.sub(field.mul(field.add(2, E[h]), v), u2)
                    expected += coefficient * field.chi(argument)
                if u and v and field.mul(u2, inverse[v]) in denoms:
                    expected -= 2 * p
                    corrections += 1
            assert counts[u, v] == expected, (u, v, counts[u, v], expected)
    assert corrections > 0
    print(f'discriminant formula: all {q*q} targets verified over F_27, '
          f'including {corrections} nonzero-root corrections')

    for A, B, C, D in ((1, 0, 0, 0), (0, 1, 1, 2), (1, 2, 1, 1)):
        assert field.add(field.mul(A, A), C) != 0
        points = []
        for t, d in zip(E, denoms):
            xshift = field.add(field.mul(A, t), B)
            yshift = field.add(field.mul(C, t), D)
            dinv = field.inv(d)
            for z in range(1, q):
                x = field.add(xshift, z)
                y = field.add(yshift, field.mul(field.mul(z, z), dinv))
                points.append((x, y))
        multiplicity = Counter(points)
        assert max(multiplicity.values()) <= 2
        labeled = Counter((field.add(x, x1), field.add(y, y1))
                          for x, y in points for x1, y1 in points)
        for u in range(q):
            for v in range(q):
                complete = p * p
                for h, coefficient in enumerate(conv):
                    U = field.sub(u, field.add(field.mul(A, E[h]), field.scale(B, 2)))
                    V = field.sub(v, field.add(field.mul(C, E[h]), field.scale(D, 2)))
                    arg = field.sub(field.mul(field.add(2, E[h]), V), field.mul(U, U))
                    complete += coefficient * field.chi(arg)
                removed = complete - labeled[u, v]
                assert 0 <= removed <= 3 * p, (A, B, C, D, u, v, removed)
    print(f'affine-shifted labeled formula: all {3*q*q} targets verified; '
          'geometric multiplicity at most 2')


def interleave(i, j, p, n):
    out, place = 0, 1
    for _ in range(n):
        out += (i % p + p * (j % p)) * place
        i //= p
        j //= p
        place *= p * p
    return out


def check_tower_stage():
    # P=X^9+X^4+2 is checked irreducible in FiniteField.__init__.
    field = FiniteField(3, [2, 0, 0, 0, 1, 0, 0, 0, 0])
    p, q = field.p, field.q
    beta = next(z for z in range(p, q)
                if field.power(z, 27) != z and
                all(field.chi(field.add(1, field.scale(z, a))) == -1
                    for a in (1, 2)))
    assert beta not in range(p)
    assert field.chi(1) == 1 and field.chi(2) == -1
    E = [field.scale(beta, a) for a in range(p)]
    signs = [field.chi(field.add(1, t)) for t in E]
    assert signs == [1, -1, -1]
    conv = [sum(signs[a] * signs[(h - a) % p] for a in range(p))
            for h in range(p)]
    assert conv == [3, -1, -1]
    denoms = [field.add(1, t) for t in E]
    invdenoms = [field.inv(d) for d in denoms]
    assert all(field.add(2, t) != 0 for t in E)

    basis = [field.power(beta, i) for i in range(field.n)]
    by_index = [0] * q
    for i, w in enumerate(basis):
        block = p ** i
        for a in (1, 2):
            shift = field.scale(w, a)
            for t in range(block):
                by_index[t + a * block] = field.add(by_index[t], shift)
    assert len(set(by_index)) == q
    to_index = [0] * q
    for i, z in enumerate(by_index):
        to_index[z] = i

    field_points = set()
    integers = set()
    shifted = set()
    for x in range(1, q):
        x2 = field.mul(x, x)
        for t, dinv in zip(E, invdenoms):
            y = field.mul(x2, dinv)
            assert y
            field_points.add((x, y))
            integers.add(interleave(to_index[x], to_index[y], p, field.n))
            shifted_x = field.add(x, t)
            shifted.add(interleave(to_index[shifted_x], to_index[y], p, field.n))
    s = len(E)
    assert len(field_points) == s * (q - 1) == len(integers)
    assert {z for z in integers if z < p ** 2} == {4, 5}
    assert {z for z in shifted if z < p ** 2} == {4, 5}
    shifted_early = {z for z in shifted if p ** 2 <= z < p ** 3}
    assert len(shifted_early) <= 2 * (p - 1) * s
    new = {z for z in integers if p ** 2 <= z < p ** 4}
    assert new == {40, 50, 68, 76}

    def direct_field(u, v):
        xminus = [field.sub(u, x) for x in range(q)]
        yminus = [field.sub(v, y) for y in range(q)]
        return sum((xminus[x], yminus[y]) in field_points
                   for x, y in field_points)

    def formula(u, v):
        if not u and not v:
            return 0
        u2 = field.mul(u, u)
        value = s * s
        for h, coefficient in enumerate(conv):
            argument = field.sub(field.mul(field.add(2, E[h]), v), u2)
            value += coefficient * field.chi(argument)
        if u and v and field.mul(u2, field.inv(v)) in denoms:
            value -= 2 * s
        return value

    rng = Random(6601)
    samples = [(0, 0), (0, 1), (1, 0), (1, 1),
               (field.scale(beta, 2), 0)]
    for _ in range(12):
        u = rng.randrange(1, q)
        v = (field.mul(field.mul(u, u), rng.choice(invdenoms))
             if len(samples) % 2 else rng.randrange(q))
        samples.append((u, v))
    for u, v in samples:
        actual, expected = direct_field(u, v), formula(u, v)
        assert actual == expected, (u, v, actual, expected)

    M = p ** 2
    n = 2 * M
    integer_r = sum((n - z) in integers for z in integers if z <= n)
    field_r = direct_field(field.scale(beta, 2), 0)
    assert integer_r == 0 and field_r == 8
    endpoint = q * q - 1
    kappa = 0
    for w in basis:
        kappa = field.add(kappa, field.scale(w, p - 1))
    endpoint_r = sum((endpoint - z) in integers for z in integers)
    assert endpoint_r == direct_field(kappa, kappa) == formula(kappa, kappa)
    print(f'first tower stage: beta={beta}, |B|={len(integers)}, '
          f'new early points={sorted(new)}')
    print(f'affine-shifted first stage: |B|={len(shifted)}, '
          f'one-digit new points={sorted(shifted_early)}')
    print(f'carry contrast: ordinary r({n})={integer_r}; '
          f'field r(2 beta,0)={field_r}; endpoint={endpoint_r}')
    print(f'discriminant and zero-root formulas: {len(samples)} targets verified')


def check_coset(field, subfield, e, f):
    F = set(subfield)
    assert e not in F or f not in F
    xs = [field.add(u, e) for u in subfield]
    ys = [field.add(v, f) for v in subfield]
    inverses = {y: field.inv(y) for y in ys if y}
    counts = Counter()
    for x in xs:
        if not x:
            continue
        x2 = field.mul(x, x)
        for y in ys:
            if y:
                counts[field.mul(x2, inverses[y])] += 1
    assert max(counts.values(), default=0) <= 2, (field.p, e, f, counts)


def check_slice(field, subfield, e, f):
    p = field.p
    F = set(subfield)
    assert e not in F and f not in F
    xs = [field.add(u, field.scale(e, a)) for u in subfield for a in range(p)]
    ys = [field.add(v, field.scale(f, b)) for v in subfield for b in range(p)]
    assert len(set(xs)) == p * len(F) == len(set(ys))
    inverses = {y: field.inv(y) for y in ys if y}
    counts, new_counts = Counter(), Counter()
    for x in xs:
        if not x:
            continue
        x2 = field.mul(x, x)
        for y in ys:
            if not y:
                continue
            d = field.mul(x2, inverses[y])
            counts[d] += 1
            if x not in F or y not in F:
                new_counts[d] += 1
    for d, count in new_counts.items():
        assert count <= 2 * p * p, (p, d, count)
        if d in F:
            assert count <= p * (p - 1), (p, d, count)
        else:
            assert counts[d] <= 2 * p * p, (p, d, counts[d])
    return max(new_counts.values(), default=0)


def check_slice_lemma():
    slices = cosets = 0
    for p, mod in ((3, [1, 0]), (5, [2, 0])):
        field = FiniteField(p, mod)
        F = list(range(p))
        others = [z for z in range(field.q) if z not in F]
        for e in others:
            for f in others:
                check_slice(field, F, e, f)
                slices += 1
        for e in range(field.q):
            for f in range(field.q):
                if e not in F or f not in F:
                    check_coset(field, F, e, f)
                    cosets += 1
    field = FiniteField(3, [2, 1, 0, 0, 0, 0])  # X^6+X+2
    F = [z for z in range(field.q) if field.power(z, 9) == z]
    assert len(F) == 9
    others = [z for z in range(field.q) if z not in set(F)]
    rng = Random(6602)
    for _ in range(150):
        e, f = rng.choice(others), rng.choice(others)
        check_slice(field, F, e, f)
        check_coset(field, F, e, f)
        slices += 1
        cosets += 1
    for _ in range(25):
        check_coset(field, F, rng.choice(F), rng.choice(others))
        check_coset(field, F, rng.choice(others), rng.choice(F))
        cosets += 2
    print(f'quadratic coset lemma: {cosets} representatives checked, '
          'including mixed, horizontal, vertical, and F_9 cases')
    print(f'two-coordinate slice: {slices} pairs of directions checked')


if __name__ == '__main__':
    check_signs()
    check_slice_lemma()
    check_exhaustive_discriminant()
    check_tower_stage()
    print('all finite checks passed')
