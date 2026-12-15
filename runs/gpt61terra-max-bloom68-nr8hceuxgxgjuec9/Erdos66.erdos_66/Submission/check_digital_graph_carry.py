#!/usr/bin/env python3
"""Exact finite checks for DigitalGraphCarry.md (not an asymptotic proof).

All arithmetic is integer or over explicitly represented binary fields.  Only
Python's standard library is used.  The optional checks are deliberately small.
"""
from collections import Counter
from math import comb
from random import Random


def mul(a, b, d, modulus):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & (1 << d):
            a ^= modulus
    return out


def power(a, k, d, modulus):
    out = 1
    while k:
        if k & 1:
            out = mul(out, a, d, modulus)
        a = mul(a, a, d, modulus)
        k >>= 1
    return out


def inv(a, d, modulus):
    assert a
    out = power(a, (1 << d) - 2, d, modulus)
    assert mul(a, out, d, modulus) == 1
    return out


def trace(a, d, modulus):
    t = 0
    for _ in range(d):
        t ^= a
        a = mul(a, a, d, modulus)
    assert t in (0, 1)
    return t


def bitparity(x):
    return x.bit_count() & 1


def interleave(x, y, d):
    return sum((((x >> i) & 1) << (2 * i + 1)) |
               (((y >> i) & 1) << (2 * i)) for i in range(d))


def uninterleave(z, d):
    x = sum(((z >> (2 * i + 1)) & 1) << i for i in range(d))
    y = sum(((z >> (2 * i)) & 1) << i for i in range(d))
    return x, y


def fpoly(x, kappa, d, modulus):
    lin = mul(x, x, d, modulus) ^ mul(kappa, x, d, modulus)
    return power(lin, 3, d, modulus)


def graph_value(x, a, eta, kappa, d, modulus):
    return fpoly(x, kappa, d, modulus) ^ mul(a, x, d, modulus) ^ eta


def slope_palette(d, modulus):
    kappa = (1 << d) - 1
    kinv = inv(kappa, d, modulus)
    masks = ([1 << i for i in range(d)] if d % 2 == 0 else
             [1 ^ (1 << i) for i in range(1, d)])
    assert all(bitparity(w) != (d & 1) and w.bit_count() <= 2 for w in masks)
    slopes = [mul(w, kinv, d, modulus) for w in masks]
    assert len(set(slopes)) == len(slopes)
    return slopes


def check_quadratic_graph_identities():
    rng = Random(6603001)
    ncomp, nfield = 0, 0
    for d, modulus in [(3, 0b1011), (4, 0b10011), (5, 0b100101)]:
        q, M = 1 << d, 1 << (2 * d)
        kappa = q - 1
        slopes = slope_palette(d, modulus)
        offsets = [x for x in range(min(q, 8)) if bitparity(x) == 0]
        for _ in range(15):
            sa, sb = rng.randrange(1, len(slopes) + 1), rng.randrange(1, len(slopes) + 1)
            aa, bb = slopes[:sa], slopes[:sb]
            eta, xi = rng.choice(offsets), rng.choice(offsets)
            ga = {interleave(x, graph_value(x, a, eta, kappa, d, modulus), d)
                  for a in aa for x in range(1, q)}
            gb = {interleave(x, graph_value(x, b, xi, kappa, d, modulus), d)
                  for b in bb for x in range(1, q)}
            assert len(ga) == sa * (q - 1) and len(gb) == sb * (q - 1)
            direct = sum((M - 1 - z) in gb for z in ga)
            assert direct == sa * sb - len(set(aa) & set(bb))
            ncomp += 1
            # Arbitrary masks: use the explicit unique root for each off-diagonal pair.
            da = {a: {x for x in range(1, q) if rng.randrange(2)} for a in aa}
            db = {b: {x for x in range(1, q) if rng.randrange(2)} for b in bb}
            ga = {interleave(x, graph_value(x, a, eta, kappa, d, modulus), d)
                  for a in aa for x in da[a]}
            gb = {interleave(x, graph_value(x, b, xi, kappa, d, modulus), d)
                  for b in bb for x in db[b]}
            direct = sum((M - 1 - z) in gb for z in ga)
            via_roots = 0
            for a in aa:
                for b in bb:
                    if a == b:
                        continue
                    numerator = kappa ^ mul(b, kappa, d, modulus) ^ eta ^ xi
                    x = mul(numerator, inv(a ^ b, d, modulus), d, modulus)
                    assert x and x != kappa
                    via_roots += x in da[a] and (x ^ kappa) in db[b]
            assert direct == via_roots
        # Check the linearized quartic XOR equation and the rank bound.
        for _ in range(4):
            a, b = rng.choice(slopes), rng.choice(slopes)
            eta, xi = rng.choice(offsets), rng.choice(offsets)
            for u in range(q):
                lam = mul(u, u, d, modulus) ^ mul(kappa, u, d, modulus)
                kernel = []
                for x in range(q):
                    lx = mul(x, x, d, modulus) ^ mul(kappa, x, d, modulus)
                    tx = (mul(mul(lam, lam, d, modulus), lx, d, modulus) ^
                          mul(lam, mul(lx, lx, d, modulus), d, modulus) ^
                          mul(a ^ b, x, d, modulus))
                    if tx == 0:
                        kernel.append(x)
                if u not in (0, kappa):
                    assert len(kernel) <= 4
                    if a == b:
                        assert set(kernel) == {0, kappa, u, u ^ kappa}
                elif a != b:
                    assert kernel == [0]
                else:
                    assert len(kernel) == q
                for x in range(q):
                    lx = mul(x, x, d, modulus) ^ mul(kappa, x, d, modulus)
                    tx = (mul(mul(lam, lam, d, modulus), lx, d, modulus) ^
                          mul(lam, mul(lx, lx, d, modulus), d, modulus) ^
                          mul(a ^ b, x, d, modulus))
                    target_v = (graph_value(x, a, eta, kappa, d, modulus) ^
                                graph_value(x ^ u, b, xi, kappa, d, modulus))
                    rhs = (target_v ^ power(lam, 3, d, modulus) ^
                           mul(b, u, d, modulus) ^ eta ^ xi)
                    assert tx == rhs
                    nfield += 1
        # At exceptional XOR directions, the actual ordinary-sum bounds.
        L = 3
        for a in slopes:
            for eta in offsets:
                for xi in offsets:
                    for u in (0, kappa):
                        counts = Counter()
                        for x in range(1, q):
                            y = x ^ u
                            if not y:
                                continue
                            z1 = interleave(x, graph_value(x, a, eta, kappa, d, modulus), d)
                            z2 = interleave(y, graph_value(y, a, xi, kappa, d, modulus), d)
                            counts[z1 + z2] += 1
                        assert max(counts.values(), default=0) <= (1 if u == 0 else 6 * 2 ** (L + 2))
    print(f"nonlinear graph: {ncomp} full/masked complement cases, "
          f"{nfield} quartic identities, regular/exceptional bounds passed")


def paths(t, final, length):
    def visit(i, carry, h, fixed, seq):
        if i == length:
            if carry == final:
                yield h, fixed, seq
            return
        bit = (t >> i) & 1
        xorbit = bit ^ carry
        for nxt in ([carry] if xorbit else [0, 1]):
            yield from visit(i + 1, nxt, h | (xorbit << i),
                             fixed + ([(i, nxt)] if not xorbit else []), seq + [nxt])
    yield from visit(0, 0, 0, [], [])


def check_carry_paths():
    d, modulus = 4, 0b10011
    q, M, kappa = 1 << d, 1 << (2 * d), (1 << d) - 1
    slopes = slope_palette(d, modulus)
    tests = [(slopes[0], slopes[1], 0, 3), (slopes[0], slopes[0], 0, 5)]
    checked = 0
    for a, b, eta, xi in tests:
        g1 = [None] + [interleave(x, graph_value(x, a, eta, kappa, d, modulus), d)
                       for x in range(1, q)]
        g2 = [None] + [interleave(x, graph_value(x, b, xi, kappa, d, modulus), d)
                       for x in range(1, q)]
        direct = Counter(g1[x] + g2[y] for x in range(1, q) for y in range(1, q))
        for n in range(2 * M - 1):
            from_paths = 0
            for h, fixed, _ in paths(n % M, n // M, 2 * d):
                u, v = uninterleave(h, d)
                for x in range(1, q):
                    y = x ^ u
                    if not y or (graph_value(x, a, eta, kappa, d, modulus) ^
                                 graph_value(y, b, xi, kappa, d, modulus)) != v:
                        continue
                    if all(((g1[x] >> pos) & 1) == val for pos, val in fixed):
                        assert g1[x] + g2[y] == n
                        from_paths += 1
            assert from_paths == direct[n], (a, b, n, from_paths, direct[n])
            checked += 1
    print(f"bitwise carry-path decomposition: {checked} complete graph-pair targets passed")


def check_binomial_blocks_and_mass_gap():
    d, modulus, T, K, L = 6, 0b1000011, 5, 7, 3
    q, M, kappa = 1 << d, 1 << (2 * d), (1 << d) - 1
    slopes = slope_palette(d, modulus)
    sizes = [T * comb(2 * i, i) // (4 ** i) for i in range(K + 1)]
    offsets = [0, 3, 5, 6, 3, 0, 6, 5]
    blocks = []
    for s, eta in zip(sizes, offsets):
        blocks.append({interleave(x, graph_value(x, a, eta, kappa, d, modulus), d)
                       for a in slopes[:s] for x in range(1, q)})
    for k in range(K + 1):
        actual = sum(sum((M - 1 - z) in blocks[k - i] for z in blocks[i])
                     for i in range(k + 1))
        expected = sum(sizes[i] * sizes[k - i] - min(sizes[i], sizes[k - i])
                       for i in range(k + 1))
        assert actual == expected
    high = {z for z in blocks[0] if z >= M // 2}
    assert len(high) == sizes[0] * q // 2
    assert len(blocks[0]) == sizes[0] * (q - 1)
    # Compute the sum over n<M without FFT, then check the stated averaging gap.
    lowcounts = Counter(x + y for x in blocks[0] for y in blocks[0] if x + y < M)
    assert sum(lowcounts.values()) <= len(blocks[0]) ** 2 - len(high) ** 2
    assert min(lowcounts[n] for n in range(M // 8, M)) * (7 * M // 8) <= sum(lowcounts.values())
    print(f"binomial no-carry endpoints: {K + 1} passed; "
          f"mass gap: |B0|={len(blocks[0])}, upper half={len(high)}")


def check_affine_spikes():
    rng = Random(6603002)
    tested = 0
    for d in [2, 3, 4, 6, 8, 10, 12]:
        q = 1 << d
        for _ in range(8):
            rows = [rng.randrange(q) for _ in range(d)]
            offset = rng.randrange(q)
            def lin(x):
                return sum(bitparity(row & x) << j for j, row in enumerate(rows))
            words = [interleave(x, lin(x), d) for x in range(q)]
            active = d + sum(row != 0 for row in rows)
            h = max(words, key=int.bit_count)
            exponent = d - active + h.bit_count()
            assert 8 * exponent >= d
            z0 = interleave(0, offset, d)
            affine = [w ^ z0 for w in words]
            counts = Counter(z + (z ^ h) for z in affine)
            n, maximum = counts.most_common(1)[0]
            assert maximum ** 8 >= 2 ** d and n >= h
            tested += 1
    print(f"affine-subspace spike lemma: {tested} random binary linear graphs passed")


def check_compatible_cubic_tower():
    # A concrete first two levels K0=F4 inside K1=F16, using a compatible basis.
    d, modulus, q = 4, 0b10011, 16
    K0 = {x for x in range(q) if power(x, 4, d, modulus) == x}
    assert len(K0) == 4
    basis = [1, min(K0 - {0, 1})]
    def span(v):
        values = {0}
        for b in v:
            values |= {x ^ b for x in values}
        return values
    for z in range(q):
        if z not in span(basis):
            basis.append(z)
        if len(basis) == d:
            break
    coordinates = {}
    values = []
    for mask in range(q):
        val = 0
        for i, b in enumerate(basis):
            if mask >> i & 1:
                val ^= b
        coordinates[val] = mask
        values.append(val)
    assert {x for x in range(q) if coordinates[x] < 4} == K0
    def trace_sub(z, terms):
        result = 0
        for _ in range(terms):
            result ^= z
            z = mul(z, z, d, modulus)
        assert result in (0, 1)
        return result
    def character(z, kappa, terms):
        ik3 = inv(power(kappa, 3, d, modulus), d, modulus)
        return (-1) ** trace_sub(mul(z, ik3, d, modulus), terms)
    k0, k1 = basis[0] ^ basis[1], basis[0] ^ basis[1] ^ basis[2] ^ basis[3]
    S0 = {next(z for z in values[:4] if character(z, k0, 2) == 1)}
    new = next(z for z in values[4:] if character(z, k1, 4) == 1)
    S1 = S0 | {new}
    whole = {interleave(coordinates[x], coordinates[power(x, 3, d, modulus) ^ b], d)
             for x in range(q) for b in S1}
    for degree, field, S, kappa in [(2, K0, S0, k0), (4, set(range(q)), S1, k1)]:
        M = 1 << (2 * degree)
        prefix = {n for n in whole if n < M}
        expected = {interleave(coordinates[x], coordinates[power(x, 3, d, modulus) ^ b], d)
                    for x in field for b in S}
        assert prefix == expected and len(prefix) == len(field) * len(S)
        h = sum(character(b, kappa, degree) for b in S)
        ik2 = inv(power(kappa, 2, d, modulus), d, modulus)
        sign = (-1) ** trace_sub(1 ^ ik2, degree)
        actual = sum((M - 1 - n) in prefix for n in prefix)
        assert actual == len(S) ** 2 + sign * h * h
        high = sum(n >= M // 2 for n in prefix)
        assert 2 * high == len(prefix)
    print('compatible cubic-intercept tower: exact F4/F16 prefixes and endpoint identities passed')


def check_cubic_apn_character():
    rng = Random(6603003)
    cases = 0
    for d, modulus in [(3, 0b1011), (4, 0b10011), (5, 0b100101)]:
        q = 1 << d
        S, T = set(rng.sample(range(q), 3)), set(rng.sample(range(q), 2))
        for u in range(1, q):
            iu3 = inv(power(u, 3, d, modulus), d, modulus)
            fs = sum((-1) ** trace(mul(z, iu3, d, modulus), d, modulus) for z in S)
            ft = sum((-1) ** trace(mul(z, iu3, d, modulus), d, modulus) for z in T)
            counts = Counter()
            for x in range(q):
                y = x ^ u
                cube = power(x, 3, d, modulus) ^ power(y, 3, d, modulus)
                for a in S:
                    for b in T:
                        counts[cube ^ a ^ b] += 1
            for v in range(q):
                sign = (-1) ** trace(1 ^ mul(v, iu3, d, modulus), d, modulus)
                assert counts[v] == len(S) * len(T) + sign * fs * ft
                cases += 1
    print(f"cubic-APN intercept Walsh identity: {cases} nonzero-XOR targets passed")


def check_cross_length_tower():
    # K' = K[w]/(w^2+w+delta), delta of absolute trace 1.
    rng = Random(6603004)
    cases = 0
    for d, modulus in [(3, 0b1011), (4, 0b10011), (5, 0b100101)]:
        q, M = 1 << d, 1 << (2 * d)
        delta = next(z for z in range(q) if trace(z, d, modulus) == 1)
        def extmul(x, y):
            a, b, c, e = x % q, x // q, y % q, y // q
            low = mul(a, c, d, modulus) ^ mul(delta, mul(b, e, d, modulus), d, modulus)
            high = mul(a, e, d, modulus) ^ mul(b, c, d, modulus) ^ mul(b, e, d, modulus)
            return low + q * high
        def extpow(x, n):
            out = 1
            for _ in range(n):
                out = extmul(out, x)
            return out
        for r in (1, 2):
            deg = 1 << r
            for _ in range(12):
                s = 4
                graphs = []
                for _ in range(s):
                    a, b, c = rng.randrange(1, q), rng.randrange(q), rng.randrange(q)
                    beta = rng.randrange(q * q)
                    graphs.append((a, b, c, beta))
                blocks = [set() for _ in range(4)]
                for a, b, c, beta in graphs:
                    hits = [0, 0, 0, 0]
                    for upper_x in (0, 1):
                        for x0 in range(q):
                            x = x0 + q * upper_x
                            y = (extmul(a, extpow(x, deg + 1)) ^
                                 extmul(b, extpow(x, 2)) ^ extmul(c, x) ^ beta)
                            y0, upper_y = y % q, y // q
                            if upper_y not in (0, 1):
                                continue
                            i = 2 * upper_x + upper_y
                            hits[i] += 1
                            if rng.randrange(4):  # arbitrary deletion/domain mask
                                blocks[i].add(interleave(x0, y0, d))
                    assert hits[2] <= deg and hits[3] <= deg
                actual = 2 * sum((M - 1 - z) in blocks[3] for z in blocks[0])
                actual += 2 * sum((M - 1 - z) in blocks[2] for z in blocks[1])
                assert actual <= 4 * deg * s
                cases += 1
    print(f"masked Gold graph cross-length bound: {cases} tower instances passed")


def main():
    check_quadratic_graph_identities()
    check_carry_paths()
    check_binomial_blocks_and_mass_gap()
    check_affine_spikes()
    check_cubic_apn_character()
    check_compatible_cubic_tower()
    check_cross_length_tower()


if __name__ == '__main__':
    main()
