#!/usr/bin/env python3
"""Finite sanity checks for the identities in AllScaleObstruction.md.

These are checks, not a proof of the asymptotic or the character-sum bound.
Only Python's standard library is required.
"""

from collections import Counter
from cmath import exp
from fractions import Fraction
from math import floor, isqrt, pi, sqrt
from random import Random


def ordered_conv(a, b, n):
    return sum((n - x) in b for x in a)


def cyclic_conv(a, b, modulus, t):
    return sum((t - x) % modulus in b for x in a)


def check_block_decomposition():
    rng = Random(662024)
    trials = 0
    for modulus in range(2, 20):
        for _ in range(20):
            blocks = [
                {x for x in range(modulus) if rng.randrange(4) == 0}
                for _ in range(8)
            ]
            whole = {i * modulus + x for i, b in enumerate(blocks) for x in b}
            for k in range(7):
                for t in range(modulus):
                    n = k * modulus + t
                    direct = sum(n - x in whole for x in whole if x <= n)
                    low = lambda i, j: ordered_conv(blocks[i], blocks[j], t)
                    high = lambda i, j: ordered_conv(blocks[i], blocks[j], t + modulus)
                    first = sum(low(i, k - i) for i in range(k + 1))
                    second = sum(high(i, k - 1 - i) for i in range(k))
                    assert direct == first + second
                    if k >= 1:
                        cyc = sum(
                            cyclic_conv(blocks[i], blocks[k - 1 - i], modulus, t)
                            for i in range(k)
                        )
                        err = sum(
                            low(i + 1, k - 1 - i) - low(i, k - 1 - i)
                            for i in range(k)
                        )
                        assert direct == low(0, k) + cyc + err
                        target = (k + 1) * modulus
                        start_count = sum(target - x in whole for x in whole if x <= target)
                        assert start_count >= 2 * ordered_conv(blocks[0], blocks[k], modulus)
                    trials += 1
    print(f"block and paired-carry identities: {trials} cases passed")


def check_cyclic_fourier():
    # Numerical check of the exact cyclic identity hat(Q) = hat(1_B)^2.
    rng = Random(66008)
    cases = 0
    for modulus in range(2, 30):
        for _ in range(20):
            B = {x for x in range(modulus) if rng.randrange(3) == 0}
            counts = Counter((a + b) % modulus for a in B for b in B)
            for h in range(1, modulus):
                roots = [exp(-2j * pi * h * x / modulus) for x in range(modulus)]
                transform = sum(roots[x] for x in B)
                q_transform = sum(counts[t] * roots[t] for t in range(modulus))
                assert abs(q_transform - transform**2) < 1e-9 * max(1, len(B)**2)
                cases += 1
    print(f"cyclic Fourier convolution identity: {cases} cases passed")


def check_fractional_witness():
    # Build C=1-sqrt(1-D) from positive binomial coefficients, independently
    # of the claimed convolution identity, using exact rational arithmetic.
    N = 35
    D = [Fraction(0)] + [Fraction(1, j * (j + 1)) for j in range(1, N + 1)]
    power = [Fraction(1)] + [Fraction(0)] * N
    coeff = [Fraction(0)] * (N + 1)
    a = Fraction(1, 2)
    for k in range(1, N + 1):
        power = [sum((power[j] * D[n - j] for j in range(n + 1)), Fraction(0))
                 for n in range(N + 1)]
        coeff = [coeff[n] + a * power[n] for n in range(N + 1)]
        a *= Fraction(2 * k - 1, 2 * (k + 1))
    tail, B = Fraction(1), []
    for n in range(N + 1):
        tail -= coeff[n]
        B.append(tail)
    assert B[:4] == [Fraction(1), Fraction(3, 4), Fraction(61, 96), Fraction(217, 384)]
    assert all(Fraction(0) <= B[n + 1] <= B[n] <= 1 for n in range(N))
    for n in range(N + 1):
        conv = sum((B[j] * B[n - j] for j in range(n + 1)), Fraction(0))
        harmonic = sum((Fraction(1, j) for j in range(1, n + 2)), Fraction(0))
        assert conv == harmonic
    print(f"fractional harmonic convolution: {N + 1} exact coefficients passed")


def chi(a, p):
    z = pow(a % p, (p - 1) // 2, p)
    return -1 if z == p - 1 else z


def graph(p, gamma, alpha, beta):
    return [x + p * ((gamma * x * x + alpha * x + beta) % p) for x in range(p)]


def graph_character_formula(p, gamma, a, b, c, d, y):
    delta = (a - c) ** 2 - 8 * gamma * (b + d + 1)
    return (1 + chi(8 * gamma * y + delta, p)
            - int((y - b - d - 1) % p == 0)
            + int((y - b - d) % p == 0))


def check_graph_formula():
    rng = Random(66017)
    cases = 0
    for p in [3, 5, 7, 11, 17, 31, 101]:
        m = p * p
        for _ in range(12):
            gamma = rng.randrange(1, p)
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            ga, gb = graph(p, gamma, a, b), graph(p, gamma, c, d)
            counts = Counter((x + y) % m for x in ga for y in gb)
            assert max(counts.values()) <= 4
            for y in range(p):
                exact = graph_character_formula(p, gamma, a, b, c, d, y)
                assert counts[p * y] == exact, (p, gamma, a, b, c, d, y)
                cases += 1
    print(f"quadratic character/carry formula: {cases} residues passed")


def check_graph_union_exceptions():
    # Verify that outside the explicitly excluded residues the union really
    # has the positive-weight character expansion, despite graph overlaps.
    p, gamma = 1009, 1
    params = [(h, (h * h + 3 * h) % p) for h in range(1, 7)]
    graphs = [graph(p, gamma, a, b) for a, b in params]
    m = p * p
    exceptional = set()
    for a, b in params:
        for c, d in params:
            exceptional |= {(b + d) % p, (b + d + 1) % p}
    for i in range(len(graphs)):
        for j in range(i):
            intersection = set(graphs[i]) & set(graphs[j])
            assert len(intersection) <= 1
            for a in intersection:
                z = (-a) % p
                for partner in graphs:
                    residue = (a + partner[z]) % m
                    assert residue % p == 0
                    exceptional.add(residue // p)
    fibers = [{g[x] // p for g in graphs} for x in range(p)]
    actual = Counter()
    for x in range(p):
        for aa in fibers[x]:
            for bb in fibers[-x % p]:
                actual[(aa + bb + int(x != 0)) % p] += 1
    checked = 0
    for y in range(p):
        if y not in exceptional:
            expected = sum(
                graph_character_formula(p, gamma, a, b, c, d, y)
                for a, b in params for c, d in params
            )
            assert actual[y] == expected
            checked += 1
    assert checked > p // 2
    print(f"graph-union character expansion outside overlap exceptions: {checked} residues passed")


def check_variable_curvature_kernel():
    # Exact check of the no-carry/kernel identity in VariableCurvatureWindow.md.
    p, alpha, L, b = 23, 3, 3, 2
    sizes = [4, 3, 3, 2, 2, 2, 1, 1, 1]
    seeds = [0, 2, 1, 2, 0]
    shifts = [seeds[i // b] for i in range(len(sizes))]
    inv = [pow(alpha + h, -1, p) for h in range(sizes[0])]
    assert all((2 * alpha + h + g) % p for h in range(len(inv)) for g in range(len(inv)))
    parent, no_carry = {}, {}
    for h, ah in enumerate(inv):
        for g, ag in enumerate(inv):
            rc, nc = Counter(), Counter()
            for x in range(1, p):
                for y in range(1, p):
                    key = ((x + y) % p, (ah * x * x + ag * y * y) % p)
                    rc[key] += 1
                    if x + y < p:
                        nc[key] += 1
            assert rc[(0, 0)] == 0 and max(nc.values(), default=0) <= 2
            parent[h, g], no_carry[h, g] = rc, nc
    signs = [chi(alpha + h, p) for h in range(len(inv))]
    parent_checks = 0
    for aa in range(1, len(inv) + 1):
        for bb in range(1, len(inv) + 1):
            coeff = Counter()
            for h in range(aa):
                for g in range(bb):
                    coeff[h + g] += signs[h] * signs[g]
            for u in range(p):
                for v in range(p):
                    if (u, v) == (0, 0):
                        continue
                    actual = sum(parent[h, g][u, v] for h in range(aa) for g in range(bb))
                    full = aa * bb + sum(z * chi((2 * alpha + r) * v - u * u, p)
                                         for r, z in coeff.items())
                    assert abs(actual - full) <= aa + bb
                    parent_checks += 1
    print(f"varying-curvature parent character bound: {parent_checks} cases passed")
    blocks = [
        {x + p * ((inv[h] * x * x + shifts[i]) % p)
         for h in range(sizes[i]) for x in range(1, p)}
        for i in range(len(sizes))
    ]
    m = p * p
    checks = 0
    for k in range(1, len(sizes)):
        kernels = {}
        for i in range(k):
            j = k - 1 - i
            for h in range(sizes[i]):
                for g in range(sizes[j]):
                    kernels.setdefault((h, g), Counter())[shifts[i] + shifts[j]] += 1
        tv = sum(sum(abs(w[a] - w[a - 1]) for a in range(2 * L))
                 for w in kernels.values())
        W = sum(sizes[i] * sizes[k - 1 - i] for i in range(k))
        assert W == sum(sum(w.values()) for w in kernels.values())
        eps = 0.0
        for i in range(k):
            aa, bb = sizes[i], sizes[k - 1 - i]
            for u in range(p):
                for v in range(p):
                    if (u, v) != (0, 0):
                        actual = sum(parent[h, g][u, v] for h in range(aa) for g in range(bb))
                        eps = max(eps, abs(actual - aa * bb) / (aa * bb))
        for u in range(p):
            for v in range(p):
                t = u + p * v
                cyclic_sum = sum(cyclic_conv(blocks[i], blocks[k - 1 - i], m, t)
                                 for i in range(k))
                field_sum = 0
                correction = 0
                for i in range(k):
                    j = k - 1 - i
                    shift = shifts[i] + shifts[j]
                    for h in range(sizes[i]):
                        for g in range(sizes[j]):
                            field_sum += parent[h, g][u, (v - shift - 1) % p]
                            correction += (no_carry[h, g][u, (v - shift) % p]
                                           - no_carry[h, g][u, (v - shift - 1) % p])
                kernel_correction = sum(
                    (w[a] - w[a - 1]) * no_carry[h, g][u, (v - a) % p]
                    for (h, g), w in kernels.items() for a in range(2 * L)
                )
                assert cyclic_sum == field_sum + correction
                assert correction == kernel_correction
                assert abs(cyclic_sum - W) <= eps * W + 2.5 * tv + 1e-9
                checks += 1
    print(f"varying-curvature shifted-kernel identities and TV bound: {checks} cases passed")


def check_varying_curvature_prefix():
    # A finite sanity check for the separate equidistribution obstruction.
    p, s = 10007, 6
    gs = [graph(p, h, 2 * h, h * h + 3) for h in range(1, s + 1)]
    for i in range(s):
        for j in range(i):
            assert len(set(gs[i]) & set(gs[j])) <= 2
    B = set().union(*(set(g) for g in gs))
    lower = sum(2 * x < p * p for x in B)
    ratio = lower / len(B)
    assert abs(ratio - 0.5) < 0.02
    print(f"varying-curvature graph prefix: size={len(B)}, lower-half="
          f"{lower}, fraction={ratio:.6f} (not the required 1/sqrt(2))")


def check_explicit_hole():
    # At target block 10 every relevant pair of graph indices includes 1.
    p, gamma, target_block, T = 10007, 1, 10, 4
    assert all(p % d for d in range(2, isqrt(p) + 1))
    m = p * p
    counts = [floor(T / sqrt(i + 1)) for i in range(target_block + 1)]
    alphas = [None] + list(range(1, T + 1))
    betas = [None] + [(h * h + 3 * h) % p for h in range(1, T + 1)]
    pairs = set()
    for block_sum in [target_block - 1, target_block]:
        for i in range(block_sum + 1):
            j = block_sum - i
            for h in range(1, counts[i] + 1):
                for g in range(1, counts[j] + 1):
                    pairs.add(tuple(sorted((h, g))))
    discriminants = {
        ((alphas[h] - alphas[g]) ** 2 - 8 * gamma * (betas[h] + betas[g] + 1)) % p
        for h, g in pairs
    }

    exceptional = {(betas[h] + betas[g]) % p for h, g in pairs}
    d = len(discriminants)
    lower = p / 2**d - (d / 2) * sqrt(p) - d - len(exceptional)
    assert lower > 0  # the character-sum theorem itself guarantees a hole here
    y = next(
        y for y in range(p)
        if y not in exceptional and all(chi(8 * gamma * y + z, p) == -1
                                         for z in discriminants)
    )
    graphs = {h: graph(p, gamma, alphas[h], betas[h]) for h in range(1, T + 1)}
    for h, g in pairs:
        # Independently enumerate complementary low digits, including carry.
        qcount = sum((graphs[h][z] + graphs[g][(-z) % p]) % m == p * y
                     for z in range(p))
        assert qcount == 0
    whole = {
        i * m + z
        for i, s in enumerate(counts)
        for h in range(1, s + 1)
        for z in graphs[h]
    }
    target = target_block * m + p * y
    direct = sum(target - x in whole for x in whole if x <= target)
    assert direct == 0
    print(f"explicit nested-graph hole: p={p}, graph counts={counts}, "
          f"pairs={sorted(pairs)}, y={y}, n={target}, r(n)={direct}, "
          f"character lower bound={lower:.2f}")


def check_frozen_prefix_resonance():
    # Exact finite check only; the random-prefix existence proof is in the note.
    p, scale, block_index = 101, 10, 4
    modulus = p * p
    params = [(1, 3), (2, 9), (7, 4)]
    assert all((a + b) % p for a, _ in params for b, _ in params)
    graphs = [set(graph(p, a, 0, eta)[1:]) for a, eta in params]
    reflected = [{(-g) % modulus for g in gr} for gr in graphs]
    for (a, eta), actual in zip(params, reflected):
        formula = {x + p * ((-a * x * x - eta - 1) % p)
                   for x in range(1, p)}
        assert actual == formula
        assert max(Counter(h // p for h in actual).values()) <= 2
    for first in reflected:
        for second in reflected:
            pair_counts = Counter((x + y) % modulus for x in first for y in second)
            assert max(pair_counts.values()) <= 4
    G = set().union(*graphs)
    H = set().union(*reflected)
    assert 0 not in G and H == {modulus - g for g in G}
    # Quantile prefix has the correct square-root profile up to discretization.
    C0 = {m * m // (4 * scale * scale) for m in range(1, 2 * scale * p)}
    for numerator, denominator in [(1, 4), (1, 2), (3, 4), (1, 1)]:
        observed = sum(denominator * x < numerator * modulus for x in C0)
        expected = 2 * scale * p * sqrt(numerator / denominator)
        assert abs(observed - expected) <= 2 * scale * scale + 3
    C = C0 | H
    counts = Counter((x + y) % modulus for x in C for y in G)
    assert counts[0] == len(G)
    assert sum(counts.values()) == len(C) * len(G)
    whole = C | {block_index * modulus + g for g in G}
    target = (block_index + 1) * modulus
    direct = sum(target - x in whole for x in whole if x <= target)
    assert direct == 2 * len(G)
    print(f"frozen-prefix reflection: p={p}, graphs={len(graphs)}, "
          f"cross(0)={counts[0]}, cyclic mean={len(C)*len(G)/modulus:.2f}, "
          f"r({target})={direct}")

# Finite-field arithmetic in F_2[x]/(x^d + ...), for the compatibility checks.
def gf_mul(a, b, d, polynomial):
    q = 1 << d
    ans = 0
    while b:
        if b & 1:
            ans ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= polynomial
    return ans


def gf_pow(a, n, d, polynomial):
    out = 1
    while n:
        if n & 1:
            out = gf_mul(out, a, d, polynomial)
        a = gf_mul(a, a, d, polynomial)
        n >>= 1
    return out


def span(basis):
    values = {0}
    for b in basis:
        values |= {x ^ b for x in values}
    return values


def check_nested_binary_graph():
    d, polynomial = 4, 0b10011  # x^4+x+1
    field = range(1 << d)
    subfield = {x for x in field if gf_pow(x, 4, d, polynomial) == x}
    assert len(subfield) == 4
    basis = [1, min(subfield - {0, 1})]
    for x in field:
        if x not in span(basis):
            basis.append(x)
        if len(basis) == d:
            break
    coords = {}
    for mask in range(1 << d):
        val = 0
        for j, b in enumerate(basis):
            if mask >> j & 1:
                val ^= b
        assert val not in coords
        coords[val] = mask
    assert {x for x in field if coords[x] < 4} == subfield

    def interleave(x, y):
        xx, yy = coords[x], coords[y]
        return sum((2 * ((xx >> i) & 1) + ((yy >> i) & 1)) * 4**i
                   for i in range(d))

    T = {0, basis[1], basis[2], basis[3]}
    cube = lambda x: gf_pow(x, 3, d, polynomial)
    all_graphs = {interleave(x, cube(x) ^ beta) for x in field for beta in T}
    for k, K in [(2, subfield), (4, set(field))]:
        modulus, q = 4**k, 2**k
        exact_prefix = {z for z in all_graphs if z < modulus}
        direct_prefix = {interleave(x, cube(x) ^ beta) for x in K for beta in T & K}
        assert exact_prefix == direct_prefix
        assert len(exact_prefix) == q * len(T & K)
        assert sum(z < modulus // 2 for z in exact_prefix) * 2 == len(exact_prefix)
        print(f"nested binary graph: k={k}, prefix={len(exact_prefix)}, "
              f"lower-half={len(exact_prefix)//2} (exactly half)")


def check_singer_and_m_sequences():
    # F_64 contains F_8 and F_4.  x^6+x+1 is irreducible and primitive.
    d, polynomial = 6, 0b1000011
    field_size = 1 << d
    generators = [g for g in range(2, field_size)
                  if len({gf_pow(g, n, d, polynomial) for n in range(63)}) == 63]
    assert generators
    g = generators[0]
    trace = lambda x, degree, step: _trace(x, degree, step, d, polynomial)
    # G_2 has order 7; G_4 has order 21.  Inclusion multiplies exponents by 9.
    D2 = {n for n in range(7) if trace(gf_pow(g, 9 * n, d, polynomial), 3, 1) == 0}
    D4 = {n for n in range(21) if trace(gf_pow(g, n, d, polynomial), 3, 2) == 0}
    image = {(9 * n) % 21 for n in range(7)}
    assert D4 & image == {(9 * n) % 21 for n in D2}
    assert len(D2) == 3 and len(D4) == 5
    for D, v in [(D2, 7), (D4, 21)]:
        diff = Counter((x - y) % v for x in D for y in D)
        assert diff[0] == len(D) and all(diff[i] == 1 for i in range(1, v))
    # Absolute trace restriction: extension degree 3 is odd, 2 is even.
    for k, r in [(2, 3), (3, 2)]:
        sub = [x for x in range(field_size) if gf_pow(x, 1 << k, d, polynomial) == x]
        assert len(sub) == 1 << k
        for x in sub:
            assert trace(x, d, 1) == (trace(x, k, 1) if r % 2 else 0)
    print(f"Singer nesting and odd/even trace decimation: passed (D2={sorted(D2)}, "
          f"D4={sorted(D4)}, injection n -> 9n mod 21)")


def _trace(x, terms, step, d, polynomial):
    out = 0
    for i in range(terms):
        out ^= gf_pow(x, 1 << (step * i), d, polynomial)
    return out


def main():
    check_block_decomposition()
    check_cyclic_fourier()
    check_fractional_witness()
    check_graph_formula()
    check_graph_union_exceptions()
    check_variable_curvature_kernel()
    check_varying_curvature_prefix()
    check_explicit_hole()
    check_frozen_prefix_resonance()
    check_nested_binary_graph()
    check_singer_and_m_sequences()


if __name__ == '__main__':
    main()
