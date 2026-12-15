#!/usr/bin/env python3
"""Optimizer-free falsification checks for HeavyResolution184ResearchSubcubes.md.

All displayed cube cycles are literal, and loads use exact integers/Fractions.
The general even-hypercube Hamilton decomposition is an external theorem; the
finite integral templates imported below are checked on their actual edges.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, exp, e
from random import Random

import networkx as nx
import Amplification184Verify as av


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(C):
    assert len(C) >= 3 and len(set(C)) == len(C)
    return tuple(edge(C[i], C[(i + 1) % len(C)]) for i in range(len(C)))


def ceil_log2(x):
    x = F(x)
    assert x > 0
    p, k = F(1), 0
    while p < x:
        p *= 2
        k += 1
    return k


def cube_edges(k):
    return {edge(v, v ^ (1 << j)) for v in range(1 << k) for j in range(k)}


def rotate_bits(x, k, r):
    mask = (1 << k) - 1
    return ((x << r) | (x >> (k - r))) & mask


def gray_orbit(k):
    """Translations and cyclic coordinate shifts of one cyclic Gray code."""
    base = tuple(t ^ (t >> 1) for t in range(1 << k))
    assert set(base) == set(range(1 << k))
    return tuple(tuple(rotate_bits(x, k, r) ^ shift for x in base)
                 for r in range(k) for shift in range(1 << k))


def verify_gray_orbits():
    count, total_inc = 0, 0
    for k in range(2, 9):
        E = cube_edges(k)
        orbit = gray_orbit(k)
        counts = Counter()
        for C in orbit:
            assert len(C) == 1 << k and len(set(C)) == 1 << k
            es = cycle_edges(C)
            assert set(es) <= E
            counts.update(es)
            total_inc += len(es)
        # Every occurrence has coefficient 1/2^(k+1).
        assert counts == {ed: 1 << (k + 1) for ed in E}
        count += len(orbit)
    print(f'Gray subcubes: {count} actual Hamilton-cycle occurrences in '
          f'dimensions 2..8; {total_inc} edge incidences and exact loads checked.')


def hypersimplex_distribution(a):
    """Exact pair-splitting proof of the hypersimplex representation."""
    a = tuple(map(F, a))
    assert all(0 <= x <= 1 for x in a)
    assert sum(a).denominator == 1
    out = defaultdict(F)

    def rec(x, weight):
        frac = [i for i, z in enumerate(x) if 0 < z < 1]
        if not frac:
            out[tuple(i for i, z in enumerate(x) if z == 1)] += weight
            return
        assert len(frac) >= 2
        i, j = frac[:2]
        plus = min(1 - x[i], x[j])
        minus = min(x[i], 1 - x[j])
        up, down = list(x), list(x)
        up[i] += plus; up[j] -= plus
        down[i] -= minus; down[j] += minus
        rec(tuple(up), weight * minus / (plus + minus))
        rec(tuple(down), weight * plus / (plus + minus))

    rec(a, F(1))
    assert sum(out.values()) == 1
    assert all(len(S) == int(sum(a)) and wt > 0 for S, wt in out.items())
    assert all(sum(wt for S, wt in out.items() if i in S) == a[i]
               for i in range(len(a)))
    return out


def verify_hypersimplices():
    rng, cases, boundary, odd = Random(184_2026), 0, 0, 0
    for _ in range(1800):
        h = rng.randrange(2, 9)
        ds = [rng.randrange(1, 8) for _ in range(h)]
        D = sum(ds)
        k = rng.randrange(2, h + 1)
        if k * max(ds) > D:
            continue
        a = [F(k * d, D) for d in ds]
        mu = hypersimplex_distribution(a)
        assert all(sum(F(D, k) * wt for S, wt in mu.items() if i in S) == ds[i]
                   for i in range(h))
        cases += 1
        boundary += any(x == 1 for x in a)
        odd += k % 2
    assert cases > 250 and boundary and odd
    print(f'Hypersimplices: {cases} exact unequal-degree rational selections; '
          f'{boundary} boundary cases and {odd} odd cube dimensions.')


def bridged_cubic():
    G = nx.Graph()
    G.add_nodes_from(range(16))
    for a in (1, 6, 11):
        u, v, w, x, z = range(a, a + 5)
        G.add_edges_from(ed for ed in combinations((u, v, w, x), 2)
                         if ed != (u, v))
        G.add_edges_from(((u, z), (v, z), (0, z)))
    assert G.number_of_edges() == 24 and {d for _, d in G.degree()} == {3}
    assert nx.is_connected(G)
    bridges = {edge(*ed) for ed in nx.bridges(G)}
    assert bridges == {edge(0, 5), edge(0, 10), edge(0, 15)}
    H = G.copy(); H.remove_node(0)
    assert sorted(map(len, nx.connected_components(H))) == [5, 5, 5]
    assert len(nx.max_weight_matching(G, maxcardinality=True)) == 7
    cycles = list(nx.simple_cycles(G))
    assert max(map(len, cycles)) == 5
    print(f'Bridged cubic seed: n=16, m=24, {len(cycles)} simple cycles of '
          'length at most 5, three bridges, maximum matching 7 < 8.')
    return G


def host_edges(Factor, bits):
    """F square K2^bits, encoded by |F|*bit_string + F_vertex."""
    f = len(Factor)
    assert set(Factor) == set(range(f))
    N = 1 << bits
    out = {}
    for b in range(N):
        for u, v in Factor.edges():
            out[edge(f * b + u, f * b + v)] = 0
    for b in range(N):
        for j in range(bits):
            if not (b >> j) & 1:
                for u in Factor:
                    out[edge(f * b + u, f * (b | (1 << j)) + u)] = j + 1
    assert len(out) == N * Factor.number_of_edges() + f * bits * N // 2
    return out


def bit_patterns(indices):
    return tuple(sum(((a >> j) & 1) << b for j, b in enumerate(indices))
                 for a in range(1 << len(indices)))


def verify_literal_fractional(Factor):
    """Materialize all 602112 heavy cycles in F square K2^7 at c=4/5."""
    bits, k, D, den = 7, 3, 10, 1680
    assert 2 ** k == 8 and 3 * max(3, 1) <= D
    E = host_edges(Factor, bits)
    assert len(E) == 10240
    local_cycles = tuple(cycle_edges(C) for C in gray_orbit(k))
    assert len(local_cycles) == 24
    localE = sorted(cube_edges(k))
    loads = Counter()
    occurrences = cubes_in = cubes_out = 0
    signed_total = 0

    # mu(S)=3/70 if the cubic coordinate is selected; 1/350 otherwise.
    # Multiplying the cube partition gives cycle coefficients 1/336 and
    # 1/1680 respectively.  Numerators below use common denominator 1680.
    mu_in, mu_out = F(3, 70), F(1, 350)
    assert 21 * mu_in + 35 * mu_out == 1
    assert 21 * mu_in == F(9, 10)
    assert 6 * mu_in + 15 * mu_out == F(3, 10)
    assert F(D, k) * mu_in / 3 / 16 == F(1, 336)
    assert F(D, k) * mu_out / 16 == F(1, 1680)

    def accumulate(vmap, mult, h_selected):
        nonlocal occurrences, signed_total
        assert len(vmap) == len(set(vmap)) == 8
        mapped = {ed: edge(vmap[ed[0]], vmap[ed[1]]) for ed in localE}
        assert all(ed in E for ed in mapped.values())
        assert sum(E[ed] == 0 for ed in mapped.values()) == (4 if h_selected else 0)
        for Cedges in local_cycles:
            assert len(Cedges) == 8 and len(set(Cedges)) == 8
            signed = 0
            for loc in Cedges:
                ed = mapped[loc]
                loads[ed] += mult
                signed += 1 if E[ed] == 0 else -15
            assert signed <= 0
            signed_total += mult * signed
            occurrences += 1

    for selected in combinations(range(bits), 2):
        outside = tuple(j for j in range(bits) if j not in selected)
        for u, v in sorted(map(lambda ed: edge(*ed), Factor.edges())):
            for frozen in bit_patterns(outside):
                vmap = []
                for x in range(8):
                    b = frozen | (((x >> 1) & 1) << selected[0]) | (((x >> 2) & 1) << selected[1])
                    vmap.append(16 * b + ((u, v)[x & 1]))
                accumulate(vmap, 5, True)
                cubes_in += 1
    for selected in combinations(range(bits), 3):
        outside = tuple(j for j in range(bits) if j not in selected)
        for u in Factor:
            for frozen in bit_patterns(outside):
                vmap = []
                for x in range(8):
                    b = frozen | sum(((x >> j) & 1) << bit for j, bit in enumerate(selected))
                    vmap.append(16 * b + u)
                accumulate(vmap, 1, False)
                cubes_out += 1
    assert (cubes_in, cubes_out, occurrences) == (16128, 8960, 602112)
    assert loads == {ed: den for ed in E}
    # Signed values +1 on the bridged-factor axes, -15 on the seven bit axes.
    # Any simple heavy cycle uses a bit edge, and each intervening factor path
    # has at most 15 edges; hence this is feasible on ALL heavy cycles.
    # It may be homogeneously scaled to arbitrarily weak negative entries.
    total_y = sum(1 if axis == 0 else -15 for axis in E.values())
    assert total_y == -104448 and signed_total == den * total_y
    assert F(15, 10 ** 30) < F(1, 10 ** 20)
    print(f'Literal bridged product: {cubes_in + cubes_out} actual cubes, '
          f'{occurrences} actual 8-cycles, all {len(E)} original edges load 1 '
          f'with denominator {den}; unequal-degree hypersimplex and '
          'arbitrarily weak signed cancellation checked.')


def balanced_edge_colors(G):
    deg = {d for _, d in G.degree()}
    assert deg and min(deg) >= 1
    delta = max(deg)
    q = min(2 * delta - 1, G.number_of_edges())
    colors, used = {}, {v: set() for v in G}
    for u, v in sorted(edge(*ed) for ed in G.edges()):
        c = next(j for j in range(q) if j not in used[u] and j not in used[v])
        colors[u, v] = c
        used[u].add(c); used[v].add(c)
    swaps = 0
    while True:
        sizes = [sum(c == j for c in colors.values()) for j in range(q)]
        big, small = max(range(q), key=lambda j: sizes[j]), min(range(q), key=lambda j: sizes[j])
        if sizes[big] - sizes[small] <= 1:
            break
        H = nx.Graph()
        H.add_edges_from(ed for ed, c in colors.items() if c in (big, small))
        for nodes in nx.connected_components(H):
            es = list(H.subgraph(nodes).edges())
            nbig = sum(colors[edge(*ed)] == big for ed in es)
            nsmall = len(es) - nbig
            if nbig == nsmall + 1:
                for ed in es:
                    ed = edge(*ed)
                    colors[ed] = small if colors[ed] == big else big
                swaps += 1
                break
        else:
            raise AssertionError('No augmenting alternating color component')
    classes = [{ed for ed, c in colors.items() if c == j} for j in range(q)]
    assert max(map(len, classes)) - min(map(len, classes)) <= 1
    assert set().union(*classes) == {edge(*ed) for ed in G.edges()}
    assert sum(map(len, classes)) == G.number_of_edges()
    for M in classes:
        vs = [v for ed in M for v in ed]
        assert len(vs) == len(set(vs))
        assert F(len(vs), len(G)) >= F(1, 2 * q) >= F(1, 2 * (2 * delta - 1))
        if len(deg) == 1:
            d = delta
            assert q == 2 * d - 1
            assert F(len(vs), len(G)) >= F(d, 2 * q) > F(1, 4)
    return classes, swaps


def verify_colorings(seed):
    rng = Random(184_762)
    graphs = [seed, nx.petersen_graph()] + [nx.cycle_graph(n) for n in (3, 5, 7, 9)]
    graphs += [nx.complete_graph(n) for n in range(3, 10)]
    for _ in range(220):
        n = rng.randrange(4, 25)
        d = rng.randrange(1, min(n - 1, 9) + 1)
        if n * d % 2:
            continue
        graphs.append(nx.random_regular_graph(d, n, seed=rng.randrange(1 << 30)))
    irregular = [nx.star_graph(d) for d in range(2, 11)]
    irregular += [nx.path_graph(n) for n in range(3, 14)]
    irregular += [nx.disjoint_union(nx.path_graph(5), nx.complete_graph(4))]
    for _ in range(220):
        n = rng.randrange(4, 25)
        G = nx.gnp_random_graph(n, rng.uniform(0.12, 0.9), seed=rng.randrange(1 << 30))
        deg = {d for _, d in G.degree()}
        if min(deg) and len(deg) > 1:
            irregular.append(G)
    swaps = 0
    for G in graphs:
        colors, s = balanced_edge_colors(G)
        swaps += s
        assert len(colors) == 2 * next(iter(dict(G.degree()).values())) - 1
    for G in irregular:
        colors, s = balanced_edge_colors(G)
        swaps += s
        delta = max(d for _, d in G.degree())
        assert len(colors) == min(2 * delta - 1, G.number_of_edges())
    assert swaps > 0
    print(f'Equitable matchings: {len(graphs)} regular and {len(irregular)} '
          f'nonregular graphs, {swaps} alternating recolorings; all proper '
          'classes satisfy their stated vertex-coverage bounds.')


def schedule_counts(qs, K):
    assert all(1 <= q <= K for q in qs)
    slots = [[] for _ in range(K)]
    cursor = 0
    for i, q in enumerate(qs):
        for color in range(q):
            slots[(cursor + color) % K].append((i, color))
        cursor += q
    assert cursor == sum(qs)
    assert max(map(len, slots)) - min(map(len, slots)) <= 1
    assert all(len({i for i, _ in slot}) == len(slot) for slot in slots)
    return slots


def schedule(ds):
    K = 2 * max(ds) - 1
    return schedule_counts([2 * d - 1 for d in ds], K)


def binomial_lower_tail(g, k):
    return F(sum(comb(g, j) * 3 ** (g - j) for j in range(k + 1)), 4 ** g)


def verify_scheduling():
    rng = Random(184_365)
    cases = good = 0
    for _ in range(3000):
        h, B = rng.randrange(2, 500), rng.randrange(1, 9)
        ds = [rng.randrange(1, B + 1) for _ in range(h)]
        slots = schedule(ds)
        D, K = sum(ds), len(slots)
        c = rng.choice((F(1, 10), F(1, 2), F(1), F(5, 2)))
        k = max(2, ceil_log2(c * D))
        assert min(map(len, slots)) == (2 * D - h) // K
        if min(map(len, slots)) >= 8 * k:
            assert k * max(ds) <= D
            assert all(len(s) >= 8 * k for s in slots)
            good += 1
        cases += 1
    assert good > 0
    tails = 0
    for g in range(16, 1001, 7):
        for k in (2, max(2, g // 16), g // 8):
            p = binomial_lower_tail(g, k)
            assert float(p) <= exp(-g / 32) * (1 + 1e-12)
            assert k * float(p) <= 4 / e + 1e-12
            tails += 1
    for h in range(64, 100001):
        k = max(2, ceil_log2(3 * h))
        assert h >= 8 * k
    print(f'Integral scheduling: {cases} degree sequences, {good} with '
          f'the theorem hypothesis; {tails} exact binomial tails and the '
          'cubic h>=64 numerical claim checked.')


def verify_nonregular_scheduling():
    rng, cases, good = Random(184_992), 0, 0
    for _ in range(1000):
        h, B = rng.randrange(4, 1800), rng.randrange(1, 5)
        deltas = [rng.randrange(1, B + 1) for _ in range(h)]
        # With no isolates, m_i>=Delta_i, so these include all possible q_i.
        qs = [rng.randrange(d, 2 * d) for d in deltas]
        K, A = 2 * B - 1, sum(deltas)
        slots = schedule_counts(qs, K)
        c = rng.choice((F(1, 2), F(1), F(3, 2)))
        L = max(2, ceil_log2(c * A))
        assert min(map(len, slots)) == sum(qs) // K
        if min(map(len, slots)) >= 4 * K * L:
            assert all(len(slot) >= 4 * K * L for slot in slots)
            assert 2 ** L >= c * A
            good += 1
        cases += 1
    assert good > 0
    tails = 0
    for K in (1, 3, 5, 7, 11):
        for L in range(2, 8):
            for g in (4 * K * L, 5 * K * L):
                p = F(sum(comb(g, j) * (2 * K - 1) ** (g - j)
                          for j in range(L + 1)), (2 * K) ** g)
                assert float(p) <= exp(-g / (16 * K)) * (1 + 1e-12)
                assert L * float(p) <= 4 / e + 1e-12
                tails += 1
    # Isolated factor vertices split the product into actual graph components;
    # taking a component never changes its original product degrees.
    A = nx.disjoint_union(nx.path_graph(3), nx.empty_graph(2))
    B = nx.disjoint_union(nx.cycle_graph(4), nx.empty_graph(1))
    H = nx.cartesian_product(nx.cartesian_product(A, B), nx.complete_graph(2))
    components = list(nx.connected_components(H))
    expected_sizes = sorted(len(a) * len(b) * 2
                            for a in nx.connected_components(A)
                            for b in nx.connected_components(B))
    assert sorted(map(len, components)) == expected_sizes
    assert all(H.subgraph(V).degree(v) == H.degree(v) for V in components for v in V)
    print(f'Nonregular scheduling: {cases} token lists, {good} with the '
          f'theorem hypothesis, {tails} exact tail cases; {len(components)} '
          'product components including isolated coordinates checked.')


def verify_exact_amplification():
    """Literal K4 x Q_h instances of the unbounded-base theorem."""
    H = nx.complete_graph(4)
    rim = (0, 1, 3, 2)  # binary labels give the 4-cycle 0,1,2,3
    matching = ((0, 2), (1, 3))
    q6, q4 = av.hamilton_cube_cycles(6), av.hamilton_cube_cycles(4)
    records = []
    for h in (8, 9):
        n, D = 4 * (1 << h), h + 3
        keven = 2 * max(1, (ceil_log2(D) + 1) // 2)
        assert keven == 4 and h >= 2 * keven
        E = host_edges(H, h)
        cycles, rest = [], set()
        # The K4 2-factor and the first four bit axes form Q6 components.
        for frozen in range(1 << (h - 4)):
            for C in q6:
                cycles.append(tuple(4 * ((frozen << 4) | (x >> 2)) + rim[x & 3]
                                    for x in C))
        if D % 2 == 0:
            # The K4 perfect matching plus the five remaining bit axes is Q6.
            assert h == 9
            for low in range(16):
                for u, v in matching:
                    for C in q6:
                        cycles.append(tuple(4 * (low | ((x >> 1) << 4)) + (u, v)[x & 1]
                                            for x in C))
        else:
            # Odd Q5: leave the K4 matching and decompose Q4 bit components.
            assert h == 8
            rest = {edge(4 * b + u, 4 * b + v)
                    for b in range(1 << h) for u, v in matching}
            for low in range(16):
                for u in range(4):
                    for C in q4:
                        cycles.append(tuple(4 * (low | (x << 4)) + u for x in C))
        counts = Counter()
        for C in cycles:
            es = cycle_edges(C)
            assert set(es) <= set(E) and F(len(C), D) >= 1
            counts.update(es)
        assert counts == {ed: 1 for ed in E if ed not in rest}
        assert len(rest) == (0 if D % 2 == 0 else n // 2)
        if rest:
            assert all(sum(v in ed for ed in rest) == 1 for v in range(n))
        assert F(4, D) < 1  # all K4-cell cycles are 1-light
        records.append((h, n, D, len(cycles), len(rest)))
    assert records == [(8, 1024, 11, 176, 512), (9, 2048, 12, 192, 0)]
    rng, checks = Random(184_714), 0
    for _ in range(3000):
        ds = [rng.randrange(1, 16) for _ in range(rng.randrange(1, 10))]
        h = rng.randrange(4, 3000)
        D, R = h + sum(ds), sum(d // 2 for d in ds)
        c = rng.choice((F(1, 5), F(1), F(3, 2)))
        k = 2 * max(1, (ceil_log2(c * D) + 1) // 2)
        if h < (R + 1) * k:
            continue
        t = sum(d % 2 for d in ds)
        q = h - R * k + t
        assert q >= k and (q - (q % 2)) >= k
        assert q % 2 == D % 2 and 2 ** k >= c * D
        groups = [set(range(j * k, (j + 1) * k)) for j in range(R)]
        assert sum(map(len, groups)) == len(set().union(*groups)) if groups else R == 0
        checks += 1
    assert checks > 1000
    print(f'Exact K4 amplification (h,n,D,cycles,remainder): {records}; '
          f'{checks} unbounded-base scheduling/parity cases checked.')


def verify_star_powers():
    # Each K_1,3 color is a single edge, active with probability 1/2.
    # The expectation is exact; this does not enumerate the enormous host.
    coefficients = []
    for h in (400, 512, 1000):
        L = max(2, ceil_log2(3 * h))
        slots = schedule_counts([3] * h, 5)
        assert min(map(len, slots)) >= 20 * L
        rem = F(0)
        for slot in slots:
            g = len(slot)
            # Bad q<=L leaves q incidences; good odd q leaves one.
            numerator = (1 << (g - 1)) + sum((j - (j % 2)) * comb(g, j)
                                             for j in range(L + 1))
            rem += F(numerator, 1 << g) / 2
        assert rem < 2 and float(rem) < F(5, 4) + 2 / e
        coefficients.append((h, float(rem)))
    for h in range(400, 10001):
        L = max(2, ceil_log2(3 * h))
        assert 3 * h // 5 >= 20 * L
    print(f'Nonregular star powers: exact-rational remainder/n expectations '
          f'(displayed rounded) for h=400,512,1000 are {coefficients}; '
          'the h>=400 slot inequality was checked to 10000.')


def verify_even_cube_integral_templates():
    checks = 0
    for q in range(2, 8):
        E = cube_edges(q)
        if q % 2 == 0:
            cycles = [tuple(C) for C in av.hamilton_cube_cycles(q)]
            rest = set()
        else:
            inner = av.hamilton_cube_cycles(q - 1)
            cycles = [tuple(x | (layer << (q - 1)) for x in C)
                      for layer in (0, 1) for C in inner]
            rest = {edge(x, x | (1 << (q - 1))) for x in range(1 << (q - 1))}
        assert all(len(C) == (1 << (q if q % 2 == 0 else q - 1)) for C in cycles)
        counts = Counter(ed for C in cycles for ed in cycle_edges(C))
        assert set(counts).isdisjoint(rest)
        assert counts == {ed: 1 for ed in E - rest}
        if q % 2:
            assert len(rest) == 1 << (q - 1)
            assert all(sum(v in ed for ed in rest) == 1 for v in range(1 << q))
        checks += len(cycles)
    print(f'Integral cube templates: {checks} literal Hamilton cycles in '
          'dimensions 2..7; odd-dimensional matching remainders checked.')


def pack_small_matching_groups(Factor, bits, threshold):
    """Literal integral packing when the scheduled groups have size <=3."""
    f, k = len(Factor), 2
    n, expected = f * (1 << bits), host_edges(Factor, bits)
    classes, _ = balanced_edge_colors(Factor)
    bridges = {edge(*ed) for ed in nx.bridges(Factor)}
    classes.sort(key=lambda M: (not bool(M & bridges), -len(M), sorted(M)))
    K = 2 * max(d for _, d in Factor.degree()) - 1
    slots = schedule_counts([len(classes)] + [1] * bits, K)
    assert max(map(len, slots)) <= 3
    covered, predicted_rest, cycles = Counter(), set(), []
    for slot in slots:
        axes = {i for i, _ in slot}
        Hj = nx.Graph(); Hj.add_nodes_from(range(n))
        slot_edges = set()
        for axis, color in slot:
            if axis == 0:
                for b in range(1 << bits):
                    for u, v in classes[color]:
                        slot_edges.add(edge(f * b + u, f * b + v))
            else:
                bit = axis - 1
                for b in range(1 << bits):
                    if not (b >> bit) & 1:
                        for u in Factor:
                            slot_edges.add(edge(f * b + u, f * (b | (1 << bit)) + u))
        assert all(expected[ed] in axes for ed in slot_edges)
        Hj.add_edges_from(slot_edges)
        for nodes in nx.connected_components(Hj):
            J = Hj.subgraph(nodes).copy()
            degrees = {d for _, d in J.degree()}
            assert len(degrees) == 1
            q = degrees.pop()
            assert len(nodes) == 1 << q and q <= 3
            if q <= k:
                predicted_rest.update(edge(*ed) for ed in J.edges())
                continue
            assert q == 3
            active_axes = {expected[edge(*ed)] for ed in J.edges()}
            # Discard a bit direction rather than the bridged factor direction.
            lost_axis = min(a for a in active_axes if a != 0)
            lost = {edge(*ed) for ed in J.edges() if expected[edge(*ed)] == lost_axis}
            predicted_rest.update(lost)
            J.remove_edges_from(lost)
            for V in nx.connected_components(J):
                Q = J.subgraph(V)
                assert len(V) == 4 and all(d == 2 for _, d in Q.degree())
                start = min(V); C = [start]; prev, cur = None, start
                while True:
                    neighbors = sorted(Q.neighbors(cur))
                    nxt = neighbors[0] if neighbors[0] != prev else neighbors[1]
                    if nxt == start:
                        break
                    C.append(nxt); prev, cur = cur, nxt
                assert len(C) == 4 and len(set(C)) == 4
                covered.update(cycle_edges(C))
                cycles.append(tuple(C))
    assert all(count == 1 for count in covered.values())
    assert set(covered) <= set(expected)
    rest = set(expected) - set(covered)
    assert rest == predicted_rest
    original_degree = Counter(v for ed in expected for v in ed)
    assert all(sum((F(1, original_degree[v]) for v in C), F(0)) >= threshold for C in cycles)
    assert any(expected[ed] == 0 and edge(ed[0] % f, ed[1] % f) in bridges
               for ed in covered)
    deg_rest = Counter(v for ed in rest for v in ed)
    if all(original_degree[v] % 2 == 0 for v in range(n)):
        assert all(deg_rest[v] % 2 == 0 for v in range(n))
    return n, original_degree, cycles, rest


def verify_integral_bridged_host(Factor):
    n, degrees, cycles, rest = pack_small_matching_groups(Factor, 7, F(2, 5))
    assert {degrees[v] for v in range(n)} == {10}
    print(f'Literal integral bridged host: n={n}, D=10, {len(cycles)} '
          f'edge-disjoint 2/5-heavy 4-cycles, {len(rest)} uncovered edges; '
          'factor bridge lifts are packed and the remainder is even.')


def verify_integral_nonregular_host():
    Factor = nx.star_graph(3)
    n, degrees, cycles, rest = pack_small_matching_groups(Factor, 11, F(2, 7))
    assert n == 8192 and {degrees[v] for v in range(n)} == {12, 14}
    assert all(degrees[v] % 2 == 0 for v in range(n))
    print(f'Literal integral nonregular host K_1,3 x Q_11: n={n}, '
          f'original degrees 12/14, {len(cycles)} edge-disjoint '
          f'2/7-heavy 4-cycles, {len(rest)} uncovered edges; '
          'star bridge lifts are packed and the remainder is even.')


def main():
    verify_gray_orbits()
    verify_hypersimplices()
    Factor = bridged_cubic()
    verify_literal_fractional(Factor)
    verify_colorings(Factor)
    verify_scheduling()
    verify_nonregular_scheduling()
    verify_exact_amplification()
    verify_star_powers()
    verify_even_cube_integral_templates()
    verify_integral_bridged_host(Factor)
    verify_integral_nonregular_host()
    print('All subcube, signed-load, balanced-color, and integral-switch checks '
          'passed; no universal small-c theorem is asserted.')


if __name__ == '__main__':
    main()
