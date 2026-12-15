#!/usr/bin/env python3
"""Finite, exact checks for Bootstrap184Research.md (standard library only).

The mathematical proofs, including the infinite bounds and use of the CFS,
GGKO, and anchored-core inputs, are in the note.  This checker never infers an
infinite theorem from finite examples and never uses solver infeasibility.
Run from /workspace/leanproject:
    python3 Submission/Bootstrap184ResearchVerify.py
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, gcd


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    out = [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]
    assert len(set(out)) == len(out)
    return out


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p), p
    return [edge(p[i], p[i + 1]) for i in range(len(p) - 1)]


def check_partition(edges, cycles, singles=()):
    seen = Counter(e for c in cycles for e in cycle_edges(c))
    seen.update(edge(*e) for e in singles)
    assert seen == Counter({e: 1 for e in edges}), (
        'partition mismatch', len(edges), len(seen),
        list(set(edges) - set(seen))[:8], list(set(seen) - set(edges))[:8])


def degrees(n, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return d


def all_labeled_graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield {e for i, e in enumerate(pairs) if mask >> i & 1}


def boolean_power(m, E, t, which):
    words = list(product(range(m), repeat=t))
    def adjacent(x, y):
        count = sum(x[i] != y[i] and edge(x[i], y[i]) in E
                    for i in range(t))
        return count != 0 if which == 'or' else count % 2 == 1
    out = {(i, j) for i, j in combinations(range(len(words)), 2)
           if adjacent(words[i], words[j])}
    return words, out


def verify_boolean_products():
    cases = 0
    for m in range(1, 6):
        for E in all_labeled_graphs(m):
            base_d = degrees(m, E)
            odd = sum(d % 2 == 1 for d in base_d)
            even = m - odd
            exponents = (1, 2, 3) if m <= 4 else (1, 2)
            for t in exponents:
                N = m ** t
                for which in ('or', 'xor'):
                    words, out = boolean_power(m, E, t, which)
                    actual = degrees(N, out)
                    for i, x in enumerate(words):
                        p_or = 1
                        p_xor = 1
                        for v in x:
                            p_or *= m - base_d[v]
                            p_xor *= m - 2 * base_d[v]
                        want = N - p_or if which == 'or' else (N - p_xor) // 2
                        if which == 'xor':
                            assert (N - p_xor) % 2 == 0
                        assert actual[i] == want
                        active = any(base_d[v] for v in x)
                        assert (actual[i] != 0) == active
                        if active:
                            assert m * actual[i] >= N
                    p = sum(d & 1 for d in actual)
                    if which == 'or':
                        expected_p = odd ** t if m % 2 == 0 else N - even ** t
                    elif m % 2 == 1:
                        assert (N - (even - odd) ** t) % 2 == 0
                        expected_p = (N - (even - odd) ** t) // 2
                    else:
                        expected_p = odd if t == 1 else 0
                    assert p == expected_p
                    if which == 'or':
                        assert 2 * len(out) == N * N - (m * m - 2 * len(E)) ** t
                    else:
                        numerator = N * N - (m * m - 4 * len(E)) ** t
                        assert numerator % 4 == 0 and len(out) == numerator // 4
                        if E and 0 in base_d:
                            D = max(base_d)
                            if 2 * D >= m:
                                assert m * max(actual) == D * N
                            else:
                                assert 2 * max(actual) == N - (m - 2 * D) ** t
                    cases += 1
    print(f'Boolean power degree/isolate/parity identities: {cases} cases, '
          'all labelled bases through 5 vertices')


def verify_isolated_max_degree_algebra():
    # Test the product extremum with every integer degree between 0 and D
    # allowed.  The values 0 and D are guaranteed in an isolate-bearing
    # seed with maximum degree D, regardless of the other seed degrees.
    checks = 0
    for m in range(3, 31):
        for D in range(1, m - 1):
            factors = [m - 2 * d for d in range(D + 1)]
            lo = hi = 1
            for t in range(1, 13):
                products = [x * a for x in (lo, hi) for a in factors]
                lo, hi = min(products), max(products)
                expected = ((m - 2 * D) * m ** (t - 1) if 2 * D >= m
                            else (m - 2 * D) ** t)
                assert lo == expected
                checks += 1
    assert checks == 4872
    print(f'Isolated-seed XOR maximum-degree product extremum: {checks} '
          'exact integer checks')


def verify_mixed_factors():
    factors = [(m, E) for m in range(1, 4) for E in all_labeled_graphs(m)]
    cases = 0
    for Fs in product(factors, repeat=3):
        ns = [m for m, _ in Fs]
        ds = [degrees(m, E) for m, E in Fs]
        words = list(product(*(range(m) for m in ns)))
        N = len(words)
        M = max(ns)
        for which in ('or', 'xor'):
            out = set()
            for i, j in combinations(range(N), 2):
                x, y = words[i], words[j]
                bits = [x[k] != y[k] and edge(x[k], y[k]) in Fs[k][1]
                        for k in range(3)]
                if (any(bits) if which == 'or' else sum(bits) % 2 == 1):
                    out.add((i, j))
            actual = degrees(N, out)
            for i, x in enumerate(words):
                por = pxor = 1
                for k in range(3):
                    por *= ns[k] - ds[k][x[k]]
                    pxor *= ns[k] - 2 * ds[k][x[k]]
                expected = N - por if which == 'or' else (N - pxor) // 2
                assert actual[i] == expected
                active_count = sum(ds[k][x[k]] > 0 for k in range(3))
                assert (actual[i] != 0) == (active_count > 0)
                if active_count:
                    assert M * actual[i] >= N
                # A word with at least M active coordinates has the
                # uniform good-core degree, even with varying factors.
                if active_count >= M:
                    if which == 'or':
                        assert 2 * actual[i] > N
                    else:
                        assert 3 * actual[i] > N
                # Here t=3>=M, so this also tests the isolate-free
                # minimum-degree corollary word by word.
                if all(all(d) for d in ds):
                    if which == 'or':
                        assert 2 * actual[i] > N
                    else:
                        assert 3 * actual[i] > N
            cases += 1
    print(f'Mixed-factor OR/XOR degree identities: {cases} cases from 1331 triples, factors of order <=3')


def verify_exceptional_count():
    # The proof uses Chernoff and real logarithms.  These integer calculations
    # independently check exact bad-word counts at the declared threshold.
    checks = 0
    for m in range(2, 10):
        t = 8 * m * m
        N = m ** t
        for z in range(m - 1):  # z isolates; a nonempty graph has z <= m-2
            active = m - z
            B = sum(comb(t, j) * active ** j * z ** (t - j)
                    for j in range(m))
            assert B * 6 <= N
            assert B * (t * m + 1) <= N
            checks += 1
    print(f'Exceptional-word count at t=8m^2: {checks} exact integer checks')


def verify_mixed_exceptional_count():
    # Count words with <M active coordinates using a truncated generating
    # function, so the factors can have different orders and isolate counts.
    # Each (n,k) occurs in a genuine graph K_k plus n-k isolates. The
    # independent variables have different success probabilities k/n.
    checks = 0
    for M in range(2, 11):
        t = 8 * M * M
        for seed in range(6):
            counts = [1] + [0] * (M - 1)
            N = 1
            for i in range(t):
                if M == 2:
                    n = k = 2
                else:
                    # All factors have at least one isolate, so the bad
                    # set is nonempty rather than trivially zero. Alternate
                    # factor sizes and include the minimal active count 2.
                    n = 3 + (i + 2 * seed) % (M - 2)
                    k = 2 if seed % 2 == 0 else 2 + (7 * i + seed) % (n - 2)
                assert 2 <= k <= n <= M
                z = n - k
                N *= n
                nxt = [0] * M
                for j in range(M):
                    nxt[j] += counts[j] * z
                    if j + 1 < M:
                        nxt[j + 1] += counts[j] * k
                counts = nxt
            B = sum(counts)
            assert (B > 0) == (M > 2)
            # Stronger than needed for the exceptional-piece argument;
            # using integer inequalities avoids a numerical Chernoff test.
            assert 6 * B < N
            assert B * (1 + t * M) <= N
            checks += 1
    print(f'Mixed-factor exceptional-word counts at t=8M^2: {checks} '
          'exact Poisson-binomial checks')


def clone_cycle_partition(length, s):
    # The r-th set contains one matching per interface. Permutation offsets
    # give disjoint factors; translate labels through the cycle to list the
    # vertex-simple cycles, not just Euler walks.
    assert length >= 3 and s >= 1
    offsets = []
    for r in range(s):
        if length % 2 == 0:
            row = [r, 1 - r] + [r, -r] * ((length - 2) // 2)
        elif s % 2:
            row = [r, r, 1 - 2 * r] + [r, -r] * ((length - 3) // 2)
        else:
            h = s // 2
            gamma = 1 - 2 * r if r < h else 2 - 2 * r
            row = [r, r, gamma] + [r, -r] * ((length - 3) // 2)
        assert len(row) == length
        offsets.append([a % s for a in row])
    for i in range(length):
        assert {offsets[r][i] for r in range(s)} == set(range(s))
    E = {edge(i * s + x, ((i + 1) % length) * s + y)
         for i in range(length) for x in range(s) for y in range(s)}
    cs = []
    for r in range(s):
        used = set()
        before = len(cs)
        for start in range(s):
            if start in used:
                continue
            c = []
            label = start
            while label not in used:
                used.add(label)
                for i in range(length):
                    c.append(i * s + label)
                    label = (label + offsets[r][i]) % s
            assert label == start
            cs.append(c)
        assert len(cs) - before == gcd(s, sum(offsets[r]))
    check_partition(E, cs)
    assert 2 * len(cs) <= 3 * s
    return E, cs


def clone_edge_partition(s):
    assert s >= 1
    E = {edge(x, s + y) for x in range(s) for y in range(s)}
    cs = []
    for r in range(0, s - 1, 2):
        c = []
        for j in range(s):
            x = (-j) % s
            c.extend([x, s + (x + r) % s])
        cs.append(c)
    ss = ([edge(x, s + (x + s - 1) % s) for x in range(s)]
          if s % 2 else [])
    check_partition(E, cs, ss)
    assert 2 * (len(cs) + len(ss)) <= 3 * s
    return E, cs, ss


def verify_clone_lifts():
    cases = 0
    for s in range(1, 16):
        for length in range(3, 11):
            clone_cycle_partition(length, s)
            cases += 1
        edge_E, edge_cs, edge_ss = clone_edge_partition(s)
        cases += 1
        # A cycle and a singleton sharing one original vertex: the lifted
        # supports overlap but their edge sets must still partition exactly.
        cycle_E, cycle_cs = clone_cycle_partition(3, s)
        shift = 2 * s
        shifted_E = {edge(u + shift, v + shift) for u, v in edge_E}
        shifted_cs = [[v + shift for v in c] for c in edge_cs]
        shifted_ss = [(u + shift, v + shift) for u, v in edge_ss]
        assert not (cycle_E & shifted_E)
        check_partition(cycle_E | shifted_E, cycle_cs + shifted_cs, shifted_ss)
        assert 2 * (len(cycle_cs) + len(shifted_cs) + len(shifted_ss)) <= 6 * s
    print(f'Independent-clone cycle/singleton lifts: {cases} literal partitions; '
          '15 overlapping-support compositions')


def verify_edgeless_padding():
    factors = [(n, E) for n in range(1, 4) for E in all_labeled_graphs(n)]
    cases = 0
    for (n, E), (m, F) in product(factors, repeat=2):
        base = list(product(range(n), range(m)))
        for s in (1, 2, 3):
            words = [(x, y, z) for x, y in base for z in range(s)]
            for op in ('or', 'xor'):
                def adjacent(x, y):
                    a = x[0] != y[0] and edge(x[0], y[0]) in E
                    b = x[1] != y[1] and edge(x[1], y[1]) in F
                    return (a or b) if op == 'or' else (a != b)
                full = {(i, j) for i, j in combinations(range(len(words)), 2)
                        if adjacent(words[i], words[j])}
                quotient = {(i, j) for i, j in combinations(range(len(base)), 2)
                            if adjacent(base[i], base[j])}
                blown = {(i * s + a, j * s + b) for i, j in quotient
                         for a in range(s) for b in range(s)}
                assert full == blown
                cases += 1
    print(f'OR/XOR edgeless-factor blowup identity: {cases} exact cases')


def verify_isolated_seed_examples():
    # K2 + K1: exact OR-square optimum, two explicit cycles and four singles.
    words, E = boolean_power(3, {(0, 1)}, 2, 'or')
    cs = [[0, 1, 5, 2, 4, 3], [0, 4, 6, 1, 3, 7]]
    ss = [(0, 5), (1, 4), (2, 3), (6, 7)]
    check_partition(E, cs, ss)
    d = degrees(len(words), E)
    assert len(E) == 16 and sum(x % 2 for x in d) == 8
    assert len(cs) + len(ss) == 6
    assert 9 * (5 - 4) + 4 < len(E)  # s>=4 makes five pieces impossible

    # K5 + isolate: the exceptional XOR word has degree 24 of 36.
    seed = set(combinations(range(5), 2))
    words, E = boolean_power(6, seed, 2, 'xor')
    d = degrees(len(words), E)
    assert len(E) == 320 and not any(x % 2 for x in d)
    assert max(d) == 24 and d[words.index((0, 5))] == 24

    # K_{1,4} + 2 isolates: odd vertices and the same high-degree word
    # combine in the joint bound. No finite optimum equality is assumed.
    seed = {(0, i) for i in range(1, 5)}
    words, E = boolean_power(7, seed, 2, 'xor')
    d = degrees(len(words), E)
    p = sum(x % 2 for x in d)
    v = words.index((0, 5))
    assert len(E) == 328 and p == 24 and max(d) == d[v] == 28
    assert d[v] % 2 == 0 and (d[v] + p) // 2 == 26
    print('Isolated seeds: exact (K2+K1) OR square tau=6; '
          'two XOR max-degree/parity controls')


def verify_xor_rank_one_and_examples():
    checked = nonempty_rank_one = 0
    for m in range(1, 6):
        for E in all_labeled_graphs(m):
            B = [[1 if i == j or edge(i, j) not in E else -1
                  for j in range(m)] for i in range(m)]
            signs = B[0]
            rank_one = all(B[i][j] == signs[i] * signs[j]
                           for i in range(m) for j in range(m))
            cross = {edge(i, j) for i, j in combinations(range(m), 2)
                     if signs[i] != signs[j]}
            assert rank_one == (E == cross)
            if rank_one and E:
                assert all(degrees(m, E))
                words, out = boolean_power(m, E, 2, 'xor')
                L = [i for i, w in enumerate(words) if signs[w[0]] * signs[w[1]] == 1]
                R = [i for i, w in enumerate(words) if signs[w[0]] * signs[w[1]] == -1]
                assert out == {edge(i, j) for i in L for j in R}
                a, b = signs.count(1), signs.count(-1)
                assert len(L) - len(R) == (a - b) ** 2
                odd = {i for i, d in enumerate(degrees(len(words), out)) if d & 1}
                if m % 2:
                    assert odd == (set(L) if len(R) % 2 else set(R))
                    assert all(edge(i, j) not in out for i, j in combinations(odd, 2))
                else:
                    assert not odd
                nonempty_rank_one += 1
            checked += 1
    print(f'XOR rank-one/complete-bipartite classification: {checked} bases, '
          f'{nonempty_rank_one} nonempty rank-one squares')

    # Odd order, rank-one: P3 XOR P3 = K_{5,4}; parity forces 4
    # singletons, and two 8-cycles plus those singles attain the bound 6.
    E = {(0, 1), (1, 2)}
    words, out = boolean_power(3, E, 2, 'xor')
    signs = [1, -1, 1]
    L = [i for i, w in enumerate(words) if signs[w[0]] * signs[w[1]] == -1]
    R = [i for i, w in enumerate(words) if signs[w[0]] * signs[w[1]] == 1]
    assert len(L) == 4 and len(R) == 5
    singles = [edge(v, R[-1]) for v in L]
    cs = []
    for r in (0, 2):
        c = []
        for i in range(4):
            c.extend((L[i], R[(i + r + 1) % 4]))
        cs.append(c)
    check_partition(out, cs, singles)
    assert len(out) == 20 and len(cs) + len(singles) == 6
    assert all(degrees(9, out)[v] % 2 for v in L)
    assert all(edge(i, j) not in out for i, j in combinations(L, 2))

    # Odd order, non-rank-one and all-even: K3 XOR K3 has two Hamilton
    # cycles; its 18 edges force at least two pieces.
    words, out = boolean_power(3, set(combinations(range(3), 2)), 2, 'xor')
    cs = [[0, 1, 2, 5, 3, 4, 7, 8, 6],
          [0, 3, 6, 7, 1, 4, 5, 8, 2]]
    check_partition(out, cs)
    assert len(out) == 18 and all(len(c) == 9 for c in cs)
    print('P3 XOR P3: exact tau=6; K3 XOR K3: exact tau=2')


def verify_rank_one_cut_formula():
    cases = 0
    for a, b in ((1, 1), (1, 2), (1, 3), (2, 2)):
        m = a + b
        E = {edge(i, j) for i in range(a) for j in range(a, m)}
        words, out = boolean_power(m, E, 2, 'xor')
        N = len(words)
        sign = [1 if v < a else -1 for v in range(m)]
        L = {i for i, w in enumerate(words) if sign[w[0]] * sign[w[1]] == 1}
        R = set(range(N)) - L
        assert out == {edge(i, j) for i in L for j in R}
        lm = sum(1 << v for v in L)
        rm = sum(1 << v for v in R)
        total = len(L) - len(R)
        for mask in range(1, (1 << N) - 1):
            x, y = (mask & lm).bit_count(), (mask & rm).bit_count()
            s = x + y
            cut = x * (len(R) - y) + y * (len(L) - x)
            u = x - y
            v = total - u
            assert 2 * cut == s * (N - s) - u * v
            assert 8 * cut >= 4 * s * (N - s) - total * total
            cases += 1
    print(f'Rank-one complementary-cut identity: {cases} exact cuts')


def extract_even_cycles(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(nbrs) % 2 == 0 for nbrs in adj)
    cycles = []
    while any(adj):
        start = next(i for i, nbrs in enumerate(adj) if nbrs)
        walk = [start]
        pos = {start: 0}
        while True:
            u = walk[-1]
            prev = walk[-2] if len(walk) > 1 else None
            v = min(x for x in adj[u] if x != prev)
            if v in pos:
                c = walk[pos[v]:]
                assert len(c) >= 3
                for a, b in cycle_edges(c):
                    adj[a].remove(b)
                    adj[b].remove(a)
                cycles.append(c)
                break
            pos[v] = len(walk)
            walk.append(v)
    check_partition(E, cycles)
    return cycles


def verify_isolated_xor_matching_route():
    # K2 + isolate, XOR cube. This exercises an unmatched odd pair with
    # nonisolated endpoints of minimum degree N/m, rather than N/2.
    words, out = boolean_power(3, {(0, 1)}, 3, 'xor')
    N = len(words)
    odd = {v for v, d in enumerate(degrees(N, out)) if d % 2}
    unmatched = set(odd)
    matching = set()
    for u, v in sorted(out):
        if u in unmatched and v in unmatched:
            matching.add((u, v))
            unmatched.remove(u)
            unmatched.remove(v)
    assert len(odd) == 14 and len(unmatched) == 2
    u, v = sorted(unmatched)
    assert degrees(N, out)[u] == degrees(N, out)[v] == N // 3
    A = [a for a in range(N) if a not in unmatched and edge(u, a) in out]
    B = [b for b in range(N) if b not in unmatched and edge(v, b) in out]
    a, b = next((a, b) for a in A for b in B
                if a != b and edge(a, b) in out and edge(a, b) not in matching)
    route = {edge(u, a), edge(a, b), edge(b, v)}
    assert not route & matching and len(route) == 3
    correction = matching | route
    assert len(correction) == len(odd) // 2 + len(unmatched)
    assert max(degrees(N, correction)) <= 3
    assert {v for v, d in enumerate(degrees(N, correction)) if d % 2} == odd
    cs = extract_even_cycles(N, out - correction)
    check_partition(out, cs, correction)
    print('Isolated-seed XOR cube: exact length-3 parity route and '
          f'{len(cs)} unoptimized residual cycles checked')


def verify_xor_matching_route():
    # This finite example exercises the length-3 repair of an unmatched
    # odd pair. The infinite existence argument is spectral, not this search.
    E = {(i, i + 1) for i in range(4)}
    words, out = boolean_power(5, E, 3, 'xor')
    N = len(words)
    odd = {v for v, d in enumerate(degrees(N, out)) if d % 2}
    unmatched = set(odd)
    matching = set()
    for u, v in sorted(out):
        if u in unmatched and v in unmatched:
            matching.add((u, v))
            unmatched.remove(u)
            unmatched.remove(v)
    assert len(odd) == 62 and len(unmatched) == 2
    U = set(unmatched)
    used = set()
    correction = set(matching)
    while unmatched:
        u = min(unmatched)
        unmatched.remove(u)
        v = min(unmatched)
        unmatched.remove(v)
        A = [a for a in range(N) if a not in U | used and a != u
             and edge(u, a) in out]
        B = [b for b in range(N) if b not in U | used and b != v
             and edge(v, b) in out]
        choice = next((a, b) for a in A for b in B
                      if a != b and edge(a, b) in out
                      and edge(a, b) not in correction)
        a, b = choice
        route = {edge(u, a), edge(a, b), edge(b, v)}
        assert not route & correction
        correction |= route
        used |= {a, b}
    assert len(correction) == len(odd) // 2 + len(U)
    assert max(degrees(N, correction)) <= 3
    assert {v for v, d in enumerate(degrees(N, correction)) if d % 2} == odd
    remainder = out - correction
    cs = extract_even_cycles(N, remainder)
    check_partition(out, cs, correction)
    print('P5 XOR cube: exact unmatched-pair route, parity correction, and '
          f'{len(cs)} residual cycles checked')


def verify_p5_xor_square():
    E = {(i, i + 1) for i in range(4)}
    words, out = boolean_power(5, E, 2, 'xor')
    assert words == [divmod(i, 5) for i in range(25)]
    cs = [
        [0, 21, 2, 18, 4, 23, 15, 13, 8, 19, 11, 10, 9, 1, 20, 6, 22, 3, 24, 17, 12, 7, 14, 5, 16],
        [0, 11, 6, 15, 1, 17, 3, 14, 19, 22, 8, 24, 23, 7, 4, 13, 2, 16, 21, 20, 18, 10, 5, 12, 9],
        [0, 8, 17, 20, 19, 10, 1, 12, 3, 6, 5, 4, 9, 2, 11, 22, 13, 24, 15, 16, 14, 23, 18, 21, 7],
        [0, 5, 2, 7, 10, 21, 22, 23, 16, 24, 19, 12, 15, 20, 11, 9, 18, 13, 14, 17, 6, 4, 3, 8, 1],
        [1, 6, 7, 18, 17, 10, 8, 9, 23, 12, 11, 16, 13, 5, 3, 2],
        [6, 13, 12, 21, 19, 18, 11, 8, 7, 16, 17, 22, 15, 14],
    ]
    singles = [(1, 22), (2, 23), (3, 19), (5, 21), (9, 14), (10, 15)]
    check_partition(out, cs, singles)
    odd = {v for v, d in enumerate(degrees(25, out)) if d % 2}
    assert len(out) == 136 and len(odd) == 12
    assert Counter(v for e in singles for v in e) == Counter({v: 1 for v in odd})
    # Any <=11-piece partition has s>=6 and c<=11-s, so it covers at most
    # 25(11-s)+s <= 131 < 136 edges.  Our partition has 12 pieces.
    assert 25 * (11 - 6) + 6 < 136
    print('P5 XOR P5: exact tau=12; 6 cycles + 6 singles checked')


def verify_xor_k2():
    for t in range(1, 9):
        N = 2 ** t
        V = range(N)
        L = [v for v in V if v.bit_count() % 2 == 0]
        R = [v for v in V if v.bit_count() % 2 == 1]
        s = len(L)
        assert s == len(R) == 2 ** (t - 1)
        expected = {edge(u, v) for u in L for v in R}
        assert all(((u ^ v).bit_count() % 2) == 1 for u, v in expected)
        if t == 1:
            check_partition(expected, [], list(expected))
            assert len(expected) == 1
            continue
        cs = []
        for r in range(0, s, 2):
            c = []
            for i in range(s):
                c.extend((L[i], R[(i + r + 1) % s]))
            cs.append(c)
        check_partition(expected, cs)
        assert len(cs) == N // 4 and all(len(c) == N for c in cs)
        assert len(expected) == (N // 4) * N  # matching length lower bound
    print('K2 XOR powers through t=8: explicit Hamilton partitions and lower bounds')


def verify_p4_or_square():
    E = {(0, 1), (1, 2), (2, 3)}
    words, out = boolean_power(4, E, 2, 'or')
    assert words == [divmod(i, 4) for i in range(16)]
    cs = [
        [0, 6, 15, 11, 12, 8, 7, 9, 10, 5, 14, 13, 4, 2, 1],
        [1, 7, 14, 8, 4, 9, 2, 11, 5, 12, 13, 10, 6],
        [1, 5, 9, 8, 15, 2, 13, 11, 6, 7, 10, 3, 4],
        [0, 9, 14, 10, 4, 5, 2, 3, 6, 13],
        [1, 8, 6, 9, 15, 14, 3, 7, 11, 10],
        [0, 7, 2, 6, 5, 8, 13, 9, 12, 1, 14, 11, 4],
    ]
    singles = [(0, 5), (3, 5), (10, 12), (10, 15)]
    check_partition(out, cs, singles)
    assert len(out) == 78 and len(cs) + len(singles) == 10
    d = degrees(16, out)
    odd = {i for i in range(16) if d[i] % 2}
    high = {i for i in range(16) if d[i] == 12}
    assert odd == {0, 3, 12, 15} and high == {5, 6, 9, 10}
    assert all(edge(u, v) not in out for u, v in combinations(odd, 2))
    # Exhaust all possible (singleton count, cycle count) in a <=9-piece
    # partition, using just the parity and edge-capacity inequalities.
    candidates = [(s, c) for s in range(10) for c in range(10 - s)
                  if s >= len(odd) and 16 * c + s >= len(out)]
    assert candidates == [(4, 5)], candidates
    # In this one remaining case each of the 4 degree-12 vertices needs at
    # least 2 singleton incidences, but the 4 singles each touch an odd
    # corner and hence supply at most 4 incidences to the disjoint high set.
    assert 4 * (12 - 2 * 5) > 4
    print('P4 OR P4: exact tau=10; 6 cycles + 4 singles checked edge by edge')


def connected_after_deletion(n, E, removed=None):
    V = set(range(n)) - ({removed} if removed is not None else set())
    if not V:
        return True
    adj = {v: set() for v in V}
    for u, v in E:
        if u in V and v in V:
            adj[u].add(v)
            adj[v].add(u)
    seen = {min(V)}
    todo = list(seen)
    while todo:
        u = todo.pop()
        for v in adj[u] - seen:
            seen.add(v)
            todo.append(v)
    return seen == V


def verify_even_deletion():
    for k in range(1, 101):
        # x_i=i; y_i=k+i for 1<=i<=k; a=2k+1, b=2k+2.
        n = 2 * k + 3
        a, b = 2 * k + 1, 2 * k + 2
        triangles = [[i - 1, i, k + i] for i in range(1, k + 1)]
        G = {e for c in triangles for e in cycle_edges(c)}
        F = {edge(0, a), edge(a, k), edge(k, b), edge(b, 0)}
        assert not G & F
        H = G | F
        direct = list(range(k + 1)) + [a]
        detour = [0]
        for i in range(1, k + 1):
            detour.extend((k + i, i))
        detour.append(b)
        check_partition(H, [direct, detour])
        check_partition(G, triangles)
        check_partition(F, [[0, a, k, b]])
        assert all(d % 2 == 0 for d in degrees(n, H))
        assert all(d % 2 == 0 for d in degrees(2 * k + 1, G))
        assert degrees(n, H)[0] == 4
        assert {e for e in H if a not in e and b not in e} == G
        if k <= 25:
            assert connected_after_deletion(n, H)
            assert all(connected_after_deletion(n, H, v) for v in range(n))
    print('Even C4/two-vertex deletion example: k=1..100, literal partitions; '
          '2-connectivity checked through k=25')


def cycle_edge_solver(n):
    """Exact subset DP for cycle/singleton partitions, n<=5."""
    pairs = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(pairs)}
    by_edge = [[1 << i] for i in range(len(pairs))]
    for length in range(3, n + 1):
        for c in permutations(range(n), length):
            if c[0] != min(c) or c[1] > c[-1]:
                continue
            ce = cycle_edges(c)
            mask = sum(1 << index[e] for e in ce)
            for e in ce:
                by_edge[index[e]].append(mask)

    @lru_cache(None)
    def solve(mask):
        if mask == 0:
            return 0
        i = (mask & -mask).bit_length() - 1
        return 1 + min(solve(mask ^ piece) for piece in by_edge[i]
                       if mask & piece == piece)

    return pairs, solve


def verify_joint_degree_parity():
    cases = 0
    for n in range(1, 6):
        pairs, solve = cycle_edge_solver(n)
        for mask in range(1 << len(pairs)):
            E = {e for i, e in enumerate(pairs) if mask >> i & 1}
            d = degrees(n, E)
            p = sum(x % 2 for x in d)
            optimum = solve(mask)
            for dv in d:
                # For even v, all p odd vertices lie outside v; for odd v,
                # exactly p-1 lie outside. DP covers all possible partitions.
                assert 2 * optimum >= dv + p - dv % 2
            cases += 1
    assert cases == 1099
    print(f'Joint degree/singleton-parity lower bound: exact DP on {cases} '
          'labelled graphs through n=5')


def path_cycle_solver(n):
    """Exact path/cycle-partition DP for all subgraphs of K_n, n<=5."""
    pairs = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(pairs)}
    by_edge = [[] for _ in pairs]
    seen = set()
    for length in range(2, n + 1):
        for p in permutations(range(n), length):
            if p[0] > p[-1]:
                continue
            pe = path_edges(p)
            mask = sum(1 << index[e] for e in pe)
            key = ('P', mask)
            if key not in seen:
                seen.add(key)
                piece = ('P', p, mask)
                for e in pe:
                    by_edge[index[e]].append(piece)
    for length in range(3, n + 1):
        for c in permutations(range(n), length):
            if c[0] != min(c) or c[1] > c[-1]:
                continue
            ce = cycle_edges(c)
            mask = sum(1 << index[e] for e in ce)
            key = ('C', mask)
            if key not in seen:
                seen.add(key)
                piece = ('C', c, mask)
                for e in ce:
                    by_edge[index[e]].append(piece)

    @lru_cache(None)
    def solve(mask):
        if mask == 0:
            return (0, None)
        j = (mask & -mask).bit_length() - 1
        best = (10 ** 9, None)
        for piece in by_edge[j]:
            pm = piece[2]
            if pm & mask == pm:
                cand = 1 + solve(mask ^ pm)[0]
                if cand < best[0]:
                    best = (cand, piece)
        return best

    def partition(mask):
        out = []
        while mask:
            _, piece = solve(mask)
            assert piece is not None
            out.append(piece)
            mask ^= piece[2]
        return out

    return pairs, partition


def verify_private_hubs():
    cases = all_odd_cases = 0
    for n in range(6):
        pairs, partition = path_cycle_solver(n)
        for mask in range(1 << len(pairs)):
            E = {e for i, e in enumerate(pairs) if mask >> i & 1}
            pieces = partition(mask)
            assert len(pieces) <= n // 2
            paths = [p for typ, p, _ in pieces if typ == 'P']
            old_cycles = [p for typ, p, _ in pieces if typ == 'C']
            new_edges = set()
            closed = list(old_cycles)
            for j, p in enumerate(paths):
                w = n + j
                new_edges.add(edge(w, p[0]))
                new_edges.add(edge(w, p[-1]))
                closed.append(list(p) + [w])
            assert len(new_edges) == 2 * len(paths)
            H = E | new_edges
            check_partition(H, closed)
            assert all(d % 2 == 0 for d in degrees(n + len(paths), H))
            assert {e for e in H if e[0] < n and e[1] < n} == E
            assert len(paths) <= n // 2 and len(new_edges) <= n
            base_d = degrees(n, E)
            if n > 0 and all(d % 2 for d in base_d):
                assert len(paths) == n // 2 and not old_cycles
                ends = Counter(v for p in paths for v in (p[0], p[-1]))
                assert ends == Counter({v: 1 for v in range(n)})
                apex = n
                cone = E | {edge(apex, v) for v in range(n)}
                cone_cycles = [list(p) + [apex] for p in paths]
                check_partition(cone, cone_cycles)
                assert all(d % 2 == 0 for d in degrees(n + 1, cone))
                all_odd_cases += 1
            cases += 1
    assert cases == 1100
    print(f'Private-hub completion: {cases} labelled graphs through n=5; '
          f'{all_odd_cases} all-odd cones')


def bipartite_seed(a):
    assert a >= 3 and a % 2 == 1
    b = a * a
    A = list(range(a))
    B = list(range(a, a + b))
    E = {edge(u, v) for u in A for v in B}
    cs, ss = [], []
    for block in range(a):
        R = B[block * a:(block + 1) * a]
        for r in range(0, a - 1, 2):
            c = []
            for i in range(a):
                c.extend((A[i], R[(i + r + 1) % a]))
            cs.append(c)
        ss.extend(edge(A[i], R[(i + a - 1) % a]) for i in range(a))
    check_partition(E, cs, ss)
    assert len(ss) == b
    assert len(cs) + len(ss) == (3 * a * a - a) // 2
    assert all(d % 2 for d in degrees(a + b, E))
    return E, cs, ss


def verify_bipartite_seeds():
    for a in (3, 5, 7, 9, 11):
        bipartite_seed(a)
        b = a * a
        # Singleton parity on B gives s>=b; all simple cycles have <=2a
        # edges. This exact bound is attained by the checked partition.
        assert b + (a ** 3 - b) // (2 * a) == (3 * a * a - a) // 2
    E, _, _ = bipartite_seed(3)
    paths = [
        [0, 11, 2, 3, 1, 6],
        [1, 10, 0, 8, 2, 7],
        [2, 5, 1, 7, 0, 3],
        [4, 0, 6, 2, 9],
        [5, 0, 9, 1, 8],
        [10, 2, 4, 1, 11],
    ]
    assert Counter(v for p in paths for v in (p[0], p[-1])) == Counter(range(12))
    assert Counter(e for p in paths for e in path_edges(p)) == Counter({e: 1 for e in E})
    apex = 12
    cone = E | {edge(apex, v) for v in range(12)}
    check_partition(cone, [p + [apex] for p in paths])
    assert degrees(13, cone)[apex] == 12
    print('K_{a,a^2} controls: a=3,5,7,9,11; explicit 6-cycle K3,9 cone')


def main():
    verify_boolean_products()
    verify_isolated_max_degree_algebra()
    verify_mixed_factors()
    verify_exceptional_count()
    verify_mixed_exceptional_count()
    verify_clone_lifts()
    verify_edgeless_padding()
    verify_isolated_seed_examples()
    verify_xor_rank_one_and_examples()
    verify_rank_one_cut_formula()
    verify_isolated_xor_matching_route()
    verify_xor_matching_route()
    verify_p5_xor_square()
    verify_xor_k2()
    verify_p4_or_square()
    verify_even_deletion()
    verify_joint_degree_parity()
    verify_private_hubs()
    verify_bipartite_seeds()
    print('All finite checks passed; infinite claims require the proofs and cited theorems.')


if __name__ == '__main__':
    main()
