#!/usr/bin/env python3
"""Finite certificates for SquareSystem184Research.md; no conjecture assumed.

All output cycles are checked for vertex simplicity and exact edge ownership.
The finite tests do not replace the proofs of the all-orders statements.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from math import gcd, isqrt
from random import Random

RNG = Random(1842026)
ORDERS = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
PAIRINGS4 = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    return [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def square_edges(squares):
    out = Counter()
    for square in squares:
        assert len(square) == 4
        out.update(cycle_edges(square))
    assert all(v == 1 for v in out.values())
    return out


def verify_partition(squares, cycles, singles=()):
    expected = square_edges(squares)
    actual = Counter()
    for c in cycles:
        actual.update(cycle_edges(c))
    for u, v in singles:
        actual[edge(u, v)] += 1
    assert actual == expected, (len(expected), len(actual), expected - actual, actual - expected)
    return len(expected)


def path_choices(block, start, end):
    assert start != end and start in block and end in block
    p = block.index(start)
    ans = []
    for d in (1, -1):
        i = p
        path = [start]
        while block[i] != end:
            i = (i + d) % 4
            path.append(block[i])
        ans.append(path)
    assert set(ans[0][1:-1]).isdisjoint(ans[1][1:-1])
    assert set(ans[0] + ans[1]) == set(block)
    return ans


def split_closed_trail(trail):
    assert len(trail) >= 4 and trail[0] == trail[-1]
    seen = {}
    for j, v in enumerate(trail[:-1]):
        if v in seen:
            i = seen[v]
            inner = trail[i:j + 1]
            outer = trail[:i + 1] + trail[j + 1:]
            assert len(inner) >= 4 and len(outer) >= 4
            return split_closed_trail(inner) + split_closed_trail(outer)
        seen[v] = j
    return [trail[:-1]]


def incidence(red, blue):
    assert len(red) == len(blue)
    m = len(red)
    rows = {}
    cols = {}
    for i, block in enumerate(red):
        for v in block:
            assert v not in rows
            rows[v] = i
    for i, block in enumerate(blue):
        for v in block:
            assert v not in cols
            cols[v] = m + i
    assert rows.keys() == cols.keys() and len(rows) == 4 * m
    return red + blue, {v: (rows[v], cols[v]) for v in rows}


def incidence_components(nnodes, endpoints, selected):
    adj = [[] for _ in range(nnodes)]
    for v in selected:
        a, b = endpoints[v]
        adj[a].append((v, b))
        adj[b].append((v, a))
    assert all(len(z) == 2 for z in adj)
    visited = set()
    comps = []
    for start in range(nnodes):
        if start in visited:
            continue
        nodes, labels = [], []
        cur, prev = start, None
        while True:
            assert cur not in visited
            visited.add(cur)
            nodes.append(cur)
            opts = [(v, w) for v, w in adj[cur] if v != prev]
            assert opts
            v, nxt = opts[0]
            labels.append(v)
            prev, cur = v, nxt
            if cur == start:
                break
        assert len(nodes) >= 2 and len(nodes) == len(labels)
        comps.append((nodes, labels))
    return comps


def global_incidence_switch(red, blue, z):
    """Proved 2*b(Z)+b(W) switch, including parallel incidence edges."""
    blocks, endpoints = incidence(red, blue)
    # This assertion matters when incidences are parallel.
    square_edges(blocks)
    z = set(z)
    w = set(endpoints) - z
    assert len(z) + len(w) == len(endpoints)
    zcomps = incidence_components(len(blocks), endpoints, z)
    wcomps = incidence_components(len(blocks), endpoints, w)
    output = []
    total_bad = 0
    for nodes, connectors in zcomps:
        here = set(nodes)
        paths = {}
        for i, u in enumerate(nodes):
            paths[u] = path_choices(blocks[u], connectors[i - 1], connectors[i])
        chords = []
        for u in nodes:
            for v in blocks[u]:
                if v not in w:
                    continue
                a, b = endpoints[v]
                if a in here and b in here and u == min(a, b):
                    ia = int(v in paths[a][1][1:-1])
                    ib = int(v in paths[b][1][1:-1])
                    assert (v in paths[a][ia][1:-1]) and (v in paths[b][ib][1:-1])
                    chords.append((a, b, 1 ^ ia ^ ib, v))
        cadj = {u: [] for u in nodes}
        for a, b, rhs, lab in chords:
            cadj[a].append((b, rhs, lab))
            cadj[b].append((a, rhs, lab))
        assert all(len(v) <= 2 for v in cadj.values())
        bit = {}
        for root in nodes:
            if root in bit:
                continue
            bit[root] = 0
            q = deque([root])
            while q:
                a = q.popleft()
                for b, rhs, _ in cadj[a]:
                    if b not in bit:
                        bit[b] = bit[a] ^ rhs
                        q.append(b)
        bad = sum((bit[a] ^ bit[b]) != rhs for a, b, rhs, _ in chords)
        total_bad += bad
        local = []
        for color in (0, 1):
            trail = []
            for u in nodes:
                path = paths[u][color ^ bit[u]]
                if trail:
                    assert trail[-1] == path[0]
                    trail.extend(path[1:])
                else:
                    trail.extend(path)
            assert trail[0] == trail[-1]
            local.extend(split_closed_trail(trail))
        assert len(local) <= 2 + bad
        output.extend(local)
    assert total_bad <= len(wcomps)
    assert len(output) <= 2 * len(zcomps) + len(wcomps)
    verify_partition(blocks, output)
    return output, (len(zcomps), len(wcomps), total_bad)


def two_regular_cycles(vertices, edges):
    adj = {v: [] for v in vertices}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(a) == 2 and len(set(a)) == 2 for a in adj.values())
    seen = set()
    out = []
    for start in vertices:
        if start in seen:
            continue
        seq = []
        prev, cur = None, start
        while True:
            assert cur not in seen
            seen.add(cur)
            seq.append(cur)
            x, y = adj[cur]
            nxt = x if x != prev else y
            prev, cur = cur, nxt
            if cur == start:
                break
        assert len(seq) >= 3
        out.append(seq)
    return out


def parallel_square_switch(red, blue):
    """The known opposite-pair switch, with its incidence-girth certificate."""
    blocks, endpoints = incidence(red, blue)
    expected = square_edges(blocks)
    vertices = set(endpoints)
    opp = [{}, {}]
    for color, factor in enumerate((red, blue)):
        for block in factor:
            for i, v in enumerate(block):
                opp[color][v] = block[(i + 2) % 4]
    side = {}
    for root in sorted(vertices):
        if root in side:
            continue
        side[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            for k in (0, 1):
                v = opp[k][u]
                if v not in side:
                    side[v] = 1 - side[u]
                    q.append(v)
                else:
                    assert side[v] == 1 - side[u]
    U = {v for v in vertices if side[v] == 0}
    assert len(U) * 2 == len(vertices)
    selected = [set(), set()]
    original = [set(), set()]
    for k, factor in enumerate((red, blue)):
        for block in factor:
            es = set(cycle_edges(block))
            original[k].update(es)
            us = [v for v in block if v in U]
            assert len(us) == 2 and edge(*us) in es
            selected[k].add(edge(*us))
    exchange = selected[0] | selected[1]
    assert selected[0].isdisjoint(selected[1])
    alternating = two_regular_cycles(U, exchange)
    new = [((original[k] - selected[k]) | selected[1 - k]) for k in (0, 1)]
    assert new[0].isdisjoint(new[1]) and Counter(new[0] | new[1]) == expected
    factors = [two_regular_cycles(vertices, new[k]) for k in (0, 1)]
    assert len(factors[0]) == len(factors[1]) == len(alternating)
    result = factors[0] + factors[1]
    verify_partition(blocks, result)
    return result, [len(c) for c in alternating]


def affine_factors(p, levels, slopes, orders=None):
    assert len(set(levels)) == 4
    ans = []
    for k, a in enumerate(slopes):
        factor = []
        for x in range(p):
            block = [i * p + (x + levels[i] * a) % p for i in range(4)]
            order = orders[k][x] if orders is not None else ORDERS[0]
            factor.append(tuple(block[i] for i in order))
        ans.append(factor)
    return ans


def affine_pair(red, blue, p):
    for (i, j), _ in PAIRINGS4:
        z = {v for v in range(4 * p) if v // p in (i, j)}
        blocks, ep = incidence(red, blue)
        zc = incidence_components(len(blocks), ep, z)
        wc = incidence_components(len(blocks), ep, set(ep) - z)
        assert len(zc) == len(wc) == 1
        opposite = sum((s.index(next(v for v in s if v // p == i)) -
                        s.index(next(v for v in s if v // p == j))) % 4 == 2
                       for s in blocks)
        if opposite % 2 == 0:
            cycles, stats = global_incidence_switch(red, blue, z)
            assert stats == (1, 1, 0)
            assert len(cycles) == 2 and all(len(c) == 4 * p for c in cycles)
            return cycles
    raise AssertionError('parity pigeonhole failed')


def canonical_affine_hamiltons(p, levels, slopes):
    assert len(slopes) >= 2
    out = []
    for i, a in enumerate(slopes):
        b = slopes[(i + 1) % len(slopes)]
        y = 0
        c = []
        for _ in range(p):
            c.extend(j * p + (y + (levels[j] - levels[0]) * a) % p for j in range(4))
            y = (y + (levels[3] - levels[0]) * (a - b)) % p
        assert y == 0 and len(set(c)) == 4 * p
        out.append(c)
    factors = affine_factors(p, levels, slopes)
    verify_partition([q for f in factors for q in f], out)
    return out


def clean_berge_switch(blocks):
    k = len(blocks)
    connectors = []
    for i in range(k):
        inter = set(blocks[i]) & set(blocks[(i + 1) % k])
        assert len(inter) == 1
        connectors.append(next(iter(inter)))
    assert len(set(connectors)) == k
    for i, j in combinations(range(k), 2):
        if j != i + 1 and (i, j) != (0, k - 1):
            assert set(blocks[i]).isdisjoint(blocks[j])
    out = []
    for color in (0, 1):
        trail = []
        for i, block in enumerate(blocks):
            path = path_choices(block, connectors[i - 1], connectors[i])[color]
            if trail:
                assert trail[-1] == path[0]
                trail.extend(path[1:])
            else:
                trail.extend(path)
        assert trail[0] == trail[-1]
        out.extend(split_closed_trail(trail))
    assert len(out) == 2
    verify_partition(blocks, out)
    return out


def is_prime(p):
    if p < 2:
        return False
    return all(p % q for q in range(2, isqrt(p) + 1))


def next_prime(n):
    n += 1
    while not is_prime(n):
        n += 1
    return n


def has_short_affine_relation(p, levels, slopes, r):
    for layer in product(range(4), repeat=r):
        if any(layer[i] == layer[(i + 1) % r] for i in range(r)):
            continue
        diffs = [levels[layer[i]] - levels[layer[i - 1]] for i in range(r)]
        for a in product(slopes, repeat=r):
            if any(a[i] == a[(i + 1) % r] for i in range(r)):
                continue
            if sum(diffs[i] * a[i] for i in range(r)) % p == 0:
                return layer, a
    return None


def test_incidence_switch():
    counts = Counter()
    for choices in product(range(3), repeat=8):
        rows, cols = [], []
        for i in range(4):
            row = [4 * i + j for j in range(4)]
            col = [4 * j + i for j in range(4)]
            rows.append(tuple(row[k] for k in ORDERS[choices[i]]))
            cols.append(tuple(col[k] for k in ORDERS[choices[4 + i]]))
        z = {4 * i + j for i in range(4) for j in range(4) if (j - i) % 4 in (0, 1)}
        result, stats = global_incidence_switch(rows, cols, z)
        assert stats[:2] == (1, 1)
        assert len(result) == 2 + stats[2]
        counts[len(result)] += 1
    assert counts == Counter({2: 3281, 3: 3280})
    # Explicitly exercise double incidence edges and 2-cycles.
    cases = 0
    for m in range(2, 22):
        red, blue = [], []
        for i in range(m):
            raw = [4 * i + j for j in range(4)]
            red.append(tuple(raw[j] for j in (0, 2, 1, 3)))
        bins = [[] for _ in range(m)]
        for i in range(m):
            for j in range(4):
                bins[(i + (j >= 2)) % m].append(4 * i + j)
        for b in bins:
            assert len(b) == 4
            order = RNG.choice(ORDERS)
            blue.append(tuple(b[j] for j in order))
        for z in ({4 * i + j for i in range(m) for j in (0, 2)},
                  {4 * i + j for i in range(m) for j in (0, 1)}):
            global_incidence_switch(red, blue, z)
            cases += 1
    print('incidence switch:', dict(counts), 'K4,4 orientations;', cases, 'parallel-edge cases')


def random_simple_incidence(m):
    assert m >= 5
    E = {(i, (i + k) % m) for i in range(m) for k in range(4)}
    for _ in range(20*m):
        es = tuple(E)
        a, b = RNG.choice(es)
        c, d = RNG.choice(es)
        if a == c or b == d or (a, d) in E or (c, b) in E:
            continue
        E.remove((a, b)); E.remove((c, d))
        E.add((a, d)); E.add((c, b))
    remain = set(E)
    matching = []
    for _ in range(4):
        adj = {i: [b for a, b in remain if a == i] for i in range(m)}
        for v in adj.values():
            RNG.shuffle(v)
        owner = {}
        def augment(a, visited):
            for b in adj[a]:
                if b in visited:
                    continue
                visited.add(b)
                if b not in owner or augment(owner[b], visited):
                    owner[b] = a
                    return True
            return False
        for a in range(m):
            assert augment(a, set())
        match = {(a, b) for b, a in owner.items()}
        assert len(match) == m
        remain -= match
        matching.append(match)
    assert not remain
    ids = {e: k for k, e in enumerate(sorted(E))}
    rows = [[] for _ in range(m)]
    cols = [[] for _ in range(m)]
    for (a, b), k in ids.items():
        rows[a].append(k); cols[b].append(k)
    for blocks in (rows, cols):
        for b in blocks:
            RNG.shuffle(b)
    z = {ids[e] for e in matching[0] | matching[1]}
    return rows, cols, z


def test_random_incidence():
    nontrivial = 0
    for m in range(5, 26):
        for _ in range(8):
            red, blue, z = random_simple_incidence(m)
            result, (b, c, _) = global_incidence_switch(red, blue, z)
            alt, _ = global_incidence_switch(red, blue, set(range(4*m)) - z)
            assert len(result) <= 2*b + c and len(alt) <= b + 2*c
            nontrivial += int(b > 1 or c > 1)
    assert nontrivial > 0
    print('general simple incidences:', 21*8, 'random tests;', nontrivial, 'with multi-cycle factors')


def test_affine():
    checked = 0
    for p in (5, 7, 11, 13, 19, 31):
        for rep in range(8):
            levels = RNG.sample(range(p), 4)
            t = RNG.randint(1, p)
            slopes = RNG.sample(range(p), t)
            orders = [[RNG.choice(ORDERS) for _ in range(p)] for _ in slopes]
            factors = affine_factors(p, levels, slopes, orders)
            out = []
            for i in range(0, t - 1, 2):
                out.extend(affine_pair(factors[i], factors[i + 1], p))
            if t % 2:
                out.extend(factors[-1])
            verify_partition([q for f in factors for q in f], out)
            expected_pieces = t if t % 2 == 0 else t - 1 + p
            assert len(out) == expected_pieces
            if t >= 2:
                canonical_affine_hamiltons(p, levels, slopes)
            checked += 1
    print('affine arbitrary-order and canonical partitions:', checked, 'instances')

    # One odd-parity choice of 0/1 connectors cannot give two trails via
    # that choice; nevertheless these two explicit Hamilton cycles work.
    p = 5
    orders = [[ORDERS[0] for _ in range(p)] for _ in range(2)]
    orders[0][0] = ORDERS[2]
    factors = affine_factors(p, (0, 1, 2, 3), (0, 1), orders)
    z = {v for v in range(4 * p) if v // p in (0, 1)}
    switched, stat = global_incidence_switch(*factors, z)
    assert stat == (1, 1, 1) and len(switched) == 3
    h1 = [0, 10, 9, 4, 5, 15, 14, 19, 13, 18, 12, 17, 11, 16, 3, 8, 2, 7, 1, 6]
    h2 = [0, 18, 3, 9, 14, 8, 13, 7, 12, 6, 11, 5, 10, 16, 1, 19, 4, 17, 2, 15]
    verify_partition(factors[0] + factors[1], [h1, h2])
    print('odd parity is not a Hamilton-decomposition obstruction: explicit 20-vertex certificate')


def test_affine_exhaustive():
    count = 0
    for raw in product(range(3), repeat=10):
        orders = [[ORDERS[z] for z in raw[:5]], [ORDERS[z] for z in raw[5:]]]
        red, blue = affine_factors(5, (0, 1, 2, 3), (0, 1), orders)
        cycles = affine_pair(red, blue, 5)
        assert len(cycles) == 2 and all(len(c) == 20 for c in cycles)
        count += 1
    assert count == 3**10
    print('exhaustive affine p=5 orders:', count, 'actual two-Hamilton partitions')


def test_local_traps():
    levels = (0, 1, 4, 6)
    assert len({levels[i] + levels[j] for i in range(4) for j in range(i, 4)}) == 10
    for t in (2, 3, 4):
        slopes = [32 ** i for i in range(t)]
        p = next_prime(30 * 32 ** (t - 1))
        for r in (3, 4, 5):
            assert has_short_affine_relation(p, levels, slopes, r) is None
        a, b = slopes[:2]
        d = (a - b) % p
        raw = [(a, 0), (b, 0), (a, -d), (b, 3*d), (a, 3*d), (b, 4*d)]
        blocks = []
        for a0, x in raw:
            verts = [i * p + (x + levels[i] * a0) % p for i in range(4)]
            order = RNG.choice(ORDERS)
            blocks.append(tuple(verts[j] for j in order))
        clean_berge_switch(blocks)
        print('Berge-girth-six affine certificate: t=', t, 'p=', p)

    # A different affine example: no Berge triangles, yet graph codegree
    # and line incidence both grow; its canonical partition is Hamiltonian.
    r = 3
    A = [16 ** j + eps for j in range(r) for eps in (0, 1)]
    p = next_prime(6 * (16 ** (r - 1) + 1))
    assert has_short_affine_relation(p, (0, 1, 2, 3), A, 3) is None
    assert len(set(A) & {(a + 1) % p for a in A}) >= r
    assert len(canonical_affine_hamiltons(p, (0, 1, 2, 3), A)) == 2 * r
    print('triangle-free concentrated affine example:', 'p=', p, 'slopes=', len(A), 'codegree>=', r)


def omega4(x, d):
    mul = (0, 2, 3, 1)  # 0,1,w,1+w with w^2=w+1
    return sum(mul[(x >> (2*i)) & 3] << (2*i) for i in range(d))


def affine_f4_factors(d, random_orders):
    n = 4**d
    unused = set(range(1, n))
    directions = []
    while unused:
        a = min(unused)
        b = omega4(a, d)
        directions.append(a)
        assert {a, b, a ^ b} <= unused
        unused -= {a, b, a ^ b}
    factors = []
    for a in directions:
        b = omega4(a, d)
        seen = set()
        factor = []
        for x in range(n):
            if x in seen:
                continue
            square = [x, x ^ a, x ^ a ^ b, x ^ b]
            seen.update(square)
            order = RNG.choice(ORDERS) if random_orders else ORDERS[0]
            factor.append(tuple(square[i] for i in order))
        assert len(seen) == n
        factors.append(factor)
    return directions, factors


def test_f4_palette_barrier():
    for d in (2, 3, 4):
        n = 4**d
        dirs, factors = affine_f4_factors(d, random_orders=True)
        assert len(dirs) == (n-1)//3
        squares = [b for f in factors for b in f]
        E = square_edges(squares)
        deg = Counter()
        for u, v in E:
            deg[u] += 1; deg[v] += 1
        assert all(deg[v] == 2*len(dirs) for v in range(n))
        pair_owners = set()
        for b in squares:
            for u, v in combinations(b, 2):
                p = edge(u, v)
                assert p not in pair_owners
                pair_owners.add(p)
        for h in range(1, min(d, 3)+1):
            chosen = RNG.sample(range(len(dirs)), h)
            W = {0}
            for j in chosen:
                for vector in (dirs[j], omega4(dirs[j], d)):
                    W |= {w ^ vector for w in W}
            assert len(W) <= 4**h
            batch = [b for j in chosen for b in factors[j]]
            batch_edges = square_edges(batch)
            assert len(batch_edges) == h*n
            assert all((u ^ v) in W for u, v in batch_edges)
    dirs, factors = affine_f4_factors(2, random_orders=False)
    assert dirs == [1, 4, 5, 6, 7]
    cycles = [
        [0, 8, 3, 10, 12, 14, 15, 13, 11, 9, 1, 6, 4, 2, 5, 7],
        [0, 5, 4, 1, 3, 11, 14, 10, 15, 9, 12, 13, 8, 2, 7, 6],
        [0, 11, 12, 6, 2, 10, 13, 9, 14, 8, 15, 7, 1, 5, 3, 4],
        [0, 10, 11, 2, 9, 3, 7, 13, 4, 14, 6, 15, 5, 12, 8, 1],
        [0, 2, 3, 6, 13, 5, 14, 7, 12, 4, 15, 11, 1, 10, 8, 9]]
    verify_partition([b for f in factors for b in f], cycles)
    print('F4 palette barrier: d=2,3,4 incidence/degree/span checks; d=2 five-Hamilton certificate')


def orbit_square_system(s, offsets):
    h = 2 * s
    squares = []
    for a in offsets:
        for x in range(s):
            squares.append((x, h + (x + a) % h, x + s, h + (x + a + s) % h))
    return squares


def orbit_partition(s, offsets):
    h = 2 * s
    S = sorted(set(offsets) | {a + s for a in offsets})
    assert len(S) == 2 * len(offsets)
    gaps = [(S[(i + 1) % len(S)] - S[i]) % h for i in range(len(S))]
    assert all(gaps) and sum(gaps) == h
    a = 0 if sum(gaps[::2]) <= sum(gaps[1::2]) else 1
    cycles = []
    for j in range(a, a + len(S), 2):
        x, y = S[j % len(S)], S[(j + 1) % len(S)]
        used = set()
        for root in range(h):
            if root in used:
                continue
            c, u = [], root
            while u not in used:
                used.add(u)
                c.extend((u, h + (u + x) % h))
                u = (u + x - y) % h
            assert u == root
            cycles.append(c)
    assert len(cycles) <= s
    verify_partition(orbit_square_system(s, offsets), cycles)
    return cycles


def test_overlap_and_hubs():
    checks = 0
    for s in range(2, 25):
        for _ in range(8):
            A = RNG.sample(range(s), RNG.randint(1, s))
            orbit_partition(s, A)
            checks += 1
        for t in range(2, s + 1, 2):
            C = orbit_partition(s, list(range(t)))
            # The better gap-pairing need not select the all-unit-gap choice;
            # explicitly construct the Hamilton pairing separately below.
            h = 2*s
            H = []
            for base in (0, s):
                for a in range(0, t, 2):
                    pair = [base+a, base+a+1]
                    x = 0
                    c = []
                    for _ in range(h):
                        c.extend((x, h + (x + pair[0]) % h))
                        x = (x + pair[0] - pair[1]) % h
                    assert x == 0
                    H.append(c)
            assert len(H) == t and all(len(c) == 4*s for c in H)
            verify_partition(orbit_square_system(s, list(range(t))), H)
    print('unbounded pair-overlap orbit partitions:', checks, 'random offset sets')

    # K_{2,2k}: every simple cycle uses exactly two leaves and has length 4.
    for k in range(1, 9):
        sq = [(0, 2+2*i, 1, 3+2*i) for i in range(k)]
        verify_partition(sq, sq)
        assert len(square_edges(sq)) == 4*k
        assert all(len({0, 1, a, b}) == 4 for a, b in combinations(range(2, 2+2*k), 2))

    sizes = [2, 4, 6, 8, 10]
    nxt = 2
    all_squares, output = [], []
    for h in sizes:
        X = [0, 1] + list(range(nxt, nxt + h - 2))
        nxt += h - 2
        Y = list(range(nxt, nxt + h))
        nxt += h
        for i in range(0, h, 2):
            for j in range(0, h, 2):
                all_squares.append((X[i], Y[j], X[i+1], Y[j+1]))
        for j in range(h // 2):
            c = []
            for i in range(h):
                c.extend((X[i], Y[(i + 2*j) % h]))
            output.append(c)
    verify_partition(all_squares, output)
    assert len(output) == sum(sizes)//2
    assert sum(0 in b and 1 in b for b in all_squares) == sum(sizes)//2
    assert 2*len(output) == sum(1 for e in square_edges(all_squares) if 0 in e)
    print('two-hub arbitrary-overlap exact partition:', len(all_squares), 'squares ->', len(output), 'cycles')


def perm_comp(p, q):
    return tuple(q[i] for i in p)


def perm_powers(p):
    cur = tuple(range(len(p)))
    ans = []
    for _ in range(3):
        cur = perm_comp(cur, p)
        ans.append(cur)
    assert perm_comp(cur, p) == tuple(range(len(p)))
    return ans


def no_short_relations(perms, bound):
    ident = tuple(range(len(perms[0])))
    powers = [perm_powers(p) for p in perms]
    states = [(ident, -1)]
    checked = 0
    for _ in range(bound):
        more = []
        for w, prev in states:
            for i, pp in enumerate(powers):
                if i == prev:
                    continue
                for p in pp:
                    z = perm_comp(w, p)
                    assert z != ident
                    checked += 1
                    more.append((z, i))
        states = more
    return checked


def finite_group(perms):
    ident = tuple(range(len(perms[0])))
    gen = [p for pp in perms for p in perm_powers(pp)]
    seen = {ident: 0}
    todo = [ident]
    for w in todo:
        for p in gen:
            q = perm_comp(w, p)
            if q not in seen:
                seen[q] = len(todo)
                todo.append(q)
    return todo, seen


def group_factors(perms):
    group, index = finite_group(perms)
    factors = []
    for p in perms:
        seen = set()
        squares = []
        for g in group:
            if g in seen:
                continue
            orbit = []
            q = g
            for _ in range(4):
                assert q not in seen
                seen.add(q)
                orbit.append(index[q])
                q = perm_comp(q, p)
            assert q == g
            order = RNG.choice(ORDERS)
            squares.append(tuple(orbit[i] for i in order))
        assert len(seen) == len(group)
        factors.append(squares)
    return group, factors


def test_partial_action():
    # Concrete execution of the free-product ball completion used in the proof.
    t, L = 3, 3
    words = [()]
    layer = [()]
    for _ in range(L):
        layer = [w + ((i, e),) for w in layer for i in range(t)
                 if not w or w[-1][0] != i for e in (1, 2, 3)]
        words.extend(layer)
    ix = {w: j for j, w in enumerate(words)}
    assert len(ix) == len(words)
    size = 4 * len(words)
    perms = []
    for i in range(t):
        bases = {w[:-1] if w and w[-1][0] == i else w for w in words}
        cursor = len(words)
        P = [-1] * size
        for base in sorted(bases):
            coset = [base] + [base + ((i, e),) for e in (1, 2, 3)]
            slots = []
            for w in coset:
                if w in ix:
                    slots.append(ix[w])
                else:
                    slots.append(cursor); cursor += 1
            for e in range(4):
                P[slots[e]] = slots[(e + 1) % 4]
        assert cursor <= size and (size-cursor) % 4 == 0
        for start in range(cursor, size, 4):
            for e in range(4):
                P[start+e] = start + (e+1) % 4
        assert sorted(P) == list(range(size))
        perms.append(P)
    for w in words:
        v = ix[()]
        for i, e in w:
            for _ in range(e):
                v = perms[i][v]
        assert v == ix[w]
    print('completed free-product action:', len(words), 'normal forms on', size, 'points')


def test_group():
    perms = [
        (7, 3, 6, 5, 1, 4, 0, 2), (6, 4, 5, 7, 2, 1, 3, 0),
        (5, 4, 0, 1, 6, 7, 3, 2), (4, 2, 0, 6, 1, 3, 7, 5)]
    checked = no_short_relations(perms, 4)
    group, factors = group_factors(perms)
    n = len(group)
    assert n == 20160 and len(factors) == 4
    pair_owners = set()
    for b in (q for f in factors for q in f):
        for x, y in combinations(b, 2):
            z = edge(x, y)
            assert z not in pair_owners
            pair_owners.add(z)
    out, lengths = [], []
    for j in (0, 2):
        c, lens = parallel_square_switch(factors[j], factors[j+1])
        out.extend(c)
        lengths.extend(lens)
    verify_partition([q for f in factors for q in f], out)
    assert min(lengths) > 4
    assert len(out) <= n * 2 / 5
    print('finite quotient:', checked, 'nontrivial reduced words; n=', n,
          'input squares=', n, 'output cycles=', len(out), 'min switch length=', min(lengths))


def path_twin_certificate(L):
    assert L >= 2
    v = lambda i, b: 2*i + b
    squares = [(v(i, 0), v(i+1, 0), v(i, 1), v(i+1, 1)) for i in range(L)]
    red = [v(0, 0)] + [v(i, 0) for i in range(1, L+1)] + [v(i, 1) for i in range(L-1, 0, -1)]
    blue = ([v(0, 1)] + [v(i, (i-1) % 2) for i in range(1, L)] + [v(L, 1)] +
            [v(i, 1 - (i-1) % 2) for i in range(L-1, 0, -1)])
    verify_partition(squares, [red, blue])
    for c in (red, blue):
        projected = Counter(edge(c[i]//2, c[(i+1) % len(c)]//2) for i in range(len(c)))
        assert projected == Counter({(i, i+1): 2 for i in range(L)})


def projective_points(q):
    assert is_prime(q)
    z = set()
    for xyz in product(range(q), repeat=3):
        if not any(xyz):
            continue
        k = next(x for x in xyz if x)
        inv = pow(k, -1, q)
        z.add(tuple(x * inv % q for x in xyz))
    return sorted(z)


def test_reduction_obstacles():
    for L in range(2, 31):
        path_twin_certificate(L)
    for q in (3, 5, 7, 11):
        P = projective_points(q)
        N = q*q + q + 1
        assert len(P) == N
        lines = [set(i for i, p in enumerate(P) if sum(x*y for x, y in zip(p, a)) % q == 0) for a in P]
        assert all(len(s) == q+1 for s in lines)
        for a, b in combinations(lines, 2):
            assert len(a & b) == 1
        m, n = (q+1)*N, 2*N
        assert all(sum(i in l for l in lines) == q+1 for i in range(N))
        assert m == sum(map(len, lines)) and (q+1) % 2 == 0
        print('projective C4-free even obstruction q=', q, 'n=', n, 'm=', m,
              'helpers >= ceil(m/3)=', (m+2)//3)
    print('path twin blowups: 29 actual two-cycle partitions; projection is zero mod 2')


def main():
    test_incidence_switch()
    test_random_incidence()
    test_affine()
    test_affine_exhaustive()
    test_local_traps()
    test_f4_palette_barrier()
    test_overlap_and_hubs()
    test_partial_action()
    test_group()
    test_reduction_obstacles()
    print('ALL CERTIFICATES PASSED')


if __name__ == '__main__':
    main()
