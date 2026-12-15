#!/usr/bin/env python3
"""Finite checks for InterlaceGlobal184Research.md.

All infinite assertions in the note have separate proofs.  This checker uses
only Python's standard library; its finite checks are not substitutes for
those proofs.  In particular, it does not prove or disprove Erdős--Gallai.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, gcd, log
from random import Random


def permutation_cycles(p):
    n = len(p)
    assert sorted(p) == list(range(n))
    seen = set()
    ans = []
    for i in range(n):
        if i in seen:
            continue
        a = []
        j = i
        while j not in seen:
            seen.add(j)
            a.append(j)
            j = p[j]
        assert j == i
        ans.append(tuple(a))
    return ans


def rank2(rows):
    """GF(2) row rank, rows represented as nonnegative Python integers."""
    basis = {}
    for row in rows:
        x = row
        while x:
            h = x.bit_length() - 1
            if h in basis:
                x ^= basis[h]
            else:
                basis[h] = x
                break
    return len(basis)


def rotations(heads):
    d = defaultdict(list)
    for i, x in enumerate(heads):
        d[x].append(i)
    return dict(d)


def successor(t):
    m = len(t)
    return [(t[i] + 1) % m for i in range(m)]


def matrix_data(t):
    """Build U,V,R,M in the note for P=(0 1 ... m-1)."""
    m = len(t)
    assert m > 0
    u, v, r = [], [], []
    for cyc in permutation_cycles(t):
        for j in range(1, len(cyc)):
            x, y = cyc[0], cyc[j]
            lo, hi = sorted((x, y))
            u.append((1 << x) ^ (1 << y))
            v.append((1 << cyc[j - 1]) ^ (1 << y))
            r.append(((1 << (hi + 1)) - 1) ^ ((1 << (lo + 1)) - 1))
    s = len(u)
    # Check both the exact factorization and D R = U, not just the nullities.
    for j in range(m):
        col = 0
        for h in range(s):
            if (v[h] >> j) & 1:
                col ^= u[h]
        assert col == ((1 << j) ^ (1 << t[j]))
    for h in range(s):
        z = r[h]
        prev = (z >> 1) | ((z & 1) << (m - 1))
        assert z ^ prev == u[h]
        assert v[h].bit_count() == 2
    rows = []
    for i in range(s):
        row = 1 << i
        for j in range(s):
            if (v[i] & r[j]).bit_count() & 1:
                row ^= 1 << j
        rows.append(row)
    return u, v, r, rows


def verify_matrix_case(heads, t, check_reflections=True):
    m = len(heads)
    assert len(t) == m and sorted(t) == list(range(m))
    assert all(heads[i] == heads[t[i]] for i in range(m))
    q = successor(t)
    circuits = permutation_cycles(q)
    owner = {}
    for h, cyc in enumerate(circuits):
        for i in cyc:
            owner[i] = h
    u, v, r, mat = matrix_data(t)
    s = len(r)
    rank = rank2(mat)
    assert len(circuits) == 1 + s - rank
    assert rank % 2 == 0  # follows independently from permutation signs
    for pos in rotations(heads).values():
        x = pos[0]
        w_rows = []
        for y in pos[1:]:
            row = 0
            for j, arc in enumerate(r):
                if ((arc >> x) ^ (arc >> y)) & 1:
                    row |= 1 << j
            w_rows.append(row)
        h = len({owner[i] for i in pos})
        assert h == 1 + rank2(mat + w_rows) - rank
        assert (h == len(pos)) == (rank2(mat + w_rows) == rank + len(pos) - 1)
    if check_reflections:
        aa, bb = two_involutions(t)
        assert all(aa[aa[i]] == i and bb[bb[i]] == i for i in range(m))
        assert all(heads[aa[i]] == heads[i] == heads[bb[i]] for i in range(m))
        assert [bb[aa[i]] for i in range(m)] == t
    return circuits, mat


def exhaustive_permutation_checks():
    """Check the binary formulas for every permutation on at most 8 items."""
    tested = 0
    for size in range(1, 9):
        for t in permutations(range(size)):
            verify_matrix_case([0] * size, list(t))
            tested += 1
    return tested


def two_involutions(t):
    """t = b after a, with a,b involutions on each t-cycle."""
    a = list(range(len(t)))
    b = list(range(len(t)))
    for cyc in permutation_cycles(t):
        k = len(cyc)
        for j, x in enumerate(cyc):
            a[x] = cyc[(-j) % k]
            b[x] = cyc[(1 - j) % k]
    return a, b


def interlace(a, b):
    x, y = sorted(a)
    z, w = sorted(b)
    assert len({x, y, z, w}) == 4
    return x < z < y < w or z < x < w < y


def verify_involution(heads, t):
    assert all(t[t[i]] == i for i in range(len(t)))
    circuits, mat = verify_matrix_case(heads, t)
    pairs = [cyc for cyc in permutation_cycles(t) if len(cyc) == 2]
    expected = []
    for a in pairs:
        row = 0
        for j, b in enumerate(pairs):
            if a != b and interlace(a, b):
                row |= 1 << j
        expected.append(row)
    assert mat == expected
    assert len(circuits) == 1 + len(pairs) - rank2(expected)


def local_random_permutation(heads, rng):
    t = list(range(len(heads)))
    for pos in rotations(heads).values():
        shuffled = pos[:]
        rng.shuffle(shuffled)
        for a, b in zip(pos, shuffled):
            t[a] = b
    return t


def random_involution(heads, rng):
    t = list(range(len(heads)))
    for pos in rotations(heads).values():
        pos = pos[:]
        rng.shuffle(pos)
        while len(pos) >= 2:
            a = pos.pop()
            if rng.randrange(4) == 0:
                continue
            b = pos.pop()
            t[a], t[b] = b, a
    return t


def euler_word(n, edges):
    """Return a vertex-closed Euler word for a connected nonempty even graph."""
    adj = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        assert a != b
        adj[a].append((b, j))
        adj[b].append((a, j))
    assert all(len(a) % 2 == 0 for a in adj)
    start = next(i for i in range(n) if adj[i])
    stack, out, used = [start], [], set()
    while stack:
        x = stack[-1]
        while adj[x] and adj[x][-1][1] in used:
            adj[x].pop()
        if adj[x]:
            y, j = adj[x].pop()
            used.add(j)
            stack.append(y)
        else:
            out.append(stack.pop())
    out.reverse()
    assert len(used) == len(edges) and len(out) == len(edges) + 1
    assert out[0] == out[-1]
    assert {tuple(sorted(e)) for e in edges} == {
        tuple(sorted((out[i], out[i + 1]))) for i in range(len(edges))
    }
    return out


def is_connected_on_support(n, edges):
    if not edges:
        return False
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    active = {x for x in range(n) if adj[x]}
    todo = [next(iter(active))]
    seen = set(todo)
    while todo:
        for y in adj[todo.pop()]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen == active


def simple_state(heads, t):
    return all(len(c) == len({heads[i] for i in c}) for c in permutation_cycles(successor(t)))


def baseline_partition(n, edges):
    """Construct and edge-check the classical-order bound (0.1)."""
    assert n >= 1
    original = {tuple(sorted(e)) for e in edges}
    assert len(original) == len(edges)
    assert all(0 <= a < b < n for a, b in original)
    adj = [set() for _ in range(n)]
    for a, b in original:
        adj[a].add(b)
        adj[b].add(a)

    # A T-join inside a spanning forest makes the remainder even.
    parent = [None] * n
    visited, order, components = set(), [], 0
    for root in range(n):
        if root in visited:
            continue
        components += 1
        visited.add(root)
        stack = [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for w in sorted(adj[v]):
                if w not in visited:
                    visited.add(w)
                    parent[w] = v
                    stack.append(w)
    parity = [len(a) % 2 for a in adj]
    singles = []
    for v in reversed(order):
        if parent[v] is not None and parity[v]:
            p = parent[v]
            singles.append(tuple(sorted((v, p))))
            parity[v] ^= 1
            parity[p] ^= 1
    assert not any(parity)
    assert len(set(singles)) == len(singles) <= n - components
    remaining = original - set(singles)
    cycles, long_count = [], 0
    while remaining:
        adj = [set() for _ in range(n)]
        for a, b in remaining:
            adj[a].add(b)
            adj[b].add(a)
        assert all(len(a) % 2 == 0 for a in adj)
        e = len(remaining)
        if e > n:
            # Hold e and n fixed while pruning to a high-minimum-degree core.
            active = set(range(n))
            while True:
                low = next((v for v in sorted(active)
                            if n * len(adj[v] & active) <= e), None)
                if low is None:
                    break
                active.remove(low)
            assert active
            assert all(n * len(adj[v] & active) > e for v in active)
        else:
            # Every non-isolated vertex of an even graph has degree >= 2.
            active = {v for v in range(n) if adj[v]}
            assert active and all(len(adj[v] & active) >= 2 for v in active)

        # A path maximal at its last endpoint suffices; no exponential
        # longest-path computation is needed.
        path = [min(active)]
        while True:
            options = (adj[path[-1]] & active) - set(path)
            if not options:
                break
            path.append(min(options))
        first = min(path.index(v) for v in adj[path[-1]] & active)
        cycle = path[first:]
        assert len(cycle) >= 3 and len(set(cycle)) == len(cycle)
        if e > n:
            assert n * len(cycle) > e
            long_count += 1
        ce = {tuple(sorted((a, b)))
              for a, b in zip(cycle, cycle[1:] + cycle[:1])}
        assert len(ce) == len(cycle) and ce <= remaining
        remaining -= ce
        cycles.append((cycle, ce))

    used = set(singles)
    for _, ce in cycles:
        assert not (used & ce)
        used |= ce
    assert used == original
    count = len(singles) + len(cycles)
    bound = n * log(max(1, len(original) / n)) + 4 * n / 3
    assert count <= bound + 1e-9
    return len(singles), len(cycles), long_count


def baseline_checks(rng):
    """Exhaust small graphs and exercise the algorithm on larger random ones."""
    exhaustive = max_long = 0
    for n in range(1, 7):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            edges = [e for i, e in enumerate(all_edges) if (mask >> i) & 1]
            _, _, long_count = baseline_partition(n, edges)
            max_long = max(max_long, long_count)
            exhaustive += 1
    for _ in range(200):
        n = rng.randint(7, 65)
        density = rng.random()
        edges = [e for e in combinations(range(n), 2) if rng.random() < density]
        _, _, long_count = baseline_partition(n, edges)
        max_long = max(max_long, long_count)
    return exhaustive, 200, max_long


def small_even_graphs():
    graphs = states = 0
    for n in range(3, 7):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            edges = [e for i, e in enumerate(all_edges) if mask >> i & 1]
            deg = [0] * n
            for a, b in edges:
                deg[a] += 1
                deg[b] += 1
            if any(d % 2 for d in deg) or not is_connected_on_support(n, edges):
                continue
            graphs += 1
            w = euler_word(n, edges)
            heads = w[1:]
            occ = rotations(heads)
            assert all(len(v) <= 2 for v in occ.values())
            doubles = [v for v in occ.values() if len(v) == 2]
            for switches in range(1 << len(doubles)):
                t = list(range(len(heads)))
                for j, (a, b) in enumerate(doubles):
                    if switches >> j & 1:
                        t[a], t[b] = b, a
                verify_involution(heads, t)
                states += 1
    return graphs, states


def k5_example():
    w = [0, 3, 2, 0, 4, 3, 1, 2, 4, 1, 0]
    heads = w[1:]
    occ = rotations(heads)
    assert all(len(p) == 2 for p in occ.values())
    good = []
    for bits in range(32):
        t = list(range(10))
        for vertex, (a, b) in occ.items():
            if bits >> vertex & 1:
                t[a], t[b] = b, a
        verify_involution(heads, t)
        if simple_state(heads, t):
            good.append((bits, len(permutation_cycles(successor(t)))))
    assert len(good) == 6 and min(q for _, q in good) == 2
    assert (4, 2) in good and not any(bits == 31 for bits, _ in good)
    all_swaps = list(range(10))
    for a, b in occ.values():
        all_swaps[a], all_swaps[b] = b, a
    bad = permutation_cycles(successor(all_swaps))
    assert sorted(map(len, bad)) == [3, 7]
    assert not simple_state(heads, all_swaps)
    return good


def enumerate_simple_cycles(n, edges, directed):
    """Enumerate cycles once by requiring the least vertex first."""
    adj = [[] for _ in range(n)]
    for x, y in edges:
        adj[x].append(y)
        if not directed:
            adj[y].append(x)
    ans = []
    for root in range(n):
        def rec(path, seen):
            x = path[-1]
            for y in adj[x]:
                if y == root:
                    if len(path) >= 3 and (directed or path[1] < path[-1]):
                        ans.append(tuple(path))
                elif y > root and y not in seen:
                    rec(path + [y], seen | {y})
        rec([root], {root})
    return ans


def partition_sizes(n, edges, directed):
    """Return the set of counts of all exact simple-cycle partitions."""
    key = (lambda a, b: (a, b)) if directed else (lambda a, b: tuple(sorted((a, b))))
    edge_id = {key(a, b): i for i, (a, b) in enumerate(edges)}
    assert len(edge_id) == len(edges)
    cs = enumerate_simple_cycles(n, edges, directed)
    masks = []
    for c in cs:
        mask = 0
        for a, b in zip(c, c[1:] + c[:1]):
            mask |= 1 << edge_id[key(a, b)]
        masks.append(mask)
    by_edge = [[] for _ in edges]
    for mask in masks:
        for i in range(len(edges)):
            if mask >> i & 1:
                by_edge[i].append(mask)

    @lru_cache(None)
    def counts(remaining):
        if not remaining:
            return frozenset([0])
        low = (remaining & -remaining).bit_length() - 1
        out = set()
        for mask in by_edge[low]:
            if mask & remaining == mask:
                out.update(1 + z for z in counts(remaining ^ mask))
        return frozenset(out)

    return cs, counts((1 << len(edges)) - 1)


def parity_gadget():
    # x=0, y=1; triangles 0-2-3-0 and 1-4-5-1.
    # Cross paths: 0->1, 0->6->1, 1->7->0, 1->8->0.
    w = [0, 2, 3, 0, 1, 4, 5, 1, 7, 0, 6, 1, 8, 0]
    arcs = list(zip(w, w[1:]))
    assert len(arcs) == 13 and len({tuple(sorted(e)) for e in arcs}) == 13
    deg = Counter(x for e in arcs for x in e)
    assert deg == {0: 6, 1: 6, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2, 7: 2, 8: 2}
    heads = w[1:]
    occ = rotations(heads)
    assert len(occ[0]) == len(occ[1]) == 3
    undirected_cycles, undirected_counts = partition_sizes(9, arcs, False)
    directed_cycles, directed_counts = partition_sizes(9, arcs, True)
    assert undirected_counts == directed_counts == {4}
    outcomes = Counter()
    for shifts in product(range(3), repeat=2):
        t = list(range(13))
        for x, shift in zip((0, 1), shifts):
            p = occ[x]
            for j, i in enumerate(p):
                t[i] = p[(j + shift) % 3]
        cs, _ = verify_matrix_case(heads, t)
        outcomes[len(cs)] += 1
        assert len(cs) % 2 == 1 and not simple_state(heads, t)
    assert outcomes == {1: 4, 3: 5}
    # Test every local permutation, demonstrating that non-rotation states do
    # contain the two directed simple-cycle partitions.
    simple = []
    for px in permutations(occ[0]):
        for py in permutations(occ[1]):
            t = list(range(13))
            for v, perm in ((0, px), (1, py)):
                for a, b in zip(occ[v], perm):
                    t[a] = b
            if simple_state(heads, t):
                simple.append(t)
    assert len(simple) == 2
    return len(undirected_cycles), len(directed_cycles), outcomes


def orientation_gap():
    w = [0, 1, 2, 5, 0, 2, 4, 1, 3, 4, 0]
    arcs = list(zip(w, w[1:]))
    assert len({tuple(sorted(e)) for e in arcs}) == 10
    dc, ds = partition_sizes(6, arcs, True)
    uc, us = partition_sizes(6, arcs, False)
    assert max(map(len, dc)) == 4
    assert min(ds) == 3 and min(us) == 2
    return len(dc), len(uc), sorted(ds), sorted(us)


def generate_involutions(pos):
    if not pos:
        yield ()
        return
    a = pos[0]
    for rest in generate_involutions(pos[1:]):
        yield rest
    for i in range(1, len(pos)):
        b = pos[i]
        remain = pos[1:i] + pos[i + 1:]
        for rest in generate_involutions(remain):
            yield ((a, b),) + rest


def flower_check():
    tested = 0
    for petals in range(3, 10):
        w = [0]
        for j in range(petals):
            w += [2*j + 1, 2*j + 2, 0]
        heads = w[1:]
        pos = rotations(heads)[0]
        assert len(pos) == petals
        for pairs in generate_involutions(pos):
            t = list(range(len(heads)))
            for a, b in pairs:
                t[a], t[b] = b, a
            q = len(permutation_cycles(successor(t)))
            assert q <= 1 + petals // 2 < petals
            assert not simple_state(heads, t)
            tested += 1
    return tested


def set_partitions(n):
    a = [0] * n
    def rec(i, mx):
        if i == n:
            yield tuple(a)
            return
        for z in range(mx + 2):
            a[i] = z
            yield from rec(i + 1, max(mx, z))
    yield from rec(1, 0)


def noncrossing(part):
    for a, b, c, d in combinations(range(len(part)), 4):
        if part[a] == part[c] and part[b] == part[d] and part[a] != part[b]:
            return False
    return True


def check_noncrossing_runs():
    counts = []
    interval_tests = 0
    for n in range(1, 10):
        good = 0
        for part in set_partitions(n):
            if not noncrossing(part):
                continue
            good += 1
            k = 1 + max(part)
            runs = sum(part[i] != part[(i + 1) % n] for i in range(n))
            assert runs <= 2 * (k - 1)
            # Exhaust every partition of the circle's displayed linear order
            # into nonempty intervals through n=8. Arbitrary disjoint groups
            # with gaps are dominated by expanding them to such a partition.
            if n <= 8:
                for cuts in range(1 << (n-1)):
                    intervals, left = [], 0
                    for j in range(1, n):
                        if cuts >> (j-1) & 1:
                            intervals.append((left, j))
                            left = j
                    intervals.append((left, n))
                    g = len(intervals)
                    e = sum(len(set(part[a:b])) for a, b in intervals)
                    assert e <= 2*k + g - 2
                    interval_tests += 1
        counts.append(good)
    return counts, interval_tests  # first list consists of Catalan numbers


def slope_tour(p, slopes):
    assert p >= 3 and p % 2 == 1
    assert len(slopes) == len(set(slopes)) and slopes[:2] == [0, 1]
    assert all(0 <= a < p for a in slopes)
    A = lambda x: x % p
    B = lambda x: p + x % p
    C = lambda x: 2*p + x % p
    word, groups = [A(0)], []
    # H_1: AB and BC from slope 1, CA from slope 0; step +2.
    for j in range(p):
        x = 2*j % p
        assert word[-1] == A(x)
        begin = len(word) - 1
        for a in slopes[2:]:
            word.extend([B(x+a), C(x+2*a), A(x)])
        groups.append((begin, len(word)-1, x))
        word.extend([B(x+1), C(x+2), A(x+2)])
    assert word[-1] == A(0)
    # H_0: AB and BC from slope 0, CA from slope 1; step -2.
    for j in range(p):
        x = -2*j % p
        assert word[-1] == A(x)
        word.extend([B(x), C(x), A(x-2)])
    assert len(word) == 3*p*len(slopes) + 1 and word[-1] == word[0]
    arcs = list(zip(word, word[1:]))
    assert len({tuple(sorted(e)) for e in arcs}) == len(arcs)
    deg = Counter(v for e in arcs for v in e)
    assert len(deg) == 3*p and set(deg.values()) == {2*len(slopes)}
    return word, groups


def slope_hamiltons(p, slopes, mode='successor'):
    A = lambda x: x % p
    B = lambda x: p + x % p
    C = lambda x: 2*p + x % p
    t = len(slopes)
    if mode == 'successor':
        pi = {a: slopes[(j+1) % t] for j, a in enumerate(slopes)}
    else:
        assert mode == 'adjacent' and slopes == list(range(t))
        pi = {}
        start = 0
        if t % 2:
            assert t >= 3
            pi.update({0: 1, 1: 2, 2: 0})
            start = 3
        for a in range(start, t, 2):
            pi[a], pi[a+1] = a+1, a
    assert set(pi) == set(slopes) == set(pi.values())
    ans = {}
    for a in slopes:
        b = pi[a]
        step = 2*(a-b) % p
        assert gcd(p, step) == 1
        cycle, x = [], 0
        for _ in range(p):
            cycle.extend([A(x), B(x+a), C(x+2*a)])
            x = (x + step) % p
        assert x == 0 and len(cycle) == len(set(cycle)) == 3*p
        ans[a] = cycle
    return ans, pi


def crossing_of_blocks(block_a, block_b):
    seq = sorted([(i, 0) for i in block_a] + [(i, 1) for i in block_b])
    labels = [b for _, b in seq]
    return any(labels[i] == labels[k] != labels[j] == labels[l]
               for i, j, k, l in combinations(range(len(labels)), 4))


def family_check(p, t, do_switches=True, mode='successor'):
    slopes = list(range(t))
    word, groups = slope_tour(p, slopes)
    hams, pi = slope_hamiltons(p, slopes, mode)
    pred = {b: a for a, b in pi.items()}
    arcs = list(zip(word, word[1:]))
    edge_index = {e: i for i, e in enumerate(arcs)}
    assert len(edge_index) == len(arcs)
    color, final_q = {}, [None] * len(arcs)
    for a, c in hams.items():
        ce = list(zip(c, c[1:] + c[:1]))
        for i, e in enumerate(ce):
            assert e not in color and e in edge_index
            color[e] = a
            final_q[edge_index[e]] = edge_index[ce[(i+1) % len(ce)]]
    assert set(color) == set(arcs)
    assert len(permutation_cycles(final_q)) == t
    heads = word[1:]
    target = [(j - 1) % len(arcs) for j in final_q]
    assert all(heads[i] == heads[target[i]] for i in range(len(arcs)))
    assert simple_state(heads, target)
    # Each protected triangle has colors [a,a,pi^{-1}(a)].
    active = set(slopes[2:]) | {pred[a] for a in slopes[2:]}
    assert len(active) >= t-2
    for begin, end, _ in groups:
        got = [color[arcs[i]] for i in range(begin, end)]
        expected = [z for j in range(2, t) for z in (slopes[j], slopes[j], pred[slopes[j]])]
        assert got == expected
    first = []
    for begin, end, _ in groups:
        d = {}
        for i in range(begin, end):
            d.setdefault(color[arcs[i]], i)
        assert set(d) == active
        first.append(d)
    # Exact number of alternations using just the first occurrence of each
    # active color in each group (not all alternations of the two cycles).
    count = 0
    for a, b in combinations(sorted(active), 2):
        signs = [d[a] < d[b] for d in first]
        assert all(z == signs[0] for z in signs)
        count += comb(len(signs), 2)
    assert count == comb(len(active), 2) * comb(p, 2)
    lost = sum(final_q[i] != (i+1) % len(arcs) for i in range(len(arcs)))
    protected = p*(t-2)
    assert lost >= protected
    merges = splits = None  # None means these individual switches were not simulated.
    if do_switches:
        merges = splits = 0
        aa, bb = two_involutions(target)
        q = [(i+1) % len(arcs) for i in range(len(arcs))]
        for inv in (bb, aa):
            assert all(inv[inv[i]] == i and heads[inv[i]] == heads[i] for i in range(len(inv)))
            for i in range(len(inv)):
                j = inv[i]
                if i >= j:
                    continue
                z = q[i]
                while z != i and z != j:
                    z = q[z]
                if z == j:
                    splits += 1
                else:
                    merges += 1
                q[i], q[j] = q[j], q[i]
        assert q == final_q
        assert splits - merges == t-1
        assert 2*(splits+merges) >= lost >= protected
        assert 4*merges >= protected - 2*(t-1)
    # For the small instances also verify the full compression and rank test.
    if p <= 7:
        verify_matrix_case(heads, target)
    return protected, lost, splits, merges, count


def random_split_checks(p, t, samples, rng):
    word, groups = slope_tour(p, list(range(t)))
    heads = word[1:]
    m = len(heads)
    bounds = []
    for _ in range(samples):
        pending, finished, overlap_sum = [tuple(range(m))], [], 0
        while pending:
            c = pending.pop()
            loc = rotations([heads[i] for i in c])
            repeated = [v for v in loc.values() if len(v) >= 2]
            if not repeated:
                finished.append(c)
                continue
            a, b = sorted(rng.sample(rng.choice(repeated), 2))
            left = c[a+1:b+1]
            right = c[b+1:] + c[:a+1]
            assert left and right
            overlap_sum += len({heads[i] for i in left} & {heads[i] for i in right})
            pending.extend([left, right])
        labels = [None] * m
        for j, c in enumerate(finished):
            assert len({heads[i] for i in c}) == len(c)
            for i in c:
                assert labels[i] is None
                labels[i] = j
            for i, nxt in zip(c, c[1:] + c[:1]):
                assert heads[i] == word[nxt]
        assert all(x is not None for x in labels)
        assert overlap_sum == 3*p*(t-1)
        k = len(finished)
        incidences = sum(len(set(labels[a:b])) for a, b, _ in groups)
        assert incidences >= p*(t-2)
        assert incidences <= 2*k+p-2
        assert 2*k >= p*(t-3)+2
        runs = sum(labels[i] != labels[(i+1) % m] for i in range(m))
        assert runs <= 2*(k-1)
        for a, b in combinations(finished, 2):
            merged = sorted([(i, 0) for i in a] + [(i, 1) for i in b])
            r = sum(merged[i][1] != merged[(i+1) % len(merged)][1]
                    for i in range(len(merged)))
            assert r <= 2
        bounds.append(k)
    return min(bounds), max(bounds)


def split_optimal(word, make_witness=True):
    """Exact DP for directed, split-only simple cycles of a closed word.

    The parent cycle containing the first edge uses an increasing subsequence
    of edges. Each gap between its consecutive edges is a closed subword and
    must be independently split. A bit mask ensures the parent is simple.
    """
    length = len(word)-1
    assert length > 0 and word[0] == word[-1]
    f = [dict() for _ in word]
    choice = {}
    for i in range(length+1):
        f[i][i] = 0
    total_states = 0
    for ell in range(1, length+1):
        for i in range(length-ell+1):
            j = i+ell
            if word[i] != word[j]:
                continue
            assert word[i] != word[i+1]  # no graph loops in tested examples
            root = word[i]
            init_mask = (1 << word[i]) | (1 << word[i+1])
            states = [dict() for _ in range(j+1)]
            parents = {}
            states[i+1][init_mask] = 0
            best, terminal = length+1, None
            for pos in range(i+1, j):
                if not states[pos]:
                    continue
                for k in range(pos, j):
                    if word[pos] != word[k] or k not in f[pos]:
                        continue
                    gap = f[pos][k]
                    nxt = word[k+1]
                    for mask, cost0 in states[pos].items():
                        cost = cost0 + gap
                        if cost >= best:
                            continue
                        if nxt == root:
                            if j in f[k+1]:
                                val = 1 + cost + f[k+1][j]
                                if val < best:
                                    best, terminal = val, (pos, mask, k)
                        elif not (mask >> nxt) & 1:
                            newmask = mask | (1 << nxt)
                            if cost < states[k+1].get(newmask, length+1):
                                states[k+1][newmask] = cost
                                parents[k+1, newmask] = (pos, mask, k)
            assert terminal is not None and best <= length
            f[i][j] = best
            total_states += sum(len(d) for d in states)
            if make_witness:
                pos, mask, last = terminal
                picked, gaps = [last], [(pos, last), (last+1, j)]
                while (pos, mask) != (i+1, init_mask):
                    oldpos, oldmask, k = parents[pos, mask]
                    picked.append(k)
                    gaps.append((oldpos, k))
                    pos, mask = oldpos, oldmask
                picked.append(i)
                picked.reverse()
                choice[i, j] = (tuple(picked), tuple(g for g in gaps if g[0] < g[1]))
    if not make_witness:
        return f[0][length], total_states, None

    def unpack(i, j):
        if i == j:
            return []
        root, gaps = choice[i, j]
        answer = [root]
        for a, b in gaps:
            answer.extend(unpack(a, b))
        return answer

    witness = unpack(0, length)
    assert len(witness) == f[0][length]
    all_indices = []
    labels = [None] * length
    for lab, c in enumerate(witness):
        assert len(c) >= 3 and len(set(c)) == len(c)
        for i in c:
            labels[i] = lab
            all_indices.append(i)
        for i, j in zip(c, c[1:] + c[:1]):
            assert word[i+1] == word[j]
        assert len({word[i] for i in c}) == len(c)
    assert sorted(all_indices) == list(range(length))
    # More efficient than enumerating all quadruples: no two blocks alternate.
    for a, b in combinations(witness, 2):
        merged = sorted([(i, 0) for i in a] + [(i, 1) for i in b])
        runs = sum(merged[i][1] != merged[(i+1) % len(merged)][1]
                   for i in range(len(merged)))
        assert runs <= 2
    return f[0][length], total_states, witness


def brute_split(word):
    """Independent direct recurrence over circular subtrails, used at p=3."""
    heads = word[1:]
    def norm(c):
        j = c.index(min(c))
        return c[j:] + c[:j]

    @lru_cache(None)
    def rec(c):
        h = [heads[i] for i in c]
        if len(h) == len(set(h)):
            return 1
        occ = rotations(h)
        best = len(c)
        for positions in occ.values():
            for i, j in combinations(positions, 2):
                a = norm(c[i+1:j+1])
                b = norm(c[j+1:] + c[:i+1])
                best = min(best, rec(a) + rec(b))
        return best

    value = rec(tuple(range(len(heads))))
    return value, rec.cache_info().currsize


def main():
    rng = Random(1842026)
    print('universal-bound constructions (exhaustive, random, max long removals):',
          baseline_checks(rng))
    print('all transition permutations through size 8:', exhaustive_permutation_checks())
    for _ in range(4000):
        m = rng.randint(3, 38)
        heads = [rng.randrange(rng.randint(2, 11)) for _ in range(m)]
        t = local_random_permutation(heads, rng)
        verify_matrix_case(heads, t)
        verify_involution(heads, random_involution(heads, rng))
    print('arbitrary permutation and disjoint-chord cases:', 4000, 'each')
    print('connected even simple graphs and all local transition states:', small_even_graphs())
    print('K5 simple states (mask, number of cycles):', k5_example())
    print('9-vertex parity gadget (undirected/directed cycle counts, rotation outcomes):', parity_gadget())
    print('6-vertex orientation gap (directed/undirected cycles and partition sizes):', orientation_gap())
    print('single-matching flower states:', flower_check())
    print('noncrossing partitions through 9 positions:', check_noncrossing_runs())
    for p, t in [(3, 3), (5, 4), (5, 5), (7, 5), (7, 7),
                 (11, 4), (11, 8), (11, 11), (17, 17),
                 (31, 10), (31, 31), (53, 53), (101, 101)]:
        result = family_check(p, t, do_switches=(p <= 17))
        print('successor family p,t, protected,lost,splits,merges,canonical alternations:', p, t, *result)
    exhaustive_composite = 0
    for p in range(3, 32, 2):
        for t in range(2, p+1):
            family_check(p, t, do_switches=False, mode='adjacent')
            exhaustive_composite += 1
    print('odd moduli 3..31 and all consecutive-slope adjacent schemes:', exhaustive_composite)
    for p, t in [(9, 4), (9, 9), (15, 6), (15, 15), (25, 16), (25, 25), (81, 81)]:
        result = family_check(p, t, do_switches=(p <= 15), mode='adjacent')
        print('adjacent family odd modulus,t, protected,lost,splits,merges,alternations:', p, t, *result)
    for p, t in [(5, 5), (7, 7), (11, 6), (9, 9)]:
        print('100 random split-only decompositions p,t and range:',
              p, t, random_split_checks(p, t, 100, rng))
    for p in (3, 5, 7):
        w, _ = slope_tour(p, list(range(p)))
        val, states, witness = split_optimal(w)
        lower = (p*(p-3) + 3) // 2  # ceil((p*(p-3)+2)/2)
        assert val >= lower and witness is not None
        if p == 3:
            brute_val, nstates = brute_split(w)
            assert val == brute_val == 5
            print('p=3 independent brute split states:', nstates)
        assert val == {3: 5, 5: 12, 7: 29}[p]
        print('split-only exact DP p, optimum, states, proved lower:', p, val, states, lower)
    print('All finite checks passed; the universal Erdős--Gallai conjecture remains unresolved here.')


if __name__ == '__main__':
    main()
