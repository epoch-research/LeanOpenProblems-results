#!/usr/bin/env python3
"""Finite checks for MatroidCutSwitchResearch.md (Python standard library).

These are independent finite checks of the displayed constructions, not a
replacement for the all-n proofs.  The cut test reconstructs actual cycles,
keeps virtual-edge topological models, and checks every active model.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product
from math import ceil
import random
import sys


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c)
    return frozenset(edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c)))


def all_simple_cycles(vertices, edges):
    """Simple cycles in a simple graph, once up to rotation/reversal."""
    vertices = sorted(vertices)
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for start in vertices:
        def dfs(v, path, seen):
            if len(path) >= 3 and start in adj[v] and path[1] < path[-1]:
                yield tuple(path)
            for w in sorted(adj[v] - seen):
                if w > start:
                    yield from dfs(w, path + [w], seen | {w})
        yield from dfs(start, [start], {start})


def rank2(vectors):
    pivots = {}
    for x in vectors:
        while x:
            b = x.bit_length()
            if b not in pivots:
                pivots[b] = x
                break
            x ^= pivots[b]
    return len(pivots)


def xor_all(xs):
    z = 0
    for x in xs:
        z ^= x
    return z


# ---------------------------------------------------------------------------
# A 3-connected binary matroid with quadratic size and O(log rank) circuits.


def matroid_vectors(k, t):
    assert k >= 3 and t >= 1
    core = {1, 2, 3}
    parts = []
    for i in range(t):
        part = {a | (b << (2 + i * (k - 2)))
                for a in range(4) for b in range(1, 1 << (k - 2))}
        assert len(part) == (1 << k) - 4
        parts.append(part)
    full = core | set().union(*parts)
    assert len(full) == 3 + t * ((1 << k) - 4)
    return core, parts, sorted(full)


def binary_circuits(vectors):
    m = len(vectors)
    xors = [0] * (1 << m)
    circuits = []
    for mask in range(1, 1 << m):
        low = mask & -mask
        i = low.bit_length() - 1
        xors[mask] = xors[mask ^ low] ^ vectors[i]
        if xors[mask] == 0:
            s = mask.bit_count()
            vv = [vectors[j] for j in range(m) if (mask >> j) & 1]
            if rank2(vv) == s - 1:
                circuits.append(mask)
    return circuits


def exact_binary_tau(vectors, circuits):
    """Circuit-or-singleton optimum on a tiny explicitly enumerated matroid."""
    m = len(vectors)
    by_bit = [[] for _ in range(m)]
    for c in circuits:
        for i in range(m):
            if (c >> i) & 1:
                by_bit[i].append(c)
    @lru_cache(None)
    def dp(mask):
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length() - 1
        ans = 1 + dp(mask ^ bit)
        for c in by_bit[i]:
            if (c & mask) == c:
                ans = min(ans, 1 + dp(mask ^ c))
        return ans
    return dp((1 << m) - 1)


def verify_3connected(vectors):
    m = len(vectors)
    r = rank2(vectors)
    assert m >= 4
    # Every point lies on a 3-circuit, so no coloop / 1-element separation.
    assert all(rank2(vectors[:i] + vectors[i+1:]) == r for i in range(m))
    # Exact enumeration, with the first element fixed on one side.
    for mask in range(1, 1 << m, 2):
        if mask.bit_count() < 2 or m - mask.bit_count() < 2:
            continue
        a = [vectors[i] for i in range(m) if (mask >> i) & 1]
        b = [vectors[i] for i in range(m) if not ((mask >> i) & 1)]
        assert rank2(a) + rank2(b) - r >= 2


def explicit_matroid_partition(core, parts):
    """Core triangle and 4-circuits obtained by pairing x with x xor 1."""
    pieces = [set(core)]
    assert xor_all(core) == 0 and rank2(core) == 2
    for part in parts:
        unused = set(part)
        pairs = []
        while unused:
            x = min(unused)
            y = x ^ 1
            assert y in unused and y != x
            unused.remove(x)
            unused.remove(y)
            pairs.append((x, y))
        assert len(pairs) % 2 == 0
        for i in range(0, len(pairs), 2):
            c = set(pairs[i] + pairs[i+1])
            assert len(c) == 4 and xor_all(c) == 0 and rank2(c) == 3
            pieces.append(c)
    return pieces


def efficient_branch_partition(k):
    """Tile one branch with O(2^k/k) circuits, mostly of length Omega(k)."""
    assert k >= 8
    s = 1 << ((k // 2).bit_length() - 1)
    d = k - 2
    pieces = []
    for j in range(d):
        # Fix the first nonzero private coordinate.  The remaining h
        # coordinates give an affine slice with a separate marker bit.
        basis = [0, 1] + [2+i for i in range(j+1, d)]
        h, marker = len(basis), 1 << (2+j)
        def embed(x):
            return sum(1 << pos for i, pos in enumerate(basis) if (x >> i) & 1)
        if h >= s - 2:
            C = [0] + [1 << i for i in range(s-2)] + [(1 << (s-2))-1]
            images = list(range(1, s-1)) + [0] * (h - (s-2))
            pi = [0] * (1 << h)
            for x in range(1, 1 << h):
                low = x & -x
                pi[x] = pi[x ^ low] ^ images[low.bit_length()-1]
            assert {pi[x] for x in C} == set(range(s))
            for x in range(1 << h):
                if pi[x] == 0:
                    pieces.append({marker | embed(x ^ c) for c in C})
        else:
            # Each translate of U_0 in a small slice is a 4-circuit.
            for w in range(1 << (h-2)):
                pieces.append({marker | embed((w << 2) | u) for u in range(4)})
    return pieces


def verify_efficient_branch_partition():
    # k=16 reaches the first nontrivial 8-circuit tiling; smaller values
    # exercise all the affine slices and the 4-circuit boundary case.
    for k in (8, 10, 12, 16):
        pieces = efficient_branch_partition(k)
        count = Counter(x for c in pieces for x in c)
        expected = {a | (b << 2) for a in range(4) for b in range(1, 1 << (k-2))}
        assert count == {x: 1 for x in expected}
        assert all(xor_all(c) == 0 and rank2(c) == len(c)-1 for c in pieces)
        s = 1 << ((k // 2).bit_length() - 1)
        assert len(pieces) <= 2**k/s + 2**(s-4)
        print(f'affine branch k={k}: {len(count)} points partition into '
              f'{len(pieces)} circuits, sizes={dict(sorted(Counter(map(len, pieces)).items()))}')


def verify_matroids():
    for t in (2, 3):
        k = 3
        core, parts, v = matroid_vectors(k, t)
        assert rank2(v) == 2 + t * (k - 2) and xor_all(v) == 0
        verify_3connected(v)
        circuits = binary_circuits(v)
        assert circuits and max(c.bit_count() for c in circuits) <= 3*k
        optimum = exact_binary_tau(v, circuits)
        assert optimum >= ceil(len(v) / (3*k))
        pieces = explicit_matroid_partition(core, parts)
        assert Counter(x for c in pieces for x in c) == {x: 1 for x in v}
        print(f'matroid exhaustive k={k}, t={t}: r={rank2(v)}, m={len(v)}, '
              f'circuits={len(circuits)}, max={max(c.bit_count() for c in circuits)}, '
              f'exact circuit/singleton optimum={optimum}, 3-connected')
    for k in (4, 6, 8, 10):
        d = k - 2
        t = (2**(k+1) + d*d - 1) // (d*d)
        r, m = 2 + t*d, 3 + t*((1 << k) - 4)
        assert 2*m <= r*r
        if k <= 8:
            core, parts, v = matroid_vectors(k, t)
            assert len(v) == m and rank2(v) == r and xor_all(v) == 0
            pieces = explicit_matroid_partition(core, parts)
            assert Counter(x for c in pieces for x in c) == {x: 1 for x in v}
        lower = (m + 3*k - 1) // (3*k)
        print(f'matroid k={k}: t={t}, rank={r}, elements={m}, '
              f'proved lower bound={lower}, m/r^2={m/(r*r):.4f}')


# ---------------------------------------------------------------------------
# Progression-free triangles: 3-local rigidity and explicit Hamilton optimum.


def ternary_set(d):
    return {sum(bit * 3**i for i, bit in enumerate(bits))
            for bits in product((0, 1), repeat=d)}


def ap_graph(p, A):
    assert p % 2 and len(A) % 2 == 0
    # The examples use primes p and a genuine 3-AP-free set modulo p.
    assert all((a + c - 2*b) % p != 0 or a == b == c
               for a, b, c in product(A, repeat=3))
    V = range(3*p)
    triangles = [(x, p + (x+a) % p, 2*p + (x+2*a) % p)
                 for a in sorted(A) for x in range(p)]
    original = [cycle_edges(c) for c in triangles]
    count = Counter(e for C in original for e in C)
    assert all(v == 1 for v in count.values())
    E = set(count)

    # Every graph triangle is one of the original triangles (no Berge 3-cycle).
    adj = {v: set() for v in V}
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    tris = set()
    for u, v in E:
        for w in adj[u] & adj[v]:
            tris.add(frozenset((u, v, w)))
    assert tris == {frozenset(c) for c in triangles}

    hams = []
    for a, b in zip(sorted(A)[::2], sorted(A)[1::2]):
        for s, t in ((a, b), (b, a)):
            x = 0
            c = []
            for _ in range(p):
                c += [x, p + (x+s) % p, 2*p + (x+2*s) % p]
                x = (x + 2*(s-t)) % p
            assert x == 0 and len(c) == len(set(c)) == 3*p
            hams.append(tuple(c))
    assert Counter(e for c in hams for e in cycle_edges(c)) == {e: 1 for e in E}
    assert len(hams) == len(A) and len(E) == 3*p*len(A)
    # The edge bound proves the displayed Hamilton partition is optimal.
    assert len(E) // (3*p) == len(hams)
    return triangles, E, hams


def verify_two_slope_connectivity(p):
    # Triangles of slopes 0 and 1 form the line graph of a cubic bipartite graph.
    triangles, graph_edges, _ = ap_graph(p, {0, 1})
    def B_edge_of(v):
        x = v % p
        shift = v // p
        return frozenset((x, p + (x-shift) % p))
    line_edges = {edge(u, v) for u, v in combinations(range(3*p), 2)
                  if B_edge_of(u) & B_edge_of(v)}
    assert line_edges == graph_edges
    # The cubic graph's 0/1 matchings form a Hamilton cycle.  Every cyclic
    # interval with 2 <= size <= p has >= 2 crossing 2-matching edges.
    matching = {frozenset((2*x % (2*p), (2*x-3) % (2*p))) for x in range(p)}
    assert len(matching) == p
    for first in range(2*p):
        for size in range(2, p+1):
            interval = {(first+j) % (2*p) for j in range(size)}
            assert sum(len(e & interval) == 1 for e in matching) >= 2
    if p <= 11:
        E = {i: (u, v, (u, v)) for i, (u, v) in enumerate(graph_edges)}
        V = set(range(3*p))
        assert all(len(components(V, E, set(S))) == 1
                   for q in (1, 2, 3) for S in combinations(sorted(V), q))


def verify_ap_examples():
    for p in (5, 11, 29, 83):
        verify_two_slope_connectivity(p)
    print('two-slope spanning graph: cubic line-graph model and 4-connectivity checks passed')
    for d, p in ((2, 11), (3, 29), (4, 83)):
        A = ternary_set(d)
        assert max(A)*2 < p
        triangles, E, hams = ap_graph(p, A)
        assert len(triangles) == p * len(A)
        if d == 2:
            checked = 0
            for count in (1, 2, 3):
                for subset in combinations(triangles, count):
                    expected = {cycle_edges(c) for c in subset}
                    subedges = set().union(*expected)
                    found = {cycle_edges(c) for c in all_simple_cycles(range(3*p), subedges)}
                    assert found == expected
                    checked += 1
            print(f'  exhaustive 1-, 2-, 3-piece rigidity: {checked} subfamilies')
        print(f'AP family p={p}, |A|={len(A)}: {len(triangles)} frozen triangles; '
              f'{len(hams)} edge-disjoint Hamilton cycles, exact optimum {len(A)}')


def greedy_high_girth(n, r, seed):
    """Add a triangle only when its vertices were at distance at least r."""
    rng = random.Random(seed)
    candidates = list(combinations(range(n), 3))
    rng.shuffle(candidates)
    adj = [set() for _ in range(n)]
    triangles = []
    def close(a, b):
        seen, front = {a}, {a}
        for _ in range(r-1):
            front = set().union(*(adj[x] for x in front)) - seen if front else set()
            if b in front:
                return True
            seen |= front
        return False
    for a, b, c in candidates:
        if not close(a, b) and not close(a, c) and not close(b, c):
            triangles.append((a, b, c))
            adj[a].update((b, c))
            adj[b].update((a, c))
            adj[c].update((a, b))
    return triangles


def incidence_girth(n, triples):
    adj = [set() for _ in range(n + len(triples))]
    for i, triple in enumerate(triples):
        for v in triple:
            adj[v].add(n+i)
            adj[n+i].add(v)
    best = float('inf')
    for start in range(len(adj)):
        dist = {start: 0}
        parent = {start: None}
        q = deque([start])
        while q:
            v = q.popleft()
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v]+1
                    parent[w] = v
                    q.append(w)
                elif parent[v] != w:
                    best = min(best, dist[v]+dist[w]+1)
    return best


def verify_high_girth():
    for n, r in ((20, 4), (80, 4), (50, 5)):
        triples = greedy_high_girth(n, r, 123)
        girth = incidence_girth(n, triples)
        assert girth > 2*r
        E = [edge(a, b) for t in triples for a, b in combinations(t, 2)]
        assert len(set(E)) == len(E) == 3*len(triples)
        adj = [set() for _ in range(n)]
        for u, v in E:
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(adj[u] & adj[v]) <= 1 for u, v in combinations(range(n), 2))
        if n == 20:
            for size in range(1, 5):
                for selected in combinations(triples, size):
                    es = {cycle_edges(c) for c in selected}
                    actual = {cycle_edges(c) for c in all_simple_cycles(range(n), set().union(*es))}
                    assert es == actual
        print(f'high-girth triangles: n={n}, r={r}, pieces={len(triples)}, '
              f'incidence girth={girth}, C4-free')


# ---------------------------------------------------------------------------
# Clean rings and the dense 4-cycle grid, which has no clean ring.


def verify_switches():
    old = [(0, 1, 3), (1, 2, 4), (2, 0, 5)]
    new = [(0, 1, 2), (0, 3, 1, 4, 2, 5)]
    assert Counter(e for c in old for e in cycle_edges(c)) == {
        e: 1 for c in new for e in cycle_edges(c)}
    # Three grid cells in an L switch to two 6-cycles despite no
    # pair of cells intersecting in exactly one vertex.
    old = [(0, 4, 1, 5), (0, 6, 1, 7), (2, 4, 3, 5)]
    new = [(0, 6, 1, 4, 2, 5), (0, 7, 1, 5, 3, 4)]
    assert Counter(e for c in old for e in cycle_edges(c)) == {
        e: 1 for c in new for e in cycle_edges(c)}
    s = 5
    cells = [(2*i, 2*s+2*j, 2*i+1, 2*s+2*j+1)
             for i in range(s) for j in range(s)]
    E = {edge(a, b) for a in range(2*s) for b in range(2*s, 4*s)}
    assert Counter(e for c in cells for e in cycle_edges(c)) == {e: 1 for e in E}
    assert all(len(set(a) & set(b)) in (0, 2) for a, b in combinations(cells, 2))
    hams = []
    for j in range(s):
        c = []
        for h in range(2*s):
            x = (-h) % (2*s)
            c += [x, 2*s+(x+2*j) % (2*s)]
        hams.append(c)
    assert Counter(e for c in hams for e in cycle_edges(c)) == {e: 1 for e in E}
    print('switches: clean 3-ring 3->2 and 4-cycle L 3->2; '
          'K_10,10 has 25 grid cells with no clean ring but 5 Hamilton cycles')


# ---------------------------------------------------------------------------
# Verify the four-vertex-cut obstruction.


def four_cut_gadget(k):
    a, b, c, d = 0, 1, 2, 3
    U = list(range(4, 5+k))
    W = list(range(5+k, 5+2*k))
    z1, z2 = 5+2*k, 6+2*k
    left = (a, z1, c)
    right = (b, z2, d)
    P = (a, *U, b)
    Q = (c, U[0], *(x for i in range(k) for x in (W[i], U[i+1])), d)
    def pes(path):
        return {edge(x, y) for x, y in zip(path, path[1:])}
    A = pes(left) | pes(right)
    B = pes(P) | pes(Q)
    assert not A & B and len(B) == (len(P)-1)+(len(Q)-1)
    virtual = {edge(a, b), edge(c, d)}
    ca = (a, z1, c, d, z2, b)
    cb1, cb2 = P, Q
    assert cycle_edges(ca) == A | virtual
    assert cycle_edges(cb1) | cycle_edges(cb2) == B | virtual
    assert not cycle_edges(cb1) & cycle_edges(cb2)
    G = A | B
    degrees = Counter(v for e in G for v in e)
    assert all(x % 2 == 0 for x in degrees.values())
    cs = list(all_simple_cycles(range(2*k+7), G))
    assert len(cs) == k+2
    assert Counter(e for C in cs for e in cycle_edges(C)) == {e: 1 for e in G}
    return len(G), len(cs)


def verify_four_cut():
    for k in (1, 2, 3, 5, 8):
        m, count = four_cut_gadget(k)
        print(f'four-cut gadget k={k}: {m} original edges, exact optimum {count}; '
              'augmented sides have 1 and 2 cycles')


def robust_four_cut_gadget(k):
    """4-connected completion preserving the same frozen-cactus gluing task."""
    assert k >= 2
    a, b, c, d = 0, 1, 2, 3
    S = {a, b, c, d}
    U = list(range(4, 5+k))
    W = list(range(5+k, 5+2*k))
    z1, z2, z3 = 5+2*k, 6+2*k, 7+2*k
    A = S | {z1, z2, z3}
    B = S | set(U) | set(W)
    V = A | B
    M = {edge(a, b), edge(c, d)}
    all_edges = lambda X: {edge(u, v) for u, v in combinations(sorted(X), 2)}
    path_edges = lambda P: {edge(u, v) for u, v in zip(P, P[1:])}
    P = (a, *U, b)
    Q = (c, U[0], *(x for i in range(k) for x in (W[i], U[i+1])), d)
    skeleton_a = path_edges((a, z1, c)) | path_edges((b, z2, d))
    skeleton_b = path_edges(P) | path_edges(Q)
    EA, EB = all_edges(A) - M, all_edges(B) - all_edges(S)
    assert not EA & EB and skeleton_a <= EA and skeleton_b <= EB
    aux_a, aux_b = EA - skeleton_a, EB - skeleton_b
    for aux in (aux_a, aux_b):
        assert all(deg % 2 == 0 for deg in Counter(v for e in aux for v in e).values())
    G = EA | EB
    assert all(deg % 2 == 0 for deg in Counter(v for e in G for v in e).values())

    def records(E):
        return {i: (u, v, (u, v)) for i, (u, v) in enumerate(sorted(E))}

    def decompose(X, E):
        data = records(E)
        cycles = multigraph_cycles(X, data)
        validate_cycles(data, cycles)
        return [verts for verts, _ in cycles]

    aux_ca, aux_cb = decompose(A, aux_a), decompose(B, aux_b)
    chosen_a = (a, z1, c, d, z2, b)
    chosen_b = (P, Q)
    for side_cycles, side_edges in (([chosen_a] + aux_ca, EA | M),
                                    (list(chosen_b) + aux_cb, EB | M)):
        assert Counter(e for C in side_cycles for e in cycle_edges(C)) == {
            e: 1 for e in side_edges}

    # Keeping all auxiliary cycles fixes their edges: the remaining skeleton
    # has exactly k+2 cycles and no cycle can mix two of them.
    skeleton = skeleton_a | skeleton_b
    cycles = list(all_simple_cycles(V, skeleton))
    assert len(cycles) == k + 2
    assert Counter(e for C in cycles for e in cycle_edges(C)) == {e: 1 for e in skeleton}

    # Check the parent and both augmented children after all <=3 vertex deletions.
    for X, E in ((V, G), (A, EA | M), (B, EB | M)):
        data = records(E)
        for q in range(4):
            for deleted in combinations(sorted(X), q):
                assert len(components(X, data, deleted)) == 1
    assert len(components(V, records(G), S)) == 2
    return len(V), len(G), len(aux_ca) + len(aux_cb), len(cycles)


def verify_robust_four_cut():
    for k in (2, 4, 8):
        n, m, auxiliaries, required = robust_four_cut_gadget(k)
        print(f'4-connected four-cut k={k}: n={n}, m={m}, '
              f'{auxiliaries} fixed auxiliary cycles; 3->at least {required}')


# ---------------------------------------------------------------------------
# Virtual-edge recursion.  Each edge record is (u,v,original-model-path).


def components(V, E, removed=frozenset()):
    alive = set(V) - set(removed)
    adj = {v: set() for v in alive}
    for u, v, _ in E.values():
        if u in alive and v in alive:
            adj[u].add(v)
            adj[v].add(u)
    out = []
    while alive:
        root = min(alive)
        alive.remove(root)
        cc, q = {root}, [root]
        while q:
            for w in adj[q.pop()]:
                if w in alive:
                    alive.remove(w)
                    cc.add(w)
                    q.append(w)
        out.append(cc)
    return out


def bfs_edge_path(V, E, start, end, forbidden=frozenset(), skip_direct=False):
    adj = {v: [] for v in V if v not in forbidden}
    for i, (u, v, _) in E.items():
        if u not in adj or v not in adj:
            continue
        if skip_direct and {u, v} == {start, end}:
            continue
        adj[u].append((v, i))
        adj[v].append((u, i))
    q, prev = deque([start]), {start: None}
    while q and end not in prev:
        v = q.popleft()
        for w, i in sorted(adj[v]):
            if w not in prev:
                prev[w] = (v, i)
                q.append(w)
    assert end in prev, (V, start, end, forbidden, E)
    vertices, ids, x = [end], [], end
    while x != start:
        x0, eid = prev[x]
        ids.append(eid)
        vertices.append(x0)
        x = x0
    return list(reversed(vertices)), list(reversed(ids))


def edge_model_path(E, vertices, ids):
    out = [vertices[0]]
    for j, i in enumerate(ids):
        u, v, model = E[i]
        x, y = vertices[j], vertices[j+1]
        assert {u, v} == {x, y}
        model = list(model if model[0] == x else reversed(model))
        assert model[0] == x and model[-1] == y
        out.extend(model[1:])
    assert len(set(out)) == len(out)
    return tuple(out)


def multigraph_cycles(V, E):
    """Greedy circuit decomposition of an even loopless multigraph."""
    left = dict(E)
    deg = Counter(x for u, v, _ in left.values() for x in (u, v))
    assert all(d % 2 == 0 for d in deg.values())
    out = []
    while left:
        eid = min(left)
        u, v, _ = left[eid]
        rest = dict(left)
        del rest[eid]
        verts, ids = bfs_edge_path(V, rest, v, u)
        cv, ci = [u] + verts[:-1], [eid] + ids
        assert len(cv) == len(ci) >= 2 and len(set(cv)) == len(cv)
        out.append((tuple(cv), tuple(ci)))
        for i in ci:
            del left[i]
    return out


def validate_cycles(E, cycles):
    counts = Counter()
    for verts, ids in cycles:
        assert len(verts) == len(ids) >= 2 and len(set(verts)) == len(verts)
        for j, i in enumerate(ids):
            u, v, _ = E[i]
            assert {u, v} == {verts[j], verts[(j+1) % len(verts)]}
            counts[i] += 1
    assert counts == {i: 1 for i in E}


def remove_cycle_edge(cycle, eid, u, v):
    verts, ids = cycle
    n = len(ids)
    j = ids.index(eid)
    pathv = [verts[(j+1) % n]]
    pathi = []
    for k in range(1, n):
        z = (j+k) % n
        pathi.append(ids[z])
        pathv.append(verts[(z+1) % n])
    if pathv[0] != u:
        pathv.reverse()
        pathi.reverse()
    assert pathv[0] == u and pathv[-1] == v
    return pathv, pathi


class CutVerifier:
    def __init__(self, n, simple_edges):
        self.n = n
        self.original = set(simple_edges)
        self.next_id = 0
        self.cuts = Counter()
        self.odd_cuts = Counter()
        self.new_edges = 0
        self.leaf_orders = []
        self.surplus = 0
        self.sharp_three_cut = 0

    def new_edge(self, u, v, model):
        i = self.next_id
        self.next_id += 1
        return i, (u, v, tuple(model))

    def check_model(self, V, E):
        used_vertices, used_edges = set(), set()
        deg = Counter()
        for u, v, path in E.values():
            assert u != v and path[0] == u and path[-1] == v
            assert len(set(path)) == len(path)
            assert not (set(path[1:-1]) & set(V))
            assert not (set(path[1:-1]) & used_vertices)
            used_vertices.update(path[1:-1])
            for a, b in zip(path, path[1:]):
                e = edge(a, b)
                assert e in self.original and e not in used_edges
                used_edges.add(e)
            deg[u] += 1
            deg[v] += 1
        assert all(deg[v] > 0 and deg[v] % 2 == 0 for v in V)
        assert len(components(V, E)) == 1

    def recurse(self, V, E):
        V = set(V)
        self.check_model(V, E)
        cut, cc = None, None
        for q in (1, 2, 3):
            for S in combinations(sorted(V), q):
                cs = components(V, E, set(S))
                if len(cs) >= 2:
                    cut, cc = set(S), cs
                    break
            if cut is not None:
                break
        if cut is None:
            s = len(V)
            support = {edge(u, v) for u, v, _ in E.values()}
            p = len(E) - len(support)
            self.surplus += p
            self.leaf_orders.append(s)
            if s in (3, 4):
                assert len(support) == s*(s-1)//2
            if s >= 5:
                assert all(len(components(V, E, set(S))) <= 1
                           for q in (1, 2, 3) for S in combinations(sorted(V), q))
            ans = multigraph_cycles(V, E)
            validate_cycles(E, ans)
            # All tested leaf orders are <= 7, where the crude greedy bound
            # gives at most |V| + (parallel multiplicity excess) cycles.
            assert s <= 7 and len(ans) <= s + p
            return ans
        q = len(cut)
        self.cuts[q] += 1
        A = cut | cc[0]
        B = cut | set().union(*cc[1:])
        EA, EB = {}, {}
        for i, (u, v, model) in E.items():
            if u in A and v in A:
                EA[i] = (u, v, model)
            else:
                assert u in B and v in B
                EB[i] = (u, v, model)
        assert set(EA).isdisjoint(EB) and set(EA) | set(EB) == set(E)
        da = Counter(x for u, v, _ in EA.values() for x in (u, v))
        db = Counter(x for u, v, _ in EB.values() for x in (u, v))
        odd_a = sorted(x for x in cut if da[x] % 2)
        odd_b = sorted(x for x in cut if db[x] % 2)
        assert odd_a == odd_b and len(odd_a) in (0, 2)
        if odd_a:
            self.odd_cuts[q] += 1
            u, v = odd_a
            # Model the edge in A using a u-v path in B minus other cut vertices,
            # and symmetrically.  Both searches use the pre-augmentation graphs.
            vb, ib = bfs_edge_path(B, EB, u, v, cut - {u, v}, True)
            va, ia = bfs_edge_path(A, EA, u, v, cut - {u, v}, True)
            model_a = edge_model_path(EB, vb, ib)
            model_b = edge_model_path(EA, va, ia)
            ida, ea = self.new_edge(u, v, model_a)
            idb, eb = self.new_edge(u, v, model_b)
            EA[ida], EB[idb] = ea, eb
            self.new_edges += 2
        ca = self.recurse(A, EA)
        cb = self.recurse(B, EB)
        if not odd_a:
            ans = ca + cb
        else:
            ac = next(c for c in ca if ida in c[1])
            bc = next(c for c in cb if idb in c[1])
            _, ai = remove_cycle_edge(ac, ida, u, v)
            _, bi = remove_cycle_edge(bc, idb, u, v)
            assert set(ai).isdisjoint(bi)
            S = {i: E[i] for i in ai + bi}
            merged = multigraph_cycles(V, S)
            assert len(merged) <= q-1 <= 2
            if q == 3 and len(merged) == 2:
                self.sharp_three_cut += 1
            ans = [c for c in ca if c is not ac] + [c for c in cb if c is not bc] + merged
        validate_cycles(E, ans)
        return ans

    def run(self):
        E = {}
        for u, v in sorted(self.original):
            i, rec = self.new_edge(u, v, (u, v))
            E[i] = rec
        V = {v for e in self.original for v in e}
        out = []
        for cc in components(V, E) if V else []:
            sub = {i: rec for i, rec in E.items() if rec[0] in cc}
            out += self.recurse(cc, sub)
        validate_cycles(E, out)
        assert self.cuts[2] <= self.n and self.cuts[3] <= self.n
        assert self.new_edges <= 4*self.n
        assert sum(x for x in self.leaf_orders if x >= 3) <= 6*self.n
        assert self.surplus <= self.new_edges
        assert len(out) <= 10*self.n
        return out


def even_graphs(n):
    # The triangles (0,i,j) form a basis of the graphic cycle space.
    basis = [cycle_edges((0, i, j)) for i, j in combinations(range(1, n), 2)]
    for mask in range(1 << len(basis)):
        E = set()
        for i, t in enumerate(basis):
            if (mask >> i) & 1:
                E.symmetric_difference_update(t)
        yield E


def parity_forest_join(n, E):
    """Choose each forest edge whose descendant subtree has odd T-parity."""
    adj = [set() for _ in range(n)]
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    parity = [len(nbrs) % 2 for nbrs in adj]
    parent, seen, chosen = {}, set(), set()
    for root in range(n):
        if root in seen:
            continue
        parent[root] = None
        seen.add(root)
        order, stack = [], [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for w in sorted(adj[v]):
                if w not in seen:
                    seen.add(w)
                    parent[w] = v
                    stack.append(w)
        for v in reversed(order):
            if parent[v] is not None and parity[v]:
                chosen.add(edge(v, parent[v]))
                parity[parent[v]] ^= 1
        assert parity[root] == 0
    assert chosen <= E and len(chosen) <= n
    residual = E - chosen
    assert all(d % 2 == 0 for d in Counter(v for e in residual for v in e).values())
    return chosen


def verify_parity_forest(n):
    possible = list(combinations(range(n), 2))
    for mask in range(1 << len(possible)):
        E = {e for i, e in enumerate(possible) if (mask >> i) & 1}
        chosen = parity_forest_join(n, E)
        out = CutVerifier(n, E - chosen).run()
        counts = Counter(e for verts, _ in out for e in cycle_edges(verts))
        counts.update(chosen)
        assert counts == {e: 1 for e in E}
        assert len(out) + len(chosen) <= 11*n


def verify_arbitrary_graphs():
    for n in range(6):
        verify_parity_forest(n)
    print('parity/forest reduction: all 1100 labelled graphs on 0..5 vertices')
    if '--slow' in sys.argv:
        verify_parity_forest(6)
        print('slow parity check: all 32768 labelled graphs on 6 vertices')


def sharp_3cut_graph():
    A = {0, 1, 2, 3, 4, 5}
    B = {0, 1, 2, 6, 7, 8}
    full_a = {edge(*p) for p in combinations(A, 2)} - {edge(0,2), edge(1,3), edge(4,5)}
    full_b = {edge(*p) for p in combinations(B, 2)} - {edge(1,2), edge(0,6), edge(7,8)}
    assert full_a & full_b == {edge(0,1)}
    G = (full_a | full_b) - {edge(0,1)}
    # Both octahedral sides have two Hamilton cycles.  The two cycles containing
    # the virtual edge share precisely u=0,v=1,w=2 after deleting the edge.
    side_a = [(0,1,2,4,3,5), (0,3,2,5,1,4)]
    side_b = [(0,1,6,7,2,8), (0,2,6,8,1,7)]
    assert Counter(e for c in side_a for e in cycle_edges(c)) == {e: 1 for e in full_a}
    assert Counter(e for c in side_b for e in cycle_edges(c)) == {e: 1 for e in full_b}
    global_cycles = [(0,5,3,4,2,8), (2,1,6,7), side_a[1], side_b[1]]
    assert Counter(e for c in global_cycles for e in cycle_edges(c)) == {e: 1 for e in G}
    assert sum(2 in e for e in G) == 8  # at least four pieces are forced
    return G


def verify_cuts():
    total = 0
    allcuts = Counter()
    for n in range(3, 7):
        for E in even_graphs(n):
            cv = CutVerifier(n, E)
            cv.run()
            allcuts.update(cv.cuts)
            total += 1
    print(f'cut/gluing/topological models: checked all {total} labelled even graphs '
          f'on 3..6 vertices; cut counts {dict(sorted(allcuts.items()))}')
    G = sharp_3cut_graph()
    cv = CutVerifier(9, G)
    cv.run()
    assert cv.cuts[3] >= 1 and cv.new_edges >= 2
    V = set(range(9))
    test_edges = {i: (u, v, (u, v)) for i, (u, v) in enumerate(G)}
    assert all(len(components(V, test_edges, set(S))) == 1
               for q in (1, 2) for S in combinations(sorted(V), q))
    assert len(components(V, test_edges, {0, 1, 2})) == 2
    print(f'sharp 3-cut: n=9, m={len(G)}, q=3 cuts={cv.cuts[3]}, '
          f'virtual edges={cv.new_edges}; explicit optimum=4')
    if '--slow' in sys.argv:
        totals, odd, sharp = Counter(), Counter(), 0
        for E in even_graphs(7):
            item = CutVerifier(7, E)
            item.run()
            totals.update(item.cuts)
            odd.update(item.odd_cuts)
            sharp += item.sharp_three_cut
        print(f'slow cut check: all 32768 labelled even graphs on 7 vertices; '
              f'cuts={dict(sorted(totals.items()))}, '
              f'odd cuts={dict(sorted(odd.items()))}, '
              f'two-cycle 3-cut re-gluings={sharp}')


def main():
    verify_matroids()
    verify_efficient_branch_partition()
    verify_ap_examples()
    verify_high_girth()
    verify_switches()
    verify_four_cut()
    verify_robust_four_cut()
    verify_cuts()
    verify_arbitrary_graphs()
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
