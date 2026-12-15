#!/usr/bin/env python3
"""Exact finite checks for GlobalFractionalSwitchResearch.md.

The infinite statements are proved in the note; finite checks are not proofs.
Uses only Python's standard library and the existing local gadget helper
Amplification184Verify.py.  Every stated partition is checked edge by edge.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from random import Random

import Amplification184Verify as ringdata


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p)
    return [edge(u, v) for u, v in zip(p, p[1:])]


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    es = path_edges(c) + [edge(c[-1], c[0])]
    assert len(set(es)) == len(es)
    return es


def pair_cycle(p, q):
    """Two internally disjoint paths, both directed from u to v."""
    assert p[0] == q[0] and p[-1] == q[-1]
    assert set(p[1:-1]).isdisjoint(q[1:-1])
    c = p + list(reversed(q[1:-1]))
    assert set(cycle_edges(c)) == set(path_edges(p) + path_edges(q))
    return c


def check_partition(ground, cycles, singles=()):
    counts = Counter(e for c in cycles for e in cycle_edges(c))
    counts.update(singles)
    assert counts == {e: 1 for e in ground}, (len(ground), len(counts))


def det(rows):
    a = [list(map(Fraction, row)) for row in rows]
    n = len(a)
    assert all(len(row) == n for row in a)
    ans = Fraction(1)
    for i in range(n):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            ans = -ans
        z = a[i][i]
        ans *= z
        for j in range(i + 1, n):
            r = a[j][i] / z
            for k in range(i, n):
                a[j][k] -= r * a[i][k]
    return ans


def matrix_rank(rows):
    if not rows:
        return 0
    a = [list(map(Fraction, row)) for row in rows]
    nr, nc, r = len(a), len(a[0]), 0
    for j in range(nc):
        pivot = next((i for i in range(r, nr) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        z = a[r][j]
        for i in range(r + 1, nr):
            q = a[i][j] / z
            for k in range(j, nc):
                a[i][k] -= q * a[r][k]
        r += 1
        if r == nr:
            break
    return r


def graph_components(vertices, edges):
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    unseen = set(vertices)
    out = []
    while unseen:
        start = unseen.pop()
        seen, stack = {start}, [start]
        while stack:
            for w in adj[stack.pop()] & unseen:
                unseen.remove(w)
                seen.add(w)
                stack.append(w)
        out.append(seen)
    return out


def graph_rank(vertices, edges):
    return len(vertices) - len(graph_components(vertices, edges))


def bipartite_components(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = {}
    b = h = 0
    for root in range(n):
        if root in color:
            continue
        color[root], stack, ok = 0, [root], True
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in color:
                    color[w] = 1 - color[v]
                    stack.append(w)
                elif color[w] == color[v]:
                    ok = False
        if ok:
            b += 1
        else:
            h += 1
    return b, h


def verify_conflict_incidence():
    """Brute force small abstract conflict graphs; theory covers all sizes."""
    checked = 0
    rng = Random(591)
    for n in range(2, 5):
        possible = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(possible)):
            eds = [e for i, e in enumerate(possible) if (mask >> i) & 1]
            # Support-piece vertices have positive degree, no isolated labels.
            if set(v for e in eds for v in e) != set(range(n)):
                continue
            checked += 1
            b, h = bipartite_components(n, eds)
            rows = [[int(v in e) for v in range(n)] for e in eds]
            rank = matrix_rank(rows)
            assert rank == n - b
            # The gcd of all maximal-rank minors is the saturation index.
            content = 0
            for rr in combinations(range(len(eds)), rank):
                for cc in combinations(range(n), rank):
                    minor = [[rows[i][j] for j in cc] for i in rr]
                    content = gcd(content, int(abs(det(minor))))
            assert content == 2 ** h, (n, eds, content, b, h)
            weights = [rng.randrange(1, 6) for _ in eds]
            maxcut = max(sum(w for (u, v), w in zip(eds, weights)
                             if ((bits >> u) ^ (bits >> v)) & 1)
                         for bits in range(1 << n))
            target = sum(weights) - maxcut
            # This finite box does not prove the all-integer equality: the
            # odd-cycle/maximum-cut argument in the note does that.
            vals = list(product(range(-1, 3), repeat=n))
            l1 = min(sum(w * abs(z[u] + z[v] - 1)
                         for (u, v), w in zip(eds, weights)) for z in vals)
            ham = min(sum(w for (u, v), w in zip(eds, weights)
                          if z[u] + z[v] != 1) for z in vals)
            assert l1 == ham == target
    print(f'Conflict graph: {checked} labeled simple graphs through 4 labels; '
          'ranks, saturation indices and weighted maximum-cut discrepancy.')


def verify_thirds_bfs():
    cs = [(0, 1, 2, 3, 4), (0, 1, 3, 4, 2), (0, 1, 4, 2, 3),
          (0, 2, 1, 4, 3), (0, 2, 3, 1, 4), (0, 3, 1, 2, 4)]
    edges = set(combinations(range(5), 2))
    sets = [set(cycle_edges(c)) for c in cs]
    assert Counter(e for s in sets for e in s) == {e: 3 for e in edges}
    minor_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4)]
    minor = [[int(e in s) for s in sets] for e in minor_edges]
    assert abs(det(minor)) == 3
    check_partition(edges, [cs[0], (0, 2, 4, 1, 3)])
    print('K5: an optimal basic six-Hamilton-cycle solution with all weights 1/3; '
          'determinant 3; integral optimum 2.')


def walecki_paths(p):
    assert p % 2 == 0
    t = p // 2
    result = []
    for r in range(t):
        a = [r]
        for d in range(1, t):
            a.extend([(r - d) % p, (r + d) % p])
        a.append((r - t) % p)
        assert len(a) == p and len(set(a)) == p
        result.append(a)
    assert Counter(e for a in result for e in path_edges(a)) == {
        e: 1 for e in combinations(range(p), 2)}
    assert len({a[0] for a in result} | {a[-1] for a in result}) == p
    return result


def theta_support(branches):
    """The 3 half-weight cycles of a theta."""
    assert len(branches) == 3
    return [pair_cycle(branches[0], branches[1]),
            pair_cycle(branches[1], branches[2]),
            pair_cycle(branches[2], branches[0])]


def branch_incidence_det(branches):
    cs = theta_support(branches)
    sets = [set(cycle_edges(c)) for c in cs]
    rep = [path_edges(p)[0] for p in branches]
    return det([[int(e in s) for s in sets] for e in rep])


def transitions(c):
    es = cycle_edges(c)
    return [(c[i], frozenset((es[i - 1], es[i]))) for i in range(len(c))]


def verify_walecki():
    for t in (2, 4, 6, 8, 10):
        p, n = 2*t, 6*t + 2
        u, v = n - 2, n - 1
        paths = walecki_paths(p)
        bundles = [[[u] + [a*p + x for x in paths[r]] + [v]
                    for a in range(3)] for r in range(t)]
        all_p = [p0 for b in bundles for p0 in b]
        all_edges = [e for p0 in all_p for e in path_edges(p0)]
        ground = set(all_edges)
        assert len(all_edges) == len(ground) == 3*t*(p+1)
        assert Counter(z for e in ground for z in e) == {
            **{x: p for x in range(3*p)}, u: 3*t, v: 3*t}
        support = [c for b in bundles for c in theta_support(b)]
        assert Counter(e for c in support for e in cycle_edges(c)) == {
            e: 2 for e in ground}
        assert all(abs(branch_incidence_det(b)) == 2 for b in bundles)
        out = []
        for r in range(0, t, 2):
            s = r + 1
            # Keep BC in r and AC in s, exchange the remaining A_r/B_s.
            out.extend((pair_cycle(bundles[r][1], bundles[r][2]),
                        pair_cycle(bundles[s][0], bundles[s][2]),
                        pair_cycle(bundles[r][0], bundles[s][1])))
        assert len(out) == 3*t//2
        check_partition(ground, out)
        support_trans = set(tr for c in support for tr in transitions(c))
        new_trans = [tr for c in out for tr in transitions(c)
                     if tr not in support_trans]
        assert len(new_trans) == t
        assert all(z[0] in (u, v) for z in new_trans)
        # Every theta is spanning, so independent rank charges are quadratic.
        vertices = set(range(n))
        assert graph_rank(vertices, ground) == n-1
        assert all(graph_rank(vertices, {e for q in b for e in path_edges(q)}) == n-1
                   for b in bundles)
    print('Walecki theta overlays: t=2,4,6,8,10; optimal basic half cover, '
          'explicit 3t/2-cycle exchange and exactly t new transitions.')


def verify_grid():
    u, v = 9, 10
    a = [[9, 0, 2, 1, 10], [9, 4, 3, 5, 10], [9, 8, 7, 6, 10]]
    b = [[9, 6, 3, 0, 10], [9, 1, 7, 4, 10], [9, 5, 2, 8, 10]]
    paths = a + b
    eds = [e for p in paths for e in path_edges(p)]
    ground = set(eds)
    assert len(ground) == len(eds) == 24
    assert all(set(p[1:-1]) & set(q[1:-1]) for p in a for q in b)
    out = [(4, 10, 0, 2, 1, 9, 8, 7),
           (0, 3, 6, 10, 8, 2, 5, 9),
           (3, 4, 9, 6, 7, 1, 10, 5)]
    check_partition(ground, out)
    support = theta_support(a) + theta_support(b)
    assert Counter(e for c in support for e in cycle_edges(c)) == {e: 2 for e in ground}
    assert sum(u in e for e in ground) == sum(v in e for e in ground) == 6
    print('Grid obstruction: all 9 whole-branch pairs intersect, yet the '
          'displayed 3 cycles partition all 24 edges (and are optimal).')


class DSU:
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}

    def find(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def union(self, u, v):
        u, v = self.find(u), self.find(v)
        if u == v:
            return False
        self.parent[u] = v
        return True


def parity_forest_join(vertices, aux):
    """aux maps an odd-bundle label to its two endpoints."""
    dsu = DSU(vertices)
    forest = []
    for i, (u, v) in sorted(aux.items()):
        if dsu.union(u, v):
            forest.append(i)
    adj = defaultdict(list)
    degree = Counter(v for uv in aux.values() for v in uv)
    for i in forest:
        u, v = aux[i]
        adj[u].append((v, i))
        adj[v].append((u, i))
    chosen, visited = set(), set()

    def dfs(u, parent):
        visited.add(u)
        odd = degree[u] & 1
        for v, i in adj[u]:
            if v == parent:
                continue
            sub = dfs(v, u)
            if sub:
                chosen.add(i)
                odd ^= 1
        return odd

    for v in vertices:
        if v not in visited:
            assert dfs(v, None) == 0
    remain = [i for i in aux if i not in chosen]
    assert all(x % 2 == 0 for x in Counter(v for i in remain for v in aux[i]).values())
    return chosen, forest


def aux_circuits(aux, kept):
    """Split an even loopless multigraph into simple circuits (digons allowed)."""
    rem = set(kept)
    adj = defaultdict(list)
    for i in kept:
        u, v = aux[i]
        adj[u].append(i)
        adj[v].append(i)
    out = []
    while rem:
        first = min(rem)
        start = aux[first][0]
        vs, es, seen, temp = [start], [], {start: 0}, set()
        while True:
            cur = vs[-1]
            options = [i for i in adj[cur] if i in rem and i not in temp]
            assert options, (cur, rem, temp)
            i = min(options)
            temp.add(i)
            u, v = aux[i]
            nxt = v if cur == u else u
            es.append(i)
            vs.append(nxt)
            if nxt in seen:
                s = seen[nxt]
                cv, ce = vs[s:], es[s:]
                assert len(ce) >= 2 and len(cv) == len(ce) + 1
                assert cv[0] == cv[-1] and len(set(cv[:-1])) == len(ce)
                rem.difference_update(ce)
                out.append((cv, ce))
                break
            seen[nxt] = len(vs) - 1
    return out


def split_closed_trail(w):
    assert len(w) >= 4 and w[0] == w[-1]
    assert len(set(edge(a, b) for a, b in zip(w, w[1:]))) == len(w)-1
    pending, cycles = [w], []
    while pending:
        x = pending.pop()
        seen = {}
        repeat = None
        for j, v in enumerate(x[:-1]):
            if v in seen:
                repeat = (seen[v], j)
                break
            seen[v] = j
        if repeat is None:
            c = x[:-1]
            cycle_edges(c)
            cycles.append(c)
        else:
            i, j = repeat
            one = x[i:j+1]
            other = x[:i+1] + x[j+1:]
            assert len(one) >= 4 and len(other) >= 4
            assert one[0] == one[-1] and other[0] == other[-1]
            pending.extend((one, other))
    assert Counter(e for c in cycles for e in cycle_edges(c)) == Counter(
        edge(a, b) for a, b in zip(w, w[1:]))
    return cycles


def random_bundles(rng):
    base = list(range(9))
    next_vertex = 9
    bundles = []
    for i in range(rng.randrange(2, 10)):
        u, v = rng.sample(base, 2)
        d = rng.choice((2, 3, 3, 4, 5))
        buckets = [[] for _ in range(d)]
        candidates = [x for x in base if x not in (u, v)]
        rng.shuffle(candidates)
        for x in candidates:
            if rng.randrange(3) != 0:
                buckets[rng.randrange(d)].append(x)
        paths = []
        for b in buckets:
            rng.shuffle(b)
            # Subdivide every abstract segment privately; this enforces
            # edge-disjointness, even if two abstract paths have parallel edges.
            abstract, path = [u] + b + [v], [u]
            for x in abstract[1:]:
                path += [next_vertex, x]
                next_vertex += 1
            paths.append(path)
        bundles.append(paths)
    return set(range(next_vertex)), bundles


def verify_bundle_switch():
    rng = Random(19381)
    for trial in range(120):
        vertices, bundles = random_bundles(rng)
        all_edges = [e for b in bundles for p in b for e in path_edges(p)]
        ground = set(all_edges)
        assert len(ground) == len(all_edges)
        for b in bundles:
            assert all(p[0] == b[0][0] and p[-1] == b[0][-1] for p in b)
            assert all(set(p[1:-1]).isdisjoint(q[1:-1])
                       for p, q in combinations(b, 2))
        odd = {i: (b[0][0], b[0][-1]) for i, b in enumerate(bundles)
               if len(b) % 2}
        k = len(odd)
        F, forest = parity_forest_join(vertices, odd)
        M_edges = [odd[i] for i in odd]
        rM = graph_rank(vertices, M_edges)
        rH = graph_rank(vertices, ground)
        assert len(F) <= len(forest) == rM <= rH
        # Parity of H and M agrees, including endpoints that are internal
        # vertices of other bundles.
        degH = Counter(x for e in ground for x in e)
        degM = Counter(x for e in M_edges for x in e)
        assert all((degH[x] - degM[x]) % 2 == 0 for x in vertices)
        # Sequentially identifying F endpoints drops original H's rank once
        # each; it is a quotient bookkeeping device, not residual deletion.
        dsu = DSU(vertices)
        for i in F:
            assert dsu.union(*odd[i])
        assert sum(dsu.find(x) == x for x in vertices) == len(vertices)-len(F)
        assert rH - len(F) == len(vertices)-len(F)-len(graph_components(vertices, ground))
        circuits = aux_circuits(odd, set(odd)-F)
        assert len(circuits) <= (k-len(F))//2
        output, singles, Xsum = [], [], 0
        selected = {i: bundles[i][0] for i in odd}
        for i, b in enumerate(bundles):
            rest = b[1:] if i in odd else b
            for j in range(0, len(rest), 2):
                output.append(pair_cycle(rest[j], rest[j+1]))
        for i in F:
            singles.extend(path_edges(selected[i]))
        for vs, ids in circuits:
            w = [vs[0]]
            for j, i in enumerate(ids):
                p = selected[i]
                if p[0] == vs[j]:
                    q = p
                else:
                    assert p[-1] == vs[j]
                    q = list(reversed(p))
                assert q[-1] == vs[j+1]
                w.extend(q[1:])
            assert w[0] == w[-1]
            multiplicity = Counter(w[:-1])
            X = sum(z-1 for z in multiplicity.values())
            Xsum += X
            beta = len(w)-1-len(multiplicity)+1
            assert beta == 1+X
            cs = split_closed_trail(w)
            assert len(cs) <= 1+X
            output.extend(cs)
        check_partition(ground, output, singles)
        f0 = Fraction(sum(len(b) for b in bundles), 2)
        rhs = f0 + sum(Fraction(len(path_edges(selected[i]))*2-1, 2) for i in F) + Xsum
        assert len(output)+len(singles) <= rhs
    print('Bundle switch: 120 deterministic random edge-disjoint bundle systems; '
          'parity forest, rank ledger, trail splitting and exact partitions.')


def matchings(vertices):
    vertices = tuple(vertices)
    if not vertices:
        yield ()
        return
    v = vertices[0]
    for i in range(1, len(vertices)):
        w = vertices[i]
        tail = vertices[1:i] + vertices[i+1:]
        for rest in matchings(tail):
            yield ((v, w),) + rest


def partitions_into_parts(n, least=2):
    if n == 0:
        yield ()
    else:
        for k in range(least, n+1):
            for rest in partitions_into_parts(n-k, k):
                yield (k,) + rest


def verify_local_link():
    checked = 0
    for n in (2, 4, 6, 8, 10):
        for sizes in partitions_into_parts(n):
            pos, supported = 0, set()
            for size in sizes:
                c = list(range(pos, pos+size))
                supported.update(edge(c[i], c[(i+1) % size]) for i in range(size))
                pos += size
            odd = sum(size % 2 for size in sizes)
            assert odd % 2 == 0
            best = min(sum(edge(u, v) not in supported for u, v in M)
                       for M in matchings(range(n)))
            assert best == odd//2
            checked += 1
    print(f'Local links: {checked} even-order 2-regular component-type patterns; '
          'all perfect pairings exhausted.')


def coded_theta(h, t):
    L, N = 3**h, 3**(h+1)
    assert t % 2 == 0 and 10*t < N
    forms = [a for a in product(range(3), repeat=h)
             if next((x for x in a if x), 0) == 1][:t]
    assert len(forms) == t
    u, v = 2*N + 6*t, 2*N + 6*t + 1
    bundles, subsets = [], []
    for i, a in enumerate(forms):
        blocks = [set() for _ in range(3)]
        for j in range(L):
            z, x = [], j
            for _ in range(h):
                z.append(x % 3)
                x //= 3
            dot = sum(a[d] * z[d] for d in range(h)) % 3
            for r in range(3):
                blocks[(dot+r) % 3].add(3*j+r)
        paths = []
        b = 10*i+5
        for a0, block in enumerate(blocks):
            xs = sorted(block)
            assert len(xs) == L
            assert all(1 <= q-p <= 5 for p, q in zip(xs, xs[1:]))
            path = [u, 2*N+6*i+2*a0]
            for x in xs:
                path += [x, N+(x+b) % N]
            path += [2*N+6*i+2*a0+1, v]
            paths.append(path)
        bundles.append(paths)
        subsets.append(blocks)
    return N, u, v, forms, bundles, subsets


def verify_coded_collision():
    for h in (4, 5, 6):
        N = 3**(h+1)
        t = 2*(N//200)
        N, u, v, forms, bundles, subsets = coded_theta(h, t)
        n = v+1
        assert t >= 2 and n == 2*N+6*t+2
        all_p = [p for b in bundles for p in b]
        es = [e for p in all_p for e in path_edges(p)]
        ground = set(es)
        ell = 2*(N//3)+3
        assert len(es) == len(ground) == 3*t*ell
        degree = Counter(x for e in ground for x in e)
        assert degree[u] == degree[v] == 3*t
        assert all(degree[x] == 2*t for x in range(2*N))
        assert all(degree[x] == 2 for x in range(2*N, 2*N+6*t))
        support = [c for b in bundles for c in theta_support(b)]
        assert Counter(e for c in support for e in cycle_edges(c)) == {
            e: 2 for e in ground}
        assert all(abs(branch_incidence_det(b)) == 2 for b in bundles)
        # Every pair of branches has N/9 common X-vertices, irrespective of
        # the matching or branch choice.  Check all pairs for this h,t.
        for i, j in combinations(range(t), 2):
            for a in range(3):
                for b in range(3):
                    assert len(subsets[i][a] & subsets[j][b]) == N//9
                    assert len(set(bundles[i][a][1:-1]) &
                               set(bundles[j][b][1:-1])) >= N//9
        # Even if some paths are put in the parity forest, their singleton
        # penalty is more than the N/18 matching-collision lower bound.
        for s in range(0, t+1, 2):
            certificate_excess = Fraction(s*N, 18) + Fraction((t-s)*(2*ell-1), 2)
            assert certificate_excess >= Fraction(t*N, 18)
        # The X-Y core contains the t entire matchings of offsets 10i+5.
        for i in range(t):
            b = 10*i+5
            assert all(edge(x, N+(x+b) % N) in ground for x in range(N))
        print(f'Coded collision h={h}: n={n}, t={t}, each matched branch pair '
              f'has >= {N//9} common internal vertices; all path edges checked.')


RING_PATH_INDEX = (0, 2, 5, 6)


def ring_cycles(k):
    return [tuple(14*i+(x-1) for i in range(k) for x in ringdata.PATHS[j])
            for j in RING_PATH_INDEX]


def ring_partition(k):
    q = tuple(14*i+(x-1) for i in range(k) for x in ringdata.Q0)
    triangles = [tuple(14*i+(x-1) for x in ringdata.TRIANGLE) for i in range(k)]
    return [ring_cycles(k)[0], q] + triangles


def overlay(k, p):
    vertices, base_edges = ringdata.ring(k)
    color = ringdata.ring_four_coloring(k)
    assert all(color[u] != color[v] for u, v in base_edges)
    special = {edge(14*(k-1)+(ringdata.RIGHT[j]-1), ringdata.LEFT[j]-1)
               for j in (0, 1)}
    assert special <= base_edges
    layer = {}
    for t in range(p):
        for u, v in base_edges:
            delta = -int((u, v) in special) + t*(color[v]-color[u])
            for x in range(p):
                e = edge((u, x), (v, (x+delta) % p))
                assert e not in layer
                layer[e] = t
    ground = set(layer)
    expect = {edge((u, x), (v, y)) for u, v in base_edges
              for x in range(p) for y in range(p)}
    assert ground == expect and len(ground) == 28*k*p*p

    def lift_vertex(z, t):
        j, local = divmod(z, 14)
        sheet, block = divmod(j, k)
        w = 14*block+local
        return (w, (sheet+t*color[w]) % p)

    def block(v, t):
        base, y = v
        return (t, base//14, (y-t*color[base]) % p)

    support, layer_out = [], []
    for t in range(p):
        for c in ring_cycles(k*p):
            support.append([lift_vertex(z, t) for z in c])
        for c in ring_partition(k*p):
            layer_out.append([lift_vertex(z, t) for z in c])
    assert len(support) == 4*p and all(len(c) == 14*k*p for c in support)
    assert Counter(e for c in support for e in cycle_edges(c)) == {e: 2 for e in ground}
    assert len(layer_out) == p*(k*p+2)
    check_partition(ground, layer_out)

    # Record the support transition link, preserving repeated edges in digons.
    link = defaultdict(list)
    for c in support:
        for vertex, pair in transitions(c):
            a, b = tuple(pair)
            assert layer[a] == layer[b]
            link[(vertex, layer[a])].append((a, b))
    assert len(link) == 14*k*p*p
    allowed = set()
    for (vertex, t), pairs in link.items():
        assert len(pairs) == 4
        deg = Counter(e for a, b in pairs for e in (a, b))
        assert len(deg) == 4 and all(x == 2 for x in deg.values())
        assert all(len(comp) % 2 == 0 for comp in graph_components(set(deg), pairs))
        allowed.update((vertex, frozenset(pair)) for pair in pairs)
    assert all(tr in allowed for c in layer_out for tr in transitions(c))

    # Global mixing: pair offset matchings in each base-edge K_{p,p} and
    # keep the p offset-0 rings.
    global_out = []
    for u, v in base_edges:
        for a in range(1, p, 2):
            x, path = 0, []
            for _ in range(p):
                path += [(u, x), (v, (x+a) % p)]
                x = (x-1) % p
            assert x == 0
            global_out.append(path)
    for x in range(p):
        global_out.extend([[(z, x) for z in c] for c in ring_partition(k)])
    P = 14*k*(p-1) + p*(k+2)
    assert len(global_out) == P
    check_partition(ground, global_out)

    def analyze(out):
        b, unsupported, marked, internal = 0, 0, set(), set()
        for c in out:
            ces = cycle_edges(c)
            labels = {layer[e] for e in ces}
            if len(labels) == 1:
                t = next(iter(labels))
                ids = {block(v, t) for v in c}
                if len(ids) == 1:
                    internal.update(ids)
            for i, vertex in enumerate(c):
                e1, e2 = ces[i-1], ces[i]
                tr = (vertex, frozenset((e1, e2)))
                unsupported += int(tr not in allowed)
                t1, t2 = layer[e1], layer[e2]
                if t1 != t2:
                    b += 1
                    marked.add(block(vertex, t1))
                    marked.add(block(vertex, t2))
        universe = {(t, i, s) for t in range(p) for i in range(k) for s in range(p)}
        assert universe-marked <= internal
        assert len(marked) <= 2*b
        assert len(out)+2*b >= k*p*p
        return b, unsupported, len(marked), len(internal)

    b0, unsupported0, marked0, internal0 = analyze(layer_out)
    assert b0 == unsupported0 == marked0 == 0 and internal0 == k*p*p
    b, unsupported, marked, internal = analyze(global_out)
    assert unsupported >= b
    print(f'Ring overlay k={k}, p={p}: n={14*k*p}, P={P}, b={b}, '
          f'unsupported={unsupported}, blocks={k*p*p}; '
          f'zero local odd defects; support-compatible cost={len(layer_out)}.')


def verify_ring_transition():
    ringdata.verify_gadget()
    for p in (5, 11, 17, 29):
        overlay(3, p)


def euler_tour(ground, start):
    adj = defaultdict(list)
    for e in ground:
        u, v = e
        adj[u].append((v, e))
        adj[v].append((u, e))
    assert all(len(a) % 2 == 0 for a in adj.values())
    used, stack, rev = set(), [start], []
    while stack:
        v = stack[-1]
        while adj[v] and adj[v][-1][1] in used:
            adj[v].pop()
        if not adj[v]:
            rev.append(stack.pop())
        else:
            w, e = adj[v].pop()
            assert e not in used
            used.add(e)
            stack.append(w)
    w = list(reversed(rev))
    assert w[0] == w[-1] and used == ground
    assert Counter(edge(a, b) for a, b in zip(w, w[1:])) == {e: 1 for e in ground}
    return w


def trail_transitions(w):
    assert w[0] == w[-1]
    es = [edge(a, b) for a, b in zip(w, w[1:])]
    assert len(es) == len(set(es))
    return [(w[i], frozenset((es[i-1], es[i]))) for i in range(len(es))]


def latin_factor(m, direction):
    assert direction in (-1, 1)
    result = []
    for r in range(m):
        c = []
        for j in range(m):
            x = (direction*j) % m
            c += [x, m+(x+r) % m, 2*m+(x+2*r) % m]
        result.append(c)
    return result


def verify_euler_transition():
    for m in (5, 9, 15, 25):
        parts = [range(0, m), range(m, 2*m), range(2*m, 3*m)]
        ground = {edge(u, v) for i, j in combinations(range(3), 2)
                  for u in parts[i] for v in parts[j]}
        triangles = [(i, m+j, 2*m+(i+j) % m) for i in range(m) for j in range(m)]
        check_partition(ground, triangles)
        backbone = [z for i in range(m) for z in (i, m+i, 2*m+i)]
        be = set(cycle_edges(backbone))
        chosen = [c for c in triangles if set(cycle_edges(c)) & be]
        remaining = [c for c in triangles if not (set(cycle_edges(c)) & be)]
        assert len(chosen) <= 3*m and len(remaining) >= m*m-3*m
        b_edges = {e for c in chosen for e in cycle_edges(c)}
        assert be <= b_edges
        b_walk = euler_tour(b_edges, 0)
        detours = defaultdict(list)
        for a, b, c in remaining:
            detours[a].append((b, c))
        inserted, walk = set(), [b_walk[0]]
        for j, a in enumerate(b_walk[:-1]):
            assert walk[-1] == a
            if a in detours and a not in inserted:
                for b, c in detours[a]:
                    walk += [b, c, a]
                inserted.add(a)
            walk.append(b_walk[j+1])
        assert inserted == set(detours)
        assert walk[0] == walk[-1]
        assert Counter(edge(a, b) for a, b in zip(walk, walk[1:])) == {
            e: 1 for e in ground}
        old = set(trail_transitions(walk))
        assert len(old) == len(ground)
        plus, minus = latin_factor(m, 1), latin_factor(m, -1)
        check_partition(ground, plus)
        check_partition(ground, minus)
        support = plus+minus
        assert len({frozenset(cycle_edges(c)) for c in support}) == 2*m
        assert Counter(e for c in support for e in cycle_edges(c)) == {
            e: 2 for e in ground}
        new = {tr for c in plus for tr in transitions(c)}
        lost = old-new
        assert len(lost) >= len(remaining)
        print(f'Euler m={m}: one Euler circuit, {len(remaining)} detour '
              f'triangles, {len(lost)} transitions changed to {m} Hamilton cycles.')


def verify_sparse_xor():
    # Two disjoint cycles on ten original vertices; keep one and split the
    # other into two paths.  This is a small instance of the Lovasz padding.
    c = (0, 1, 2, 3, 4, 5)
    p = [(6, 7, 8), (8, 9, 6)]
    original = set(cycle_edges(c)) | {e for q in p for e in path_edges(q)}
    assert len(original) == 10
    # p[0] and p[1] close through separate new vertices 10,11.
    padded = [tuple(q)+(10+i,) for i, q in enumerate(p)]
    aux = {(6, 10), (8, 10), (8, 11), (6, 11)}
    correction = (6, 10, 8, 11)
    cs = [c] + padded + [correction]
    count = Counter(e for q in cs for e in cycle_edges(q))
    assert all(count[e] == 1 for e in original)
    assert all(count[e] == 2 for e in aux)
    assert {e for e, z in count.items() if z % 2} == original
    assert len(cs) == 4 <= 3*10/4 and len(aux) == 4 <= 10
    assert len(graph_components(set(range(12)), aux)) >= 1
    print('GF(2) padding: exact finite sparse-overlap example; original edges '
          'occur once, four bipartite auxiliary edges twice.')


PETERSEN_SIXTHS = [
    (0,1,2,7,5,8,6,9,4), (0,1,2,3,8,5,7,9,4),
    (0,1,2,3,4,9,6,8,5), (0,1,6,8,3,4,9,7,5),
    (0,1,6,8,3,2,7,9,4), (0,1,6,9,7,2,3,8,5),
    (0,4,3,8,6,1,2,7,5), (0,4,3,2,1,6,9,7,5),
    (0,4,3,2,7,9,6,8,5), (1,2,7,5,8,3,4,9,6),
]
PETERSEN_HALVES = [
    (0,1,2,7,9,6,8,3,4), (0,1,6,8,5), (0,4,9,7,5),
    (1,2,3,4,9,6), (2,3,8,5,7),
]


def verify_petersen_fraction():
    ground = ringdata.P_EDGES
    assert len(ground) == 15
    assert not list(ringdata.hamilton_cycles(range(10), ground))
    # No 3- or 4-cycle; each Petersen 2-factor is two 5-cycles since there is
    # no Hamilton cycle.  Thus a 3-edge coloring is impossible.
    assert all(not all(edge(c[i], c[(i+1) % len(c)]) in ground
                       for i in range(len(c)))
               for k in (3, 4) for c in permutations(range(10), k))
    for cs, multiplicity in ((PETERSEN_SIXTHS, 6), (PETERSEN_HALVES, 2)):
        assert all(set(cycle_edges(c)) <= ground for c in cs)
        assert Counter(e for c in cs for e in cycle_edges(c)) == {
            e: multiplicity for e in ground}
    assert all(len(c) == 9 for c in PETERSEN_SIXTHS)
    sets = [set(cycle_edges(c)) for c in PETERSEN_SIXTHS]
    minor_edges = [(0,1), (0,4), (0,5), (1,2), (1,6),
                   (2,3), (2,7), (3,4), (3,8), (5,7)]
    assert det([[int(e in s) for s in sets] for e in minor_edges]) == -48
    # A standard perfect matching leaves two pentagons, giving tau=7.
    matching = {edge(i, i+5) for i in range(5)}
    assert matching <= ground
    check_partition(ground, [(0,1,2,3,4), (5,7,9,6,8)], matching)
    print('Petersen: phi=5/3 via ten 1/6 cycles (independent minor -48); '
          'five half-cycles cost 5/2, and the note proves this half optimum.')


def all_simple_cycles(vertices, ground):
    adj = {v: set() for v in vertices}
    for u, v in ground:
        adj[u].add(v)
        adj[v].add(u)
    for root in sorted(vertices):
        def visit(path, used):
            v = path[-1]
            for w in sorted(adj[v]):
                if w == root and len(path) >= 3 and path[1] < v:
                    yield tuple(path)
                elif w > root and w not in used:
                    yield from visit(path + [w], used | {w})
        yield from visit([root], {root})


PETERSEN_EVEN_HALVES = [
    (0,1,13,2,15,3,18,8,5,20,7,9,4),
    (0,1,2,16,7,9,23,6,22,8,21,5,12),
    (0,10,1,14,6,23,9,19,4,17,3,8,21,5),
    (0,10,1,14,6,9,24,7,2,3,4,11),
    (0,11,4,3,18,8,22,6,1,13,2,16,7,5,12),
    (0,4,9,6,8,3,2,7,5),
    (1,2,15,3,17,4,19,9,24,7,20,5,8,6),
]

def verify_even_petersen():
    base = sorted(ringdata.P_EDGES)
    private = {e: 10+i for i, e in enumerate(base)}
    ground = set(base)
    for (u, v), z in private.items():
        ground.update((edge(u, z), edge(v, z)))
    assert len(ground) == 45 and len(private) == 15
    degrees = Counter(v for e in ground for v in e)
    assert all(degrees[v] == 6 for v in range(10))
    assert all(degrees[v] == 2 for v in range(10, 25))

    def lift(c):
        out = []
        for i, u in enumerate(c):
            v = c[(i+1) % len(c)]
            out += [u, private[edge(u, v)]]
        return out

    support = PETERSEN_SIXTHS + [lift(c) for c in PETERSEN_SIXTHS]
    assert Counter(e for c in support for e in cycle_edges(c)) == {e: 6 for e in ground}
    assert all(set(cycle_edges(c)) <= ground for c in PETERSEN_EVEN_HALVES)
    assert Counter(e for c in PETERSEN_EVEN_HALVES for e in cycle_edges(c)) == {
        e: 2 for e in ground}
    dual = {e: Fraction(1, 9) if e in base else Fraction(1, 18) for e in ground}
    assert sum(dual.values()) == Fraction(10, 3)
    count = 0
    for c in all_simple_cycles(range(25), ground):
        assert sum(dual[e] for e in cycle_edges(c)) <= 1
        count += 1
    assert count == 15119
    outer, inner = (0,1,2,3,4), (5,7,9,6,8)
    triangles = [(i, i+5, private[edge(i, i+5)]) for i in range(5)]
    out = [outer, inner, lift(outer), lift(inner)] + triangles
    check_partition(ground, out)
    assert len(out) == 9
    print('Even Petersen expansion: n=25, phi=10/3, half optimum=7/2; '
          '15,119 dual cycle constraints and an actual 9-cycle partition.')


if __name__ == '__main__':
    verify_conflict_incidence()
    verify_thirds_bfs()
    verify_petersen_fraction()
    verify_even_petersen()
    verify_bundle_switch()
    verify_walecki()
    verify_grid()
    verify_local_link()
    verify_coded_collision()
    verify_ring_transition()
    verify_euler_transition()
    verify_sparse_xor()
    print('All finite certificates passed. Infinite claims require the note\'s proofs.')
