#!/usr/bin/env python3
"""Finite checks for StrengthAugmentation184Research.md; not a proof of Erdős 184.

The main infinite result in that note is a probabilistic existence proof.
Here an independent affine-plane construction witnesses the two-cycle case,
with actual strength bounds, a forest transversal, and a linear unrestricted
partition.  No exhaustive search or inference from solver failure is used.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random

import igraph as ig
import networkx as nx


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def cycle_edges(vs):
    assert len(vs) >= 3 and len(set(vs)) == len(vs)
    return frozenset(edge(a, b) for a, b in zip(vs, vs[1:] + vs[:1]))


class UnionFind:
    def __init__(self, n):
        self.par = list(range(n))
        self.rank = [0] * n

    def find(self, a):
        while self.par[a] != a:
            self.par[a] = self.par[self.par[a]]
            a = self.par[a]
        return a

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        if self.rank[a] < self.rank[b]:
            a, b = b, a
        self.par[b] = a
        if self.rank[a] == self.rank[b]:
            self.rank[a] += 1
        return True


def rainbow_forest(n, cycles):
    """Edmonds-style graphic/partition matroid intersection augmentations."""
    es, group, by_group = [], [], []
    for i, C in enumerate(cycles):
        ids = []
        for e in sorted(C):
            ids.append(len(es))
            es.append(e)
            group.append(i)
        by_group.append(ids)
    assert len(set(es)) == len(es)
    I = set()
    nontrivial = 0
    while len(I) < len(cycles):
        # Unique paths in the current graphic-independent set.
        adj = [[] for _ in range(n)]
        for x in I:
            a, b = es[x]
            adj[a].append((b, x))
            adj[b].append((a, x))
        root, parent, pedge, depth = [-1]*n, [-1]*n, [-1]*n, [0]*n
        for v in range(n):
            if root[v] != -1:
                continue
            root[v] = v
            stack = [v]
            while stack:
                u = stack.pop()
                for z, x in adj[u]:
                    if z == parent[u]:
                        continue
                    assert root[z] == -1
                    root[z], parent[z], pedge[z], depth[z] = v, u, x, depth[u] + 1
                    stack.append(z)
        used_groups = {group[x] for x in I}
        assert len(used_groups) == len(I)
        pred, queue = {}, deque()
        for i in range(len(cycles)):
            if i not in used_groups:
                for x in by_group[i]:
                    pred[x] = None
                    queue.append(x)
        last = None
        while queue and last is None:
            x = queue.popleft()
            if x not in I:
                a, b = es[x]
                if root[a] != root[b]:
                    last = x
                    break
                # x -> each existing edge in its fundamental cycle.
                while a != b:
                    if depth[a] < depth[b]:
                        a, b = b, a
                    y = pedge[a]
                    assert y in I
                    if y not in pred:
                        pred[y] = x
                        queue.append(y)
                    a = parent[a]
            else:
                # Replacing x by another edge of its group preserves the
                # partition matroid. Unused groups were all source nodes.
                for y in by_group[group[x]]:
                    if y not in I and y not in pred:
                        pred[y] = x
                        queue.append(y)
        assert last is not None, 'matroid-intersection augmentation failed'
        path = []
        while last is not None:
            path.append(last)
            last = pred[last]
        if len(path) > 1:
            nontrivial += 1
        old = len(I)
        I.symmetric_difference_update(path)
        assert len(I) == old + 1
        assert len({group[x] for x in I}) == len(I)
        uf = UnionFind(n)
        assert all(uf.join(*es[x]) for x in I)
    return [es[x] for x in sorted(I)], nontrivial



def two_arcs(C, a, b):
    """The two a-b arcs of an actual simple cycle, as ordered vertices."""
    adj = {}
    for u, v in C:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    assert a != b and a in adj and b in adj
    assert all(len(ns) == 2 for ns in adj.values())
    paths = []
    for first in sorted(adj[a]):
        path = [a, first]
        while path[-1] != b:
            candidates = adj[path[-1]] - {path[-2]}
            assert len(candidates) == 1 and len(path) <= len(C)
            path.append(next(iter(candidates)))
        paths.append(path)
    edges = [frozenset(edge(u, v) for u, v in zip(path, path[1:]))
             for path in paths]
    assert not edges[0] & edges[1] and edges[0] | edges[1] == C
    return paths


def balanced_berge_merge(cycles, weights):
    """Merge a clean incidence ring, balancing its two complementary cycles."""
    q = len(cycles)
    assert q >= 3 and len(set(cycles)) == q
    supports = [set(x for e in C for x in e) for C in cycles]
    marks = []
    for i in range(q):
        meet = supports[i] & supports[(i+1) % q]
        assert len(meet) == 1
        marks.append(next(iter(meet)))
    assert len(set(marks)) == q
    for i, j in combinations(range(q), 2):
        consecutive = j == i+1 or (i == 0 and j == q-1)
        assert len(supports[i] & supports[j]) == (1 if consecutive else 0)
    loads = Counter(e for C in cycles for e in C)
    assert all(a == 1 for a in loads.values())

    arcs, picks, discrepancy = [], [], Fraction()
    for i, C in enumerate(cycles):
        paths = two_arcs(C, marks[(i-1) % q], marks[i])
        masses = [sum((weights[edge(u, v)] for u, v in zip(p, p[1:])),
                      Fraction()) for p in paths]
        delta = masses[0] - masses[1]
        pick = 0 if abs(discrepancy + delta) <= abs(discrepancy - delta) else 1
        discrepancy += delta if pick == 0 else -delta
        picks.append(pick)
        arcs.append(paths)

    def join(complement):
        vertices = [marks[-1]]
        for i, paths in enumerate(arcs):
            path = paths[picks[i] ^ complement]
            assert path[0] == vertices[-1]
            vertices.extend(path[1:])
        assert vertices[-1] == vertices[0]
        return cycle_edges(vertices[:-1])

    out = [join(0), join(1)]
    assert not out[0] & out[1] and out[0] | out[1] == set(loads)
    old_mass = [sum((weights[e] for e in C), Fraction()) for C in cycles]
    out_mass = [sum((weights[e] for e in C), Fraction()) for C in out]
    assert min(out_mass) >= (sum(old_mass) - max(old_mass)) / 2
    return out


def verify_weighted_merges():
    """A moderate exact-arithmetic test of the balance, for nonuniform weights."""
    rng = Random(184)
    count = 0
    for q in range(3, 13):
        # C_i meets C_(i+1) only in mark i. All other vertices are private.
        cycles = [cycle_edges([(i-1) % q, q+2*i, i, q+2*i+1])
                  for i in range(q)]
        for _ in range(30):
            weights = {e: Fraction(rng.randrange(1, 21), rng.randrange(1, 21))
                       for C in cycles for e in C}
            new = balanced_berge_merge(cycles, weights)
            threshold = min(sum(weights[e] for e in C) for C in cycles)
            assert all(sum(weights[e] for e in C) >= threshold for C in new)
            count += 1
    # Exercise the paper's stronger sharpness deduction with independently
    # varying integer original strengths in [2t,D], not just uniform values.
    sharp_tests = 0
    for s in (3, 5, 9):
        t = 2
        while t < s*s:
            t *= 2
        D, L, q = 2*t+s-1, 2*t+s, 6
        cursor, ring = q, []
        for i in range(q):
            length = L if i % 2 == 0 else s
            private = list(range(cursor, cursor+length-2))
            cursor += length-2
            ring.append(cycle_edges([(i-1) % q] + private + [i]))
        for _ in range(10):
            weights = {e: Fraction(1, rng.randint(2*t, D))
                       for C in ring for e in C}
            new = balanced_berge_merge(ring, weights)
            assert all(sum(weights[e] for e in C) - max(weights[e] for e in C) >= 1
                       for C in new)
            sharp_tests += 1
    print(f'weighted Berge balance: {count} exact nonuniform rational tests; '
          f'{sharp_tests} varying-strength sharpness tests')


def verify_small_factor_enumeration():
    """All 100 pairs of 3-block partitions on six points, with multiplicity."""
    m, L = 6, 3
    parts = []
    for rest in combinations(range(1, m), L - 1):
        A = frozenset((0,) + rest)
        parts.append((A, frozenset(range(m)) - A))
    assert len(parts) == 10
    total_4cycles, cut_counts = 0, Counter()
    for first in parts:
        for second in parts:
            for A in first:
                for B in second:
                    h = len(A & B)
                    total_4cycles += h * (h - 1) // 2
            edges = [e for factor in (first, second) for block in factor
                     for e in cycle_edges(sorted(block))]
            graph = ig.Graph(n=m, edges=edges)  # parallel edges are intentional
            lam = graph.edge_connectivity() if graph.is_connected() else 0
            assert lam == 0 or lam >= 4
            cut_counts[lam] += 1
    mean = Fraction(total_4cycles, len(parts)**2)
    # Exact finite formula per pair of colors; its limit is (L-1)^2/2.
    assert mean == Fraction(m * (L - 1)**2, 2 * (m - 1)) == Fraction(12, 5)
    assert cut_counts == {0: 10, 4: 90}
    six_cycles = 0
    for A, B, C in product(parts, repeat=3):
        for a, b, c in product(A, B, C):
            for x, y, z in product(a & b, b & c, c & a):
                six_cycles += len({x, y, z}) == 3
    six_mean = Fraction(six_cycles, len(parts)**3)
    assert six_mean == Fraction(m * (m - 2) * (L - 1)**3, (m - 1)**2)
    assert six_mean == Fraction(192, 25)
    print(f'equal-factor check: 100 pairs, cut counts {dict(cut_counts)}, '
          f'4-cycle expectation {mean}; 1000 triples, 6-cycle expectation {six_mean}')


def verify_affine_parameters():
    """Check symbolic-family arithmetic on seven values; no graph built."""
    for a in range(1, 8):
        x = 3 ** (2 * a)
        q, s, t = x**3, (x + 1) // 2, 2 * (x*x - x + 1)
        D, n, m = 2*t + s - 1, s*q*q, q*q
        assert s % 2 == 1 and t % 2 == 0 and s*t == q + 1
        assert t >= s*s and q >= D + 1
        assert m >= 2*t and 4*t >= D and m*(s-1) >= D
        assert n == (x**7 + x**6) // 2
        residual = m*s*(s-1)//2
        assert residual * 4 == n*(x-1)
        assert Fraction(s, D) < Fraction(1, 5)
        packed_cycles = q*(q+1)
        assert packed_cycles + m*(s-1)//2 < n
    print('affine infinite-family parameter identities: 7 finite values checked')


def chordless_cycle(graph):
    """Find an induced cycle by shortening an ordinary cycle at chords."""
    basis = nx.cycle_basis(graph)
    if not basis:
        return None
    cyc = basis[0]
    while True:
        chord = None
        for i in range(len(cyc)):
            for j in range(i + 2, len(cyc)):
                if i == 0 and j == len(cyc) - 1:
                    continue
                if graph.has_edge(cyc[i], cyc[j]):
                    chord = (i, j)
                    break
            if chord:
                break
        if chord is None:
            return cyc
        i, j = chord
        a = cyc[i:j+1]
        b = cyc[j:] + cyc[:i+1]
        cyc = min((a, b), key=len)


def verify_batched_exchange(s, t, points, L, n, factors, P, R_cycles,
                            all_P_edges, all_edges, D):
    """Actual disjoint ring switches, with the excess-edge accounting bound."""
    # Here s=3, so there is one residual Hamilton triangle per island and
    # every factor can be devoted to that one cycle type.
    assert s == 3 and len(R_cycles) == points
    group_id = {cyc: i for i, cyc in enumerate(P)}
    weights = {e: Fraction(1, D) for e in all_edges}
    remaining = set(range(points))
    used_p, covered_r, out = set(), set(), []
    batches, n_rings = [], 0
    for h in range(t):
        J = nx.Graph()
        J.add_nodes_from((0, u) for u in sorted(remaining))
        for layer in range(s):
            for _, _, islands, cyc in factors[layer][h]:
                p = group_id[cyc]
                J.add_node((1, p))
                J.add_edges_from(((1, p), (0, u))
                                 for u in sorted(islands & remaining))
        M = len(remaining)
        assert J.number_of_nodes() == M + s*points//L
        assert J.number_of_edges() == s*M
        excess = J.number_of_edges() - J.number_of_nodes()
        selected_r = set()
        while True:
            nodes = chordless_cycle(J)
            if nodes is None:
                break
            ring_p = [x for kind, x in nodes if kind == 1]
            ring_r = [x for kind, x in nodes if kind == 0]
            assert len(ring_p) == len(ring_r) and len(ring_p) >= 3
            assert not used_p.intersection(ring_p)
            assert not covered_r.intersection(ring_r)
            induced = J.subgraph(nodes)
            assert induced.number_of_edges() == len(nodes)
            ring = [P[x] if kind == 1 else R_cycles[x] for kind, x in nodes]
            new = balanced_berge_merge(ring, weights)
            assert all(Fraction(len(C)-1, D) >= 1 for C in new)
            used_p.update(ring_p)
            covered_r.update(ring_r)
            selected_r.update(ring_r)
            out.extend(new)
            n_rings += 1
            J.remove_nodes_from(nodes)
        assert len(selected_r)*(L+s-4) >= excess
        remaining.difference_update(selected_r)
        assert Fraction(len(remaining)) <= (Fraction(M) -
            (Fraction((s-1)*M) - Fraction(s*points, L))/(L+s-4))
        batches.append(len(selected_r))
    fixed = Fraction(s*points, L*(s-1))
    theoretical = fixed + (points-fixed) * (Fraction(L-3, L+s-4) ** t)
    assert Fraction(len(remaining)) <= theoretical
    revised = [C for i, C in enumerate(P) if i not in used_p] + out
    loads = Counter(e for C in revised for e in C)
    assert all(v == 1 for v in loads.values())
    gained = set().union(*(R_cycles[i] for i in covered_r)) if covered_r else set()
    assert set(loads) == set(all_P_edges) | gained
    assert len(gained) == s*len(covered_r)
    assert len(revised) == len(P) - len(used_p) + 2*n_rings < len(P)
    assert all(Fraction(len(C)-1, D) >= 1 for C in revised)
    trans, augmentations = rainbow_forest(n, revised)
    assert len(trans) == len(revised)
    print(f'batched exchange: residual triangles covered per factor={batches}, '
          f'rings={n_rings}, gained={len(gained)}/{s*points} edges, '
          f'packing={len(revised)}, forest-transversal={len(trans)}, '
          f'augmenting exchanges={augmentations}')


def verify():
    # Affine plane of prime order 11.  Its 12 directions are partitioned
    # into 3 clone layers of 4 directions each.
    q, s, t = 11, 3, 4
    L, points, n = q, q * q, s * q * q
    D = 2 * t + s - 1
    assert q + 1 == s * t and L - 1 == D and t % 2 == 0
    v = lambda layer, point: layer * points + point

    groups, factors = [], [[[] for _ in range(t)] for _ in range(s)]
    for direction in range(q + 1):
        layer, factor = divmod(direction, t)
        for b in range(q):
            if direction < q:
                xy = [(x, (direction * x + b) % q) for x in range(q)]
            else:
                xy = [(b, y) for y in range(q)]
            islands = frozenset(x * q + y for x, y in xy)
            cyc = [v(layer, x * q + y) for x, y in xy]
            group = (layer, factor, islands, cycle_edges(cyc))
            groups.append(group)
            factors[layer][factor].append(group)

    assert len(groups) == q * (q + 1)
    for layer in range(s):
        for factor in range(t):
            seen = Counter(x for _, _, I, _ in factors[layer][factor] for x in I)
            assert seen == Counter({x: 1 for x in range(points)})
    # Distinct affine lines have at most one common point.  This is the
    # no-4-cycle property of the group/island incidence graph.
    intersections = Counter(len(A[2] & B[2]) for A, B in combinations(groups, 2))
    assert set(intersections) <= {0, 1}

    P = [g[3] for g in groups]
    all_P_edges = Counter(e for C in P for e in C)
    assert all(x == 1 for x in all_P_edges.values())
    R_cycles = [cycle_edges([v(j, i) for j in range(s)]) for i in range(points)]
    R = set().union(*R_cycles)
    assert len(R) == points * 3 == n
    assert not (R & set(all_P_edges))
    all_edges = R | set(all_P_edges)
    assert len(all_edges) == n * D // 2
    degrees = Counter(x for e in all_edges for x in e)
    assert all(degrees[x] == D for x in range(n))
    assert all(degrees[x] % 2 == 0 for x in range(n))

    # Each pair of selected factors in a layer is connected, so because
    # its two 2-factors have the same cycle length it is 4-edge-connected.
    for layer in range(s):
        for h in range(0, t, 2):
            pair = set().union(*(g[3] for factor in (h, h + 1)
                                 for g in factors[layer][factor]))
            local = [(a - layer * points, b - layer * points) for a, b in pair]
            graph = ig.Graph(n=points, edges=local)
            assert graph.is_connected() and graph.edge_connectivity() >= 4
    G = ig.Graph(n=n, edges=sorted(all_edges))
    lam = G.edge_connectivity()
    assert 2 * t <= lam <= D
    # Consequently every original edge strength lies in [lam,D]; if lam=D
    # all strengths are exactly D.  Do not substitute residual strengths.
    assert Fraction(L - 1, D) >= 1
    assert Fraction(s, lam) < Fraction(1, 2)
    if lam == D:
        assert Fraction(L - 1, D) == 1
        assert Fraction(s, D) == Fraction(3, 10)

    # Find a forest transversal by graphic/partition matroid augmentations;
    # first record that this particular simple greedy ordering gets stuck.
    trial = UnionFind(n)
    greedy_failure = None
    for i, C in enumerate(P):
        if not any(trial.join(a, b) for a, b in sorted(C)):
            greedy_failure = i
            break
    assert greedy_failure is not None
    trans, exchanges = rainbow_forest(n, P)
    assert len(trans) == len(P)
    assert all(sum(e in C for e in trans) == 1 for C in P)
    uf = UnionFind(n)
    assert all(uf.join(a, b) for a, b in trans)
    tree = list(trans)
    for a, b in sorted(all_edges):
        if uf.join(a, b):
            tree.append((a, b))
    assert len(tree) == n - 1

    # Check actual blocks in representative released-two-cycle graphs.
    # The all-pairs incidence check above supplies the general structural
    # reason; these explicit block computations are separate sanity checks.
    tested = 0
    pairs = list(combinations(range(len(P)), 2))
    for i, j in pairs[::max(1, len(pairs) // 32)][:32]:
        J = nx.Graph()
        J.add_nodes_from(range(n))
        J.add_edges_from(R | set(P[i]) | set(P[j]))
        blocks = {frozenset(edge(a, b) for a, b in es)
                  for es in nx.biconnected_component_edges(J)}
        assert blocks == set(R_cycles) | {P[i], P[j]}
        tested += 1

    # A global three-cycle exchange crosses the two-frozen barrier.  The
    # plane points are A=(0,0), B=(3,0), C=(8,9); their three sides have
    # directions 0, 4 and 8, and hence lie in three different layers.
    A, B, C = 0, 3*q, 8*q+9
    chosen = [0*q+0, 4*q+10, 8*q+0]
    assert [groups[i][0] for i in chosen] == [0, 1, 2]
    assert groups[chosen[0]][2] & {A, B, C} == {A, B}
    assert groups[chosen[1]][2] & {A, B, C} == {B, C}
    assert groups[chosen[2]][2] & {A, B, C} == {C, A}
    ring = [P[chosen[0]], R_cycles[B], P[chosen[1]],
            R_cycles[C], P[chosen[2]], R_cycles[A]]
    weights = {e: Fraction(1, D) for e in all_edges}
    new = balanced_berge_merge(ring, weights)
    assert all(Fraction(len(cyc)-1, D) >= 1 for cyc in new)
    revised = [cyc for i, cyc in enumerate(P) if i not in chosen] + new
    revised_loads = Counter(e for cyc in revised for e in cyc)
    assert all(v == 1 for v in revised_loads.values())
    gained = set().union(R_cycles[A], R_cycles[B], R_cycles[C])
    assert set(revised_loads) == set(all_P_edges) | gained
    assert len(revised) == len(P)-1 and len(gained) == 9
    assert len(all_edges - set(revised_loads)) == len(R)-9
    trans_new, exchanges_new = rainbow_forest(n, revised)
    assert len(trans_new) == len(revised)
    assert all(sum(e in cyc for e in trans_new) == 1 for cyc in revised)
    print(f'global exchange: 3 packed + 3 light cycles -> 2 sharp-heavy '
          f'cycles of lengths {[len(cyc) for cyc in new]}, '
          f'gain={len(gained)} edges, packing={len(revised)}, '
          f'new forest-transversal={len(trans_new)} '
          f'(augmenting exchanges={exchanges_new})')

    verify_batched_exchange(s, t, points, L, n, factors, P, R_cycles,
                            all_P_edges, all_edges, D)

    # Explicit unrestricted edge partition: the packed cycles plus the
    # light triangles in the residual.  Every edge occurs exactly once.
    partition = P + R_cycles
    loads = Counter(e for C in partition for e in C)
    assert set(loads) == all_edges and all(x == 1 for x in loads.values())
    assert len(partition) == 253 < n
    # Although the light cycles cannot all be met under the 2/strength
    # marginal cap, a different forest really can meet every output cycle.
    all_trans, full_exchanges = rainbow_forest(n, partition)
    assert len(all_trans) == len(partition)
    assert sum(e in R for e in all_trans) == len(R_cycles)
    assert Fraction(2*len(R), D) < len(R_cycles)
    print(f'whole partition: forest-transversal={len(all_trans)}, '
          f'residual edges in transversal={len(R_cycles)}, '
          f'2w(residual)={Fraction(2*len(R), D)}, '
          f'augmenting exchanges={full_exchanges}')
    print(f'affine example: n={n}, m={len(all_edges)}, degree={D}, '
          f'edge-connectivity={lam}, packing={len(P)}, '
          f'residual-edges={len(R)}, unrestricted-cycles={len(partition)}')
    print(f'group-pair intersections {dict(intersections)}, '
          f'greedy-stops-at={greedy_failure}, forest-transversal={len(trans)}, '
          f'augmenting exchanges={exchanges}, released-pair block checks={tested}')
    print('all finite exact edge, strength-bound, forest and partition checks passed')


if __name__ == '__main__':
    verify_weighted_merges()
    verify_small_factor_enumeration()
    verify_affine_parameters()
    verify()
