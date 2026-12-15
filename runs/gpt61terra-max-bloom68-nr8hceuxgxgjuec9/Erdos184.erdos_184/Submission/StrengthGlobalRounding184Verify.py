#!/usr/bin/env python3
"""Finite checks for StrengthGlobalRounding184Research.md; not a proof of EG.

Requires NetworkX and python-igraph. It constructs actual cycle partitions,
uses exact rational weights, and computes original strengths by recursive
mincuts. The companion note supplies the all-orders proofs.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random
import sys

import networkx as nx
from StrengthGlobal184Verify import strength_mincuts


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    return {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p), p
    return {edge(a, b) for a, b in zip(p, p[1:])}


def weight(edges, w):
    return sum((w[e] for e in edges), F(0))


def actual_strengths(g):
    es = sorted(edge(*e) for e in g.edges())
    k = strength_mincuts(g.number_of_nodes(), es)
    return dict(zip(es, k))


def walecki_paths(pairs):
    """Hamilton-path partition of even clique, with arbitrary endpoint pairs."""
    r = len(pairs)
    assert r >= 1
    assignment = {}
    for j, (a, b) in enumerate(pairs):
        assignment[j] = a
        assignment[j + r] = b
    assert len(set(assignment.values())) == 2 * r
    out = {}
    for j in range(r):
        labs = [j]
        for k in range(1, r):
            labs += [(j - k) % (2 * r), (j + k) % (2 * r)]
        labs.append((j - r) % (2 * r))
        p = [assignment[a] for a in labs]
        assert len(p) == 2 * r and len(set(p)) == 2 * r
        out[frozenset((p[0], p[-1]))] = p
    seen = set()
    for p in out.values():
        es = path_edges(p)
        assert not seen & es
        seen |= es
    all_vertices = set(assignment.values())
    assert seen == {edge(a, b) for a, b in combinations(all_vertices, 2)}
    return out


def walecki_clique_odd(vertices):
    """Hamilton decomposition of clique of odd order; explicit cyclic orders."""
    assert len(vertices) >= 3 and len(vertices) % 2 == 1
    z, other = vertices[0], vertices[1:]
    r = len(other) // 2
    paths = walecki_paths([(other[j], other[j+r]) for j in range(r)])
    cycles = [[z] + p for p in paths.values()]
    seen = set()
    for c in cycles:
        es = cycle_edges(c)
        assert not seen & es
        seen |= es
    assert seen == {edge(a, b) for a, b in combinations(vertices, 2)}
    return cycles


def random_clique_matching(rng):
    sizes = [2 * rng.randint(1, 4) for _ in range(rng.randint(4, 8))]
    while 2 * max(sizes) > sum(sizes):
        sizes = [2 * rng.randint(1, 4) for _ in range(rng.randint(4, 8))]
    blocks, block_of = [], {}
    for s in sizes:
        b = list(range(len(block_of), len(block_of) + s))
        blocks.append(b)
        for v in b:
            block_of[v] = len(blocks) - 1
    vertices = list(range(len(block_of)))
    for _ in range(20000):
        rng.shuffle(vertices)
        matching = [(vertices[2*i], vertices[2*i+1])
                    for i in range(len(vertices)//2)]
        if all(block_of[u] != block_of[v] for u, v in matching):
            return blocks, block_of, matching
    raise AssertionError(('random matching rejection limit', sizes))


def quotient_cycles(blocks, block_of, matching):
    """Partition even loopless quotient into simple labelled multicycles."""
    ends = [(block_of[u], block_of[v]) for u, v in matching]
    remaining = set(range(len(matching)))
    cycles = []
    while remaining:
        first = next(iter(remaining))
        start = ends[first][0]
        trail_v, trail_e, position, used = [start], [], {start: 0}, set()
        x = start
        while True:
            avail = [i for i in remaining - used if x in ends[i]]
            assert avail, ('stuck quotient trail', x, trail_v, trail_e)
            i = min(avail)
            used.add(i)
            a, b = ends[i]
            y = b if a == x else a
            assert y != x
            trail_e.append(i)
            if y in position:
                k = position[y]
                vs, es = trail_v[k:], trail_e[k:]
                assert len(vs) == len(es) >= 2 and len(set(vs)) == len(vs)
                for j, eid in enumerate(es):
                    assert set(ends[eid]) == {vs[j], vs[(j+1) % len(vs)]}
                remaining.difference_update(es)
                cycles.append((vs, es))
                break
            position[y] = len(trail_v)
            trail_v.append(y)
            x = y
    assert sum(len(es) for _, es in cycles) == len(matching)
    return cycles


def check_clique_matching(rng, perturbed=False):
    blocks, block_of, matching = random_clique_matching(rng)
    n = len(block_of)
    qs = quotient_cycles(blocks, block_of, matching)

    def endpoint(eid, group):
        matches = [v for v in matching[eid] if block_of[v] == group]
        assert len(matches) == 1
        return matches[0]

    pairs = [[] for _ in blocks]
    for vs, es in qs:
        for i, group in enumerate(vs):
            a = endpoint(es[i-1], group)
            b = endpoint(es[i], group)
            assert a != b
            pairs[group].append((a, b))
    bank = []
    for i, b in enumerate(blocks):
        assert len(pairs[i]) == len(b)//2
        assert set(x for p in pairs[i] for x in p) == set(b)
        bank.append(walecki_paths(pairs[i]))

    g = nx.Graph()
    g.add_nodes_from(range(n))
    for b in blocks:
        g.add_edges_from(combinations(b, 2))
    g.add_edges_from(matching)
    base_edges = {edge(*e) for e in g.edges()}
    extra = set()
    if perturbed:
        candidates = [edge(a, b) for a, b in combinations(range(n), 2)
                      if not g.has_edge(a, b)]
        rng.shuffle(candidates)
        limit = min(n, len(candidates)) if rng.randrange(2) else len(candidates)
        q = rng.randint(1, limit) if candidates else 0
        extra = set(candidates[:q])
        g.add_edges_from(extra)
    strengths = actual_strengths(g)
    w = {e: F(1, k) for e, k in strengths.items()}
    weighted_groups = [sum((F(1, g.degree(v)) for v in b), F(0)) for b in blocks]
    thresholds = (F(1, 4), F(1, 2), F(9, 10))
    seen, kept, lifted = set(), [set() for _ in thresholds], []
    for vs, es in qs:
        c = []
        for i, group in enumerate(vs):
            a, b = endpoint(es[i-1], group), endpoint(es[i], group)
            p = list(bank[group][frozenset((a, b))])
            if p[0] != a:
                p.reverse()
            assert p[0] == a and p[-1] == b
            c.extend(p)
        ces = cycle_edges(c)
        assert ces <= set(strengths) and not seen & ces
        seen |= ces
        mass = weight(ces, w)
        assert mass >= sum((weighted_groups[i] for i in vs), F(0))
        if not perturbed:
            assert mass >= len(vs) >= 2
            assert min(mass - w[e] for e in ces) >= F(3, 2)
        for i, threshold in enumerate(thresholds):
            if mass >= threshold:
                kept[i] |= ces
            else:
                assert all(weighted_groups[j] < threshold for j in vs)
        lifted.append(c)
    assert seen == base_edges
    assert 4*len(lifted) <= n
    if not perturbed:
        assert all(g.degree(v) == len(blocks[block_of[v]]) for v in g)
    residuals = [len(set(strengths)-kept[i]) for i in range(len(thresholds))]
    assert all(residuals[i] <= F(len(extra), 1)/(1-threshold)
               for i, threshold in enumerate(thresholds))
    return n, len(g.edges()), len(lifted), len(qs), len(extra), max(residuals)


def artificial_graph(s):
    assert s >= 7 and s % 2 == 1
    u, v = 0, 1
    eps = F(1, s**3)
    ear1 = [u, s, s+1, v]
    ear2 = [u, s+2, s+3, v]
    g = nx.Graph()
    n = 3*s+4
    g.add_nodes_from(range(n))
    core = {edge(a, b) for a, b in combinations(range(s), 2)}
    ears = path_edges(ear1) | path_edges(ear2)
    petals = []
    high, low = set(), set()
    for a in range(s):
        p, q = s+4+2*a, s+5+2*a
        petals.append([a, p, q])
        high |= {edge(a, p), edge(a, q)}
        low.add(edge(p, q))
    all_edges = core | ears | high | low
    g.add_edges_from(all_edges)
    w = {e: eps for e in core | low}
    w.update({e: F(2, 3) for e in ears})
    w.update({e: 1-eps for e in high})
    assert set(w) == all_edges
    assert len(all_edges) == s*(s-1)//2 + 3*s + 6
    assert nx.is_connected(g) and not list(nx.bridges(g))
    assert all(g.degree(a) % 2 == 0 for a in g)
    assert all(weight({edge(a, b) for b in g[a]}, w) >= 1 for a in g)
    assert weight(all_edges, w) <= n-1
    return g, w, core, ears, petals, (ear1, ear2)


def forest_check(vertices, edges):
    g = nx.Graph()
    g.add_nodes_from(vertices)
    g.add_edges_from(edges)
    assert nx.is_forest(g)


def check_forest_marginals(s, core, ears):
    """Enumerate the note's exact forest mixture in the main block."""
    eps = F(1, s**3)
    u, v = 0, 1
    earpaths = ([u, s, s+1, v], [u, s+2, s+3, v])
    ear_edge_lists = [list(zip(p, p[1:])) for p in earpaths]
    vertices = list(range(s+4))
    acc = {e: F(0) for e in core | ears}
    total = F(0)
    core_choices = [(None, 1-len(core)*eps)] + [(e, eps) for e in sorted(core)]
    for removed in product(range(3), repeat=2):
        f = set()
        for p, k in zip(ear_edge_lists, removed):
            f |= {edge(a, b) for j, (a, b) in enumerate(p) if j != k}
        for e, probability in core_choices:
            ff = f | ({e} if e is not None else set())
            forest_check(vertices, ff)
            pp = probability / 9
            total += pp
            for x in ff:
                acc[x] += pp
    assert total == 1
    assert all(acc[e] == eps for e in core)
    assert all(acc[e] == F(2, 3) for e in ears)
    # One private triangle's exact forest mixture.
    a, p, q = 0, 1, 2
    h1, h2, light = edge(a, p), edge(a, q), edge(p, q)
    choices = [({h1, h2}, 1-3*eps/2), ({h1, light}, eps/2),
               ({h2, light}, eps/2), (set(), eps/2)]
    assert sum(prob for _, prob in choices) == 1
    for f, _ in choices:
        forest_check([a, p, q], f)
    assert sum(prob for f, prob in choices if h1 in f) == 1-eps
    assert sum(prob for f, prob in choices if h2 in f) == 1-eps
    assert sum(prob for f, prob in choices if light in f) == eps


def core_uv_path(e, s):
    u, v = 0, 1
    a, b = e
    if {a, b} == {u, v}:
        return [u, v]
    if u in e or v in e:
        x = next(x for x in e if x not in (u, v))
        return [u, x, v]
    return [u, a, b, v]


def close_path_with_ear(path, ear):
    assert path[0] == ear[0] and path[-1] == ear[-1]
    return path + list(reversed(ear[1:-1]))


def two_core_hamilton_paths(s):
    ell = s-2
    one_based = list(range(1, ell+1))
    second = list(range(2, ell, 2)) + [1] + list(range(3, ell-3, 2)) + [ell, ell-2]
    assert len(second) == ell and set(second) == set(one_based)
    a = [0] + [x+1 for x in one_based] + [1]
    b = [0] + [x+1 for x in second] + [1]
    assert not path_edges(a) & path_edges(b)
    return a, b


def check_artificial(s):
    g, w, core, ears, petals, earpaths = artificial_graph(s)
    n = g.number_of_nodes()
    check_forest_marginals(s, core, ears)
    all_e = set(w)
    # An actual simple sharp-heavy cycle through every edge, exact arithmetic.
    for e in core:
        c = close_path_with_ear(core_uv_path(e, s), earpaths[0])
        ce = cycle_edges(c)
        assert e in ce and ce <= all_e
        assert min(weight(ce, w)-w[f] for f in ce) >= 1
    for e in ears:
        ear = earpaths[0] if e in path_edges(earpaths[0]) else earpaths[1]
        ce = cycle_edges(close_path_with_ear([0, 1], ear))
        assert e in ce and min(weight(ce, w)-w[f] for f in ce) >= 1
    for c in petals:
        ce = cycle_edges(c)
        assert min(weight(ce, w)-w[f] for f in ce) >= 1

    # Explicit maximum-coverage integral primal for c=1.
    p1, p2 = two_core_hamilton_paths(s)
    packed = [close_path_with_ear(p1, earpaths[0]),
              close_path_with_ear(p2, earpaths[1])] + petals
    seen = set()
    for c in packed:
        ce = cycle_edges(c)
        assert ce <= all_e and not seen & ce and weight(ce, w) >= 1
        seen |= ce
    deficit = len(all_e-seen)
    assert deficit == len(core)-2*(s-1) == (s-1)*(s-4)//2
    assert all_e-seen <= core
    # The two negative ears and all positive core edges yield the displayed
    # dual objective; its cycle feasibility is proved structurally in the note.
    distinguished = {edge(earpaths[0][0], earpaths[0][1]),
                     edge(earpaths[1][0], earpaths[1][1])}
    dual = {e: (1 if e in core else -(s-1) if e in distinguished else 0)
            for e in all_e}
    assert sum(dual.values()) == deficit and max(dual.values()) <= 1
    for c in packed:
        ce = cycle_edges(c)
        assert sum(dual[e] for e in ce) <= 0

    # Independent exact original-strength computation and genuine partition.
    strengths = actual_strengths(g)
    assert all(strengths[e] == s-1 for e in core)
    assert all(strengths[e] == 2 for e in all_e-core)
    true_w = {e: F(1, k) for e, k in strengths.items()}
    true_cycles = walecki_clique_odd(list(range(s))) + petals
    true_cycles.append(earpaths[0] + list(reversed(earpaths[1][1:-1])))
    seen = set()
    for c in true_cycles:
        ce = cycle_edges(c)
        assert ce <= all_e and not seen & ce and weight(ce, true_w) > 1
        seen |= ce
    assert seen == all_e
    assert len(true_cycles) == (3*s+1)//2 < n/2
    return n, len(all_e), deficit, len(true_cycles)


def all_simple_cycles(g):
    """Enumerate undirected simple cycles once; the least vertex is root."""
    adj = {u: sorted(g[u]) for u in g}
    for root in sorted(g):
        path, used = [root], {root}

        def dfs(u):
            for v in adj[u]:
                if v == root:
                    if len(path) >= 3 and path[1] < path[-1]:
                        yield tuple(path)
                elif v > root and v not in used:
                    used.add(v)
                    path.append(v)
                    yield from dfs(v)
                    path.pop()
                    used.remove(v)
        yield from dfs(root)


def exhaustive_artificial_cycle_check(s):
    """Check every dual inequality at four actual thresholds for small s."""
    g, w, core, ears, _, earpaths = artificial_graph(s)
    distinguished = {edge(earpaths[0][0], earpaths[0][1]),
                     edge(earpaths[1][0], earpaths[1][1])}
    dual = {e: (1 if e in core else -(s-1) if e in distinguished else 0)
            for e in w}
    counts = [0, 0, 0, 0]
    thresholds = (F(1), F(1, 2), F(1, 10), F(1, 40))
    assert F(1, s*s) < min(thresholds)
    for c in all_simple_cycles(g):
        ce = cycle_edges(c)
        mass = weight(ce, w)
        for i, threshold in enumerate(thresholds):
            if mass >= threshold:
                counts[i] += 1
                assert sum(dual[e] for e in ce) <= 0, (s, threshold, c)
                if ce & core:
                    assert bool(ce & path_edges(earpaths[0])) != \
                           bool(ce & path_edges(earpaths[1]))
                    assert len(ce & core) <= s-1
    return counts


def cubic_cone():
    """Original r=3 example, with exact integral and fractional witnesses."""
    H = nx.Graph()
    H.add_nodes_from(range(16))
    for i in range(3):
        b = [5*i+j for j in range(5)]
        H.add_edges_from(combinations(b, 2))
        H.remove_edges_from([(b[0], b[1]), (b[0], b[2]), (b[3], b[4])])
        H.add_edge(15, b[0])
    assert all(H.degree(v) == 3 for v in H)
    assert all(edge(15, 5*i) in {edge(*e) for e in nx.bridges(H)}
               for i in range(3))
    J = H.copy()
    J.add_node(16)
    J.add_edges_from((16, v) for v in H)
    cycles = [[0, 3, 1, 2, 16, 4], [0, 15, 5, 9, 16],
              [1, 4, 2, 3, 16], [5, 8, 6, 7, 16],
              [6, 9, 7, 8, 16], [10, 14, 12, 11, 16, 15],
              [11, 13, 12, 16, 14]]
    singles = {edge(10, 13), edge(10, 16), edge(13, 16)}
    target = {edge(*e) for e in J.edges()}
    seen = set()
    for c in cycles:
        ce = cycle_edges(c)
        assert len(c) >= 5 and not seen & ce
        seen |= ce
    assert target-seen == singles
    assert len(target) == 40

    # Explicit exact fractional 3-path partition of cubic H; lift through hub.
    fractional_cycles = []
    for u, v in sorted(edge(*e) for e in H.edges()):
        left, right = sorted(set(H[u]) - {v}), sorted(set(H[v]) - {u})
        assert len(left) == len(right) == 2
        assignment = next(p for p in permutations(right)
                          if all(a != b for a, b in zip(left, p)))
        for a, b in zip(left, assignment):
            fractional_cycles.append([16, a, u, v, b])
    loads = {e: F(0) for e in target}
    for c in fractional_cycles:
        ce = cycle_edges(c)
        assert len(c) == 5 and ce <= target
        for e in ce:
            loads[e] += F(1, 6)
    assert all(x == 1 for x in loads.values())
    return J, cycles, singles, fractional_cycles


def check_dense_true_strength(t):
    """Check integral and fractional certificates in the connected dense sum."""
    assert t >= 2
    J, small_cycles, small_singles, fractional = cubic_cone()
    core = list(range(2*t+1))
    hub = 0
    g = nx.Graph()
    n = 18*t+1
    g.add_nodes_from(range(n))
    clique_edges = {edge(a, b) for a, b in combinations(core, 2)}
    g.add_edges_from(clique_edges)
    mapping = []
    for i in range(t):
        mp = {j: 2*t+1+16*i+j for j in range(16)}
        mp[16] = hub
        mapping.append(mp)
        g.add_edges_from((mp[a], mp[b]) for a, b in J.edges())
    assert len(g.edges()) == 2*t*t+41*t and nx.is_connected(g)
    assert all(g.degree(v) % 2 == 0 for v in g)
    strengths = actual_strengths(g)
    assert all(strengths[e] == 2*t for e in clique_edges)
    assert all(strengths[e] == 4 for e in set(strengths)-clique_edges)
    w = {e: F(1, k) for e, k in strengths.items()}
    clique_cycles = walecki_clique_odd(core)
    packed = list(clique_cycles)
    for mp in mapping:
        packed += [[mp[v] for v in c] for c in small_cycles]
    seen = set()
    for c in packed:
        ce = cycle_edges(c)
        assert ce <= set(w) and not seen & ce and weight(ce, w) > 1
        seen |= ce
    singles = {edge(mp[a], mp[b]) for mp in mapping for a, b in small_singles}
    assert set(w)-seen == singles and len(singles) == 3*t
    # Every selected fractional column is sharp-heavy and edge loads equal 1.
    loads = {e: F(0) for e in w}
    for c in clique_cycles:
        ce = cycle_edges(c)
        assert min(weight(ce, w)-w[e] for e in ce) >= 1
        for e in ce:
            loads[e] += 1
    for mp in mapping:
        for c in fractional:
            ce = cycle_edges([mp[v] for v in c])
            assert min(weight(ce, w)-w[e] for e in ce) >= 1
            for e in ce:
                loads[e] += F(1, 6)
    assert all(x == 1 for x in loads.values())
    return n, len(g.edges()), len(singles), len(packed)


def check_cone_atlas():
    """Audit original strengths and exact cycle/path correspondence on atlas."""
    count_graphs, count_cycles = 0, 0
    for H in nx.graph_atlas_g():
        N = H.number_of_nodes()
        if N < 2 or N > 6:
            continue
        degree_set = {H.degree(v) for v in H}
        if len(degree_set) != 1:
            continue
        r = next(iter(degree_set))
        if r < 1:
            continue
        G = H.copy()
        G.add_node(N)
        G.add_edges_from((N, v) for v in H)
        k = actual_strengths(G)
        assert all(x == r+1 for x in k.values())
        for c in all_simple_cycles(G):
            ce = cycle_edges(c)
            mass = F(len(c), r+1)
            for threshold in (F(1, 4), F(1), F(3, 2)):
                target = -(-threshold.numerator*(r+1)//threshold.denominator)
                assert (mass >= threshold) == (len(c) >= target)
            if N in c:
                j = c.index(N)
                rotated = c[j:]+c[:j]
                p = rotated[1:]
                assert path_edges(p) <= {edge(*e) for e in H.edges()}
                assert len(c) == len(path_edges(p))+2
            else:
                assert ce <= {edge(*e) for e in H.edges()}
            count_cycles += 1
        count_graphs += 1
    return count_graphs, count_cycles


def main():
    rng = Random(1842026)
    summaries = [check_clique_matching(rng) for _ in range(160)]
    perturbed = [check_clique_matching(rng, True) for _ in range(120)]
    artificial = [check_artificial(s) for s in (7, 9, 11, 15, 21)]
    dual_counts = exhaustive_artificial_cycle_check(7)
    dense_true = [check_dense_true_strength(t) for t in (2, 3, 5)]
    cone_atlas = check_cone_atlas()
    print('160 exact integral clique-matching lifts checked;',
          'max n =', max(x[0] for x in summaries),
          'max edges =', max(x[1] for x in summaries))
    print('120 arbitrary perturbations checked at c=1/4,1/2,9/10;',
          'max extra edges =', max(x[4] for x in perturbed),
          'instances discarding some base cycle =', sum(x[5] > x[4] for x in perturbed))
    print('artificial obstruction checked (n, m, exact deficit, true cycles):')
    for row in artificial:
        print(' ', row)
    print('all artificial s=7 cycle dual constraints at 1,1/2,1/10,1/40:', dual_counts)
    print('dense actual-strength examples (n, m, strict deficit, packed cycles):')
    for row in dense_true:
        print(' ', row)
    print('regular-cone atlas checks (graphs, simple cycles):', cone_atlas)
    print('All finite checks passed; the universal original-strength gap remains.')


if __name__ == '__main__':
    main()
