#!/usr/bin/env python3
"""Reproduce finite checks in ForestTransversal184Research.md.

Requires networkx and OR-Tools. The exhaustive checks are finite evidence;
the note supplies the separate mathematical arguments. No Spec file is read or
modified.  Runtime is a few seconds on a typical machine.
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import ceil, gcd
import networkx as nx
from ortools.sat.python import cp_model


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cyc_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c)
    return [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p)
    return [edge(u, v) for u, v in zip(p, p[1:])]


def graph_from_edges(n, es):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(es)
    assert g.number_of_edges() == len(es)
    return g


def check_partition(g, cycles):
    all_edges = [e for c in cycles for e in cyc_edges(c)]
    assert len(all_edges) == len(set(all_edges))
    assert set(all_edges) == {edge(u, v) for u, v in g.edges()}


def is_forest(n, edges):
    return nx.is_forest(graph_from_edges(n, edges))


def cycle_vertex_mask(c):
    return sum(1 << v for v in c)


def max_density(n, cycles):
    """Exhaust all S; return maximum numerator/denominator exactly."""
    masks = [cycle_vertex_mask(c) for c in cycles]
    best_num, best_den, best_S = 0, 1, 0
    for S in range(1, 1 << n):
        d = S.bit_count() - 1
        if d == 0:
            continue
        num = sum((m & S) == m for m in masks)
        if num * best_den > best_num * d:
            best_num, best_den, best_S = num, d, S
    return best_num, best_den, best_S


def reps_bruteforce(n, cycles, a):
    """Direct independent representatives; symmetric colors are pruned."""
    parent0 = tuple(range(n))

    def add_edge(par, u, v):
        p = list(par)
        def root(x):
            while p[x] != x:
                x = p[x]
            return x
        u, v = root(u), root(v)
        if u == v:
            return None
        p[u] = v
        # Canonicalize components, enabling cheap color-symmetry pruning.
        roots = [root(x) for x in range(n)]
        ren = {}
        return tuple(ren.setdefault(r, i) for i, r in enumerate(roots))

    bycycle = [cyc_edges(c) for c in cycles]
    def rec(i, pars, chosen):
        if i == len(cycles):
            return chosen
        seen = set()
        for color, par in enumerate(pars):
            if par in seen:
                continue
            seen.add(par)
            for u, v in bycycle[i]:
                nxt = add_edge(par, u, v)
                if nxt is not None:
                    pp = list(pars)
                    pp[color] = nxt
                    res = rec(i + 1, tuple(pp), chosen + [(u, v, color)])
                    if res is not None:
                        return res
        return None
    return rec(0, tuple(parent0 for _ in range(a)), [])



def rado_quantities(n, cycles):
    """Exact (1) and the graphic-rank expression in (4), by all subfamilies."""
    k = len(cycles)
    max_partial, forest_number = k, 0
    for bits in range(1 << k):
        chosen = [cycles[i] for i in range(k) if bits >> i & 1]
        used = [e for c in chosen for e in cyc_edges(c)]
        g = graph_from_edges(n, used)
        rank = n - nx.number_connected_components(g)
        max_partial = min(max_partial, k - len(chosen) + rank)
        if chosen:
            assert rank > 0
            forest_number = max(forest_number,
                                (len(chosen) + rank - 1) // rank)
    return max_partial, forest_number



def max_partial_reps_cpsat(n, cycles, a):
    """Independent CP-SAT maximum for a-union-of-forests representatives.

    Orient a forest away from roots: each indegree is at most one and the
    depth inequalities exclude directed cycles. Conversely these constraints
    exclude any undirected cycle (an acyclic orientation of one has a vertex
    with two incoming cycle edges). Edges belong to only one cycle here.
    """
    assert n >= 1 and a >= 1
    model = cp_model.CpModel()
    depth = [[model.new_int_var(0, n-1, f'd_{color}_{v}')
              for v in range(n)] for color in range(a)]
    incoming = [[[] for _ in range(n)] for _ in range(a)]
    all_vars, tagged = [], []
    for c in cycles:
        cycle_vars = []
        for u, v in cyc_edges(c):
            edge_vars = []
            for color in range(a):
                f = model.new_bool_var(f'f_{color}_{u}_{v}')
                b = model.new_bool_var(f'b_{color}_{u}_{v}')
                edge_vars.extend((f, b))
                tagged.extend(((f, (u, v), color), (b, (u, v), color)))
                incoming[color][v].append(f)
                incoming[color][u].append(b)
                model.add(depth[color][v] >= depth[color][u] + 1).only_enforce_if(f)
                model.add(depth[color][u] >= depth[color][v] + 1).only_enforce_if(b)
            model.add(sum(edge_vars) <= 1)
            cycle_vars.extend(edge_vars)
            all_vars.extend(edge_vars)
        model.add(sum(cycle_vars) <= 1)
    for row in incoming:
        for vs in row:
            model.add(sum(vs) <= 1)
    # The elementary rank bound speeds the optimizer; it is not the Rado test.
    model.add(sum(all_vars) <= a * (n-1))
    model.maximize(sum(all_vars))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 20
    status = solver.solve(model)
    assert status == cp_model.OPTIMAL, solver.status_name(status)
    chosen = [[] for _ in range(a)]
    for var, e, color in tagged:
        if solver.value(var):
            chosen[color].append(e)
    assert all(is_forest(n, es) for es in chosen)
    assert sum(map(len, chosen)) == int(round(solver.objective_value))
    return sum(map(len, chosen))

def max_partial_reps_bruteforce(n, cycles):
    """Independently maximize how many cycle labels get forest edges."""
    for size in range(len(cycles), -1, -1):
        for chosen in combinations(cycles, size):
            if reps_bruteforce(n, chosen, 1) is not None:
                return size
    raise AssertionError('the empty family is always feasible')


@lru_cache(None)
def vertex_set_partitions(n):
    """All set partitions as tuples of nonempty vertex bitmasks."""
    result = []
    def visit(v, blocks):
        if v == n:
            result.append(tuple(blocks))
            return
        bit = 1 << v
        for i in range(len(blocks)):
            blocks[i] |= bit
            visit(v + 1, blocks)
            blocks[i] ^= bit
        blocks.append(bit)
        visit(v + 1, blocks)
        blocks.pop()
    visit(0, [])
    return tuple(result)


def hypergraph_partition_deficit(n, cycles):
    """Exact (5), by all vertex partitions."""
    masks = [cycle_vertex_mask(c) for c in cycles]
    return max(sum(sum((m & B) == m for m in masks) - (B.bit_count() - 1)
                   for B in P) for P in vertex_set_partitions(n))

def enumerate_cycles(n, es):
    """Every undirected simple cycle once; each carries an edge bitmask."""
    adj = [[] for _ in range(n)]
    ix = {e: i for i, e in enumerate(es)}
    for u, v in es:
        adj[u].append(v)
        adj[v].append(u)
    out = []
    for start in range(n):
        def visit(path, seen):
            u = path[-1]
            for v in adj[u]:
                if v == start and len(path) >= 3 and path[1] < path[-1]:
                    c = tuple(path)
                    em = sum(1 << ix[e] for e in cyc_edges(c))
                    out.append((em, c))
                elif v > start and not (seen >> v) & 1:
                    visit(path + [v], seen | (1 << v))
        visit([start], 1 << start)
    return sorted(out)


def cycle_partitions(es, cycles):
    m = len(es)
    inc = [[] for _ in es]
    for em, c in cycles:
        for i in range(m):
            if (em >> i) & 1:
                inc[i].append((em, c))
    def walk(left, chosen):
        if not left:
            yield chosen
            return
        i = (left & -left).bit_length() - 1
        for em, c in inc[i]:
            if em & left == em:
                yield from walk(left ^ em, chosen + [c])
    yield from walk((1 << m) - 1, [])


def tree_masks(n, es):
    for indices in combinations(range(len(es)), n - 1):
        sub = [es[i] for i in indices]
        if is_forest(n, sub):
            yield sum(1 << i for i in indices)


def interval_on_cycle(c, es_index, tree_mask):
    flags = [bool(tree_mask & (1 << es_index[e])) for e in cyc_edges(c)]
    # A tree never contains a whole cycle. A nonempty single circular run is
    # precisely a connected, nonempty intersection with the tree.
    return any(flags) and sum(flags[i] and not flags[i - 1]
                              for i in range(len(flags))) == 1


def fixed_tree_cycle_cover(n, es, cycles, T):
    """Exact cover by cycles with nonempty connected T-intersection."""
    index = {e: i for i, e in enumerate(es)}
    inc = [[] for _ in es]
    for em, c in cycles:
        if interval_on_cycle(c, index, T):
            for i in range(len(es)):
                if (em >> i) & 1:
                    inc[i].append(em)
    @lru_cache(None)
    def rec(rem):
        if not rem:
            return True
        choices = None
        for i in range(len(es)):
            if (rem >> i) & 1:
                here = [x for x in inc[i] if x & rem == x]
                if not here:
                    return False
                if choices is None or len(here) < len(choices):
                    choices = here
        return any(rec(rem ^ x) for x in choices)
    return rec((1 << len(es)) - 1)


def fixed_tree_path_cover(n, es, T):
    """Independently enumerate H-paths and exact edge-disjoint T-routes."""
    m = len(es)
    H = ((1 << m) - 1) ^ T
    tree_es = [es[i] for i in range(m) if (T >> i) & 1]
    tree = graph_from_edges(n, tree_es)
    index = {e: i for i, e in enumerate(es)}
    hadj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(es):
        if (H >> i) & 1:
            hadj[u].append((v, i))
            hadj[v].append((u, i))
    inc = [[] for _ in es]
    for s in range(n):
        def visit(u, used_v, mask):
            if u > s:
                q = nx.shortest_path(tree, s, u)
                qm = sum(1 << index[e] for e in path_edges(q))
                for i in range(m):
                    if (mask >> i) & 1:
                        inc[i].append((mask, qm))
            for v, i in hadj[u]:
                if not (used_v >> v) & 1:
                    visit(v, used_v | (1 << v), mask | (1 << i))
        visit(s, 1 << s, 0)
    @lru_cache(None)
    def rec(hr, tr):
        if not hr:
            return tr == 0
        options = None
        for i in range(m):
            if (hr >> i) & 1:
                here = [(h, t) for h, t in inc[i]
                        if h & hr == h and t & tr == t]
                if not here:
                    return False
                if options is None or len(here) < len(options):
                    options = here
        return any(rec(hr ^ h, tr ^ t) for h, t in options)
    return rec(H, T)


def atlas_checks():
    atlas = nx.graph_atlas_g()
    evens = [g for g in atlas if 1 <= len(g) <= 6
             and all(d % 2 == 0 for _, d in g.degree())]
    partitions = 0
    for g in evens:
        n = len(g)
        es = sorted(edge(u, v) for u, v in g.edges())
        cs = enumerate_cycles(n, es)
        for P in cycle_partitions(es, cs):
            partitions += 1
            a_num, a_den, _ = max_density(n, P)
            nu, a_graphic_rank = rado_quantities(n, P)
            assert nu == max_partial_reps_bruteforce(n, P)
            assert len(P) - nu == hypergraph_partition_deficit(n, P)
            assert a_graphic_rank == (a_num + a_den - 1) // a_den
            for a in (1, 2):
                criterion = a_num <= a * a_den
                got = reps_bruteforce(n, P, a)
                assert (got is not None) == criterion
    assert len(evens) == 30 and partitions == 152
    connected = [g for g in evens if len(g) >= 2 and nx.is_connected(g)]
    assert len(connected) == 14
    totals = Counter()
    for g in connected:
        n = len(g)
        es = sorted(edge(u, v) for u, v in g.edges())
        cs = enumerate_cycles(n, es)
        for T in tree_masks(n, es):
            c = fixed_tree_cycle_cover(n, es, cs, T)
            p = fixed_tree_path_cover(n, es, T)
            assert c == p
            totals[n, c] += 1
    assert all(totals[n, False] == 0 for n in range(2, 6))
    assert totals[6, False] == 8 and sum(totals.values()) == 982
    print('Atlas: even unlabeled graphs <=6:', len(evens),
          '; cycle partitions checked:', partitions)
    print('Atlas: connected spanning trees, (n, routable)->count:',
          dict(sorted(totals.items())))


def complete_odd_hamilton_cycles(q):
    """Walecki cycles of K_q, q odd, vertices infinity=q-1 and Z_(q-1)."""
    assert q >= 3 and q % 2
    r = (q - 1) // 2
    mod = q - 1
    out = []
    for t in range(r):
        path = [q - 1, t]
        for j in range(1, r):
            path.extend(((t - j) % mod, (t + j) % mod))
        path.append((t - r) % mod)
        assert len(path) == q
        out.append(path)
    return out


def fano_checks():
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
             (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    bad = lines + [(0, 7, 8)]
    es = [e for c in bad for e in cyc_edges(c)]
    g = graph_from_edges(9, es)
    assert nx.is_connected(g) and all(d % 2 == 0 for _, d in g.degree())
    assert len(bad) == 8 == len(g) - 1
    num, den, S = max_density(9, bad)
    assert (num, den, S) == (7, 6, (1 << 7) - 1)
    assert reps_bruteforce(9, bad, 1) is None
    assert reps_bruteforce(9, bad, 2) is not None
    # Check the full partial-transversal min-max formula, not just feasibility.
    rado_min = len(bad)
    for bits in range(1 << len(bad)):
        selected = [bad[i] for i in range(len(bad)) if bits >> i & 1]
        U = {e for c in selected for e in cyc_edges(c)}
        rank = 9 - nx.number_connected_components(graph_from_edges(9, sorted(U)))
        rado_min = min(rado_min, len(bad) - len(selected) + rank)
    assert rado_min == 7
    assert rado_quantities(9, bad) == (7, 2)
    assert max_partial_reps_bruteforce(9, bad) == 7
    assert hypergraph_partition_deficit(9, bad) == 1
    assert reps_bruteforce(9, bad[:-2] + [bad[-1]], 1) is not None
    good = complete_odd_hamilton_cycles(7) + [[0, 7, 8]]
    check_partition(g, good)
    star = []
    for c in good:
        e = next(e for e in cyc_edges(c) if 0 in e)
        star.append(e)
    assert len(star) == 4 and is_forest(9, star)
    print('Fano plus petal: 8 cycles on 9 vertices, density 7/6; '
          'alternative 4-cycle star-transversal partition verified')


def affine_sts(d):
    q = 3 ** d
    def add3(x, y):
        z, place = 0, 1
        for _ in range(d):
            z += ((x % 3 + y % 3) % 3) * place
            x //= 3
            y //= 3
            place *= 3
        return z
    def neg3(x):
        z, place = 0, 1
        for _ in range(d):
            z += ((-x % 3) % 3) * place
            x //= 3
            place *= 3
        return z
    lines = set()
    for x in range(q):
        for y in range(x + 1, q):
            z = neg3(add3(x, y))
            assert len({x, y, z}) == 3
            lines.add(tuple(sorted((x, y, z))))
    assert len(lines) == q * (q - 1) // 6
    return q, sorted(lines)


def affine_checks():
    for d in (2, 3, 4):
        q, lines = affine_sts(d)
        t = len(lines) - (q - 1)
        assert t >= 0
        n = q + 2 * t
        petals = [[0, q + 2 * i, q + 2 * i + 1] for i in range(t)]
        P = lines + petals
        es = [e for c in P for e in cyc_edges(c)]
        g = graph_from_edges(n, es)
        assert len(P) == n - 1 and nx.is_connected(g)
        assert all(deg % 2 == 0 for _, deg in g.degree())
        Q = complete_odd_hamilton_cycles(q) + petals
        check_partition(g, Q)
        star = [next(e for e in cyc_edges(c) if 0 in e) for c in Q]
        assert len(star) == len(Q) and len(set(star)) == len(star)
        assert is_forest(n, star)
        if d == 2:
            num, den, S = max_density(n, P)
            assert num * 2 == den * 3
            assert (S & ((1 << q) - 1)) == (1 << q) - 1
            # The 9-vertex core has nontrivial deficit 4, and needs two
            # forests.  CP-SAT independently finds representative forests.
            assert rado_quantities(q, lines) == (8, 2)
            assert hypergraph_partition_deficit(q, lines) == 4
            assert max_partial_reps_cpsat(q, lines, 1) == 8
            assert max_partial_reps_cpsat(q, lines, 2) == len(lines) == 12
        print('Affine q,n,initial cycles,minimum forest count by formula,'
              'alternative cycles:', q, n, len(P), ceil(q / 6), len(Q))


def theta_checks():
    for r in (2, 3, 5, 12):
        x, y, a, b = 0, 1, 2, 3
        n = 4 * r - 2
        long = [(4 + 2 * j, 5 + 2 * j) for j in range(2 * r - 3)]
        es = [edge(x, y), edge(x, a), edge(a, y), edge(x, b), edge(b, y)]
        for c, d in long:
            es.extend([edge(x, c), edge(c, d), edge(d, y)])
        g = graph_from_edges(n, es)
        assert nx.is_connected(g) and all(d % 2 == 0 for _, d in g.degree())
        badT = [edge(x, y), edge(a, y), edge(x, b)]
        for c, d in long:
            badT.extend([edge(x, c), edge(y, d)])
        badtree = graph_from_edges(n, badT)
        assert nx.is_tree(badtree) and all(d % 2 for _, d in badtree.degree())
        H = set(es) - set(badT)
        assert len(H) == n // 2
        assert all(d == 1 for _, d in graph_from_edges(n, sorted(H)).degree())
        routes = [nx.shortest_path(badtree, u, v) for u, v in H]
        assert sum(edge(x, y) in path_edges(Q) for Q in routes) == 2 * r - 1
        # Adaptive good tree: all branch first edges missing.
        missing = [edge(x, a), edge(x, b)] + [edge(x, c) for c, _ in long]
        goodT = sorted(set(es) - set(missing))
        goodtree = graph_from_edges(n, goodT)
        assert nx.is_tree(goodtree)
        leaves = [a, b] + [c for c, _ in long]
        paths = [[leaves[i], x, leaves[i + 1]]
                 for i in range(0, len(leaves) - 1, 2)]
        paths.append([x, leaves[-1]])
        assert len(paths) == r
        used = []
        cycles = []
        for p in paths:
            q = nx.shortest_path(goodtree, p[0], p[-1])
            used.extend(path_edges(q))
            cycles.append(p + list(reversed(q))[1:-1])
        assert len(used) == len(set(used)) == n - 1
        check_partition(g, cycles)
        chosen = [next(e for e in cyc_edges(c) if x in e) for c in cycles]
        assert is_forest(n, chosen)
    print('Theta family: all-odd bad trees, congestion n/2, and good star-'
          'transversal partitions verified for r=2,3,5,12')


def model_prescribed_cycles_tree(n, cycles):
    """CP-SAT: spanning tree whose intersection with each cycle is one run."""
    E = sorted({e for c in cycles for e in cyc_edges(c)})
    M = cp_model.CpModel()
    X = {e: M.new_bool_var(f'e_{e[0]}_{e[1]}') for e in E}
    arcs = {}
    for u, v in E:
        a = M.new_bool_var(f'a_{u}_{v}')
        b = M.new_bool_var(f'a_{v}_{u}')
        M.add(a + b == X[u, v])
        arcs[u, v], arcs[v, u] = a, b
    dep = [M.new_int_var(0, n - 1, f'd_{v}') for v in range(n)]
    M.add(dep[0] == 0)
    for v in range(n):
        M.add(sum(b for (u, w), b in arcs.items() if w == v) == int(v != 0))
    for (u, v), b in arcs.items():
        M.add(dep[v] == dep[u] + 1).only_enforce_if(b)
    for i, c in enumerate(cycles):
        xs = [X[e] for e in cyc_edges(c)]
        starts = []
        for j, z in enumerate(xs):
            prev = xs[j - 1]
            b = M.new_bool_var(f's_{i}_{j}')
            M.add(b >= z - prev)
            M.add(b <= z)
            M.add(b + prev <= 1)
            starts.append(b)
        M.add(sum(starts) == 1)
    so = cp_model.CpSolver()
    so.parameters.num_search_workers = 1
    so.parameters.max_time_in_seconds = 20
    status = so.solve(M)
    return so.status_name(status)


def preservation_check():
    P = [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5],
         [1, 4, 6], [2, 3, 6], [0, 7, 1, 8, 2, 9]]
    G = graph_from_edges(10, [e for c in P for e in cyc_edges(c)])
    F = [edge(*e) for e in [(0, 1), (0, 3), (5, 6), (3, 5),
                            (1, 4), (2, 3), (0, 7)]]
    assert is_forest(10, F)
    assert all(len(set(cyc_edges(c)) & set(F)) == 1 for c in P)
    assert model_prescribed_cycles_tree(10, P) == 'INFEASIBLE'
    Q = [[0, 1, 3, 2, 6], [0, 2, 1, 6, 4, 3, 5],
         [0, 3, 6, 5, 1, 4], [0, 7, 1, 8, 2, 9]]
    T = [edge(*e) for e in [(0, 2), (1, 3), (1, 4), (1, 5), (1, 7),
                            (1, 8), (2, 8), (2, 9), (5, 6)]]
    check_partition(G, Q)
    assert nx.is_tree(graph_from_edges(10, T))
    es = sorted(edge(u, v) for u, v in G.edges())
    Tmask = sum(1 << i for i, e in enumerate(es) if e in T)
    index = {e: i for i, e in enumerate(es)}
    assert all(interval_on_cycle(c, index, Tmask) for c in Q)
    print('Tight-core example: 7 original cycles have a forest transversal; '
          'no preserving spanning tree (CP-SAT); 4-cycle switch succeeds')


def prism_hamilton_partition(p, A, B, G):
    """Lift a Walecki Hamilton-path partition of K_(2p) to the prism."""
    q = 2 * p + 1
    lifted = []
    for c in complete_odd_hamilton_cycles(q):
        assert c[0] == 2 * p  # delete this vertex
        path = c[1:]
        assert set(path) == set(range(2 * p))
        lifted.append([A[i] for i in path] + [B[i] for i in reversed(path)])
    assert len(lifted) == p
    check_partition(G, lifted)
    star = [next(e for e in cyc_edges(c) if A[0] in e) for c in lifted]
    assert len(set(star)) == p and is_forest(len(G), star)
    return lifted


def frozen_oracle(paths, tree, H, max_seconds=20):
    """Maximize retained H-edges among all disjoint original-path fragments."""
    M = cp_model.CpModel()
    all_h = {e: [] for e in H}
    all_t = {edge(u, v): [] for u, v in tree.edges()}
    objective = []
    for i, P in enumerate(paths):
        for a in range(len(P) - 1):
            for b in range(a + 1, len(P)):
                R = P[a:b + 1]
                Q = nx.shortest_path(tree, R[0], R[-1])
                h_edges, t_edges = path_edges(R), path_edges(Q)
                var = M.new_bool_var(f'f_{i}_{a}_{b}')
                objective.append(len(h_edges) * var)
                for e in h_edges:
                    all_h[e].append(var)
                for e in t_edges:
                    all_t[e].append(var)
    for vs in list(all_h.values()) + list(all_t.values()):
        M.add(sum(vs) <= 1)
    M.maximize(sum(objective))
    so = cp_model.CpSolver()
    so.parameters.num_search_workers = 1
    so.parameters.max_time_in_seconds = max_seconds
    st = so.solve(M)
    assert st == cp_model.OPTIMAL, so.status_name(st)
    return int(round(so.objective_value))


def check_switched_paths(tree, H, paths):
    h = [e for P in paths for e in path_edges(P)]
    assert len(h) == len(set(h)) and set(h) == H
    ends = [x for P in paths for x in (P[0], P[-1])]
    assert len(ends) == len(set(ends))
    used = []
    for P in paths:
        Q = nx.shortest_path(tree, P[0], P[-1])
        used.extend(path_edges(Q))
        assert set(P[1:-1]).isdisjoint(Q[1:-1])
    assert len(used) == len(set(used)) == tree.number_of_edges()



def cycle_from_2regular(edges):
    """Return the unique cycle of a connected 2-regular simple graph."""
    assert len(edges) == len(set(edges))
    g = nx.Graph()
    g.add_edges_from(edges)
    assert nx.is_connected(g) and all(d == 2 for _, d in g.degree())
    start = min(g)
    c = [start]
    prev, curr = None, start
    while True:
        candidates = [v for v in g.neighbors(curr) if v != prev]
        nxt = min(candidates)
        if nxt == start:
            break
        assert nxt not in c
        c.append(nxt)
        prev, curr = curr, nxt
    assert len(c) == g.number_of_nodes() == len(edges)
    assert set(cyc_edges(c)) == set(edges)
    return c


def round_robin_factors(vertices):
    """1-factorization of K_(2p), with vertices[0] as infinity."""
    center, leaves = vertices[0], vertices[1:]
    q = len(leaves)
    assert q >= 3 and q % 2 == 1
    p = (q + 1) // 2
    factors = []
    for t in range(q):
        matching = [edge(center, leaves[t])]
        matching.extend(edge(leaves[(t+i) % q], leaves[(t-i) % q])
                        for i in range(1, p))
        assert len(matching) == p
        assert len({v for e in matching for v in e}) == 2*p
        factors.append(matching)
    all_edges = [e for f in factors for e in f]
    assert len(all_edges) == len(set(all_edges))
    assert set(all_edges) == {edge(u, v) for u, v in combinations(vertices, 2)}
    # This is the property used to prove all even cocktail-party graphs
    # Hamilton-decomposable, without relying on a library decomposition.
    for t in range(q):
        c = cycle_from_2regular(factors[t] + factors[(t+1) % q])
        assert len(c) == 2*p
    return factors


def prism_tree_repacking(p, A, B, G, tree, H):
    """Give a good cycle partition for the original bistar for every p."""
    q = 2*p - 1
    fa, fb = round_robin_factors(A), round_robin_factors(B)
    cycles = []
    for factors, removed in ((fa, 0), (fb, 1)):
        for j in range(1, p):
            i, k = (removed + 2*j - 1) % q, (removed + 2*j) % q
            cycles.append(cycle_from_2regular(factors[i] + factors[k]))
    rungs = [edge(A[i], B[i]) for i in range(2*p)]
    cycles.append(cycle_from_2regular(fa[0] + fb[1] + rungs))
    assert len(cycles) == q
    check_partition(G, cycles)
    tes = {edge(u, v) for u, v in tree.edges()}
    paths = []
    for c in cycles:
        ce = cyc_edges(c)
        first = next(i for i in range(len(c))
                     if ce[i] not in tes and ce[i-1] in tes)
        path = [c[first]]
        i = first
        while ce[i] not in tes:
            path.append(c[(i+1) % len(c)])
            i = (i+1) % len(c)
        assert all(ce[(i+j) % len(c)] in tes
                   for j in range(len(c) - len(path) + 1))
        paths.append(path)
    assert sorted(len(path_edges(P)) for P in paths) == (
        [q - 1] * (q - 1) + [2*q - 1])
    check_switched_paths(tree, H, paths)
    # The endpoint matching has one cross pair and all remaining pairs
    # entirely within the A or B leaves.
    kinds = Counter((P[0] in A) + (P[-1] in A) for P in paths)
    assert kinds == Counter({0: p-1, 1: 1, 2: p-1})
    expected = {frozenset((A[1], B[2]))}  # cross pair a_0, b_1
    for j in range(1, p):
        expected.add(frozenset((A[1 + (2*j - 1) % q],
                                A[1 + (2*j) % q])))
        expected.add(frozenset((B[1 + (2*j) % q],
                                B[1 + (2*j + 1) % q])))
    assert {frozenset((P[0], P[-1])) for P in paths} == expected
    return cycles

def frozen_path_check(p):
    q, n = 2 * p - 1, 4 * p
    A = list(range(2 * p))
    B = list(range(2 * p, 4 * p))
    ac, bc = A[0], B[0]
    aa, bb = A[1:], B[1:]
    E = ([edge(u, v) for u, v in combinations(A, 2)] +
         [edge(u, v) for u, v in combinations(B, 2)] +
         [edge(A[i], B[i]) for i in range(2 * p)])
    G = graph_from_edges(n, E)
    assert nx.is_connected(G) and all(d == 2 * p for _, d in G.degree())
    T = ([edge(ac, x) for x in aa] + [edge(bc, x) for x in bb] +
         [edge(ac, bc)])
    tree = graph_from_edges(n, T)
    assert nx.is_tree(tree)
    H = set(E) - set(T)
    HG = graph_from_edges(n, sorted(H))
    assert HG.degree(ac) == HG.degree(bc) == 0
    assert all(HG.degree(x) == q for x in aa + bb)
    w = [0]
    for j in range(1, p):
        w.append(w[-1] + (j if j % 2 else -j))
    assert len({x % q for x in w}) == p
    z = w[-1] % q
    assert gcd(z, q) == 1
    As = [[aa[(t + u) % q] for u in w] for t in range(q)]
    Bs = [[bb[(t + u) % q] for u in w] for t in range(q)]
    paths = [As[t] + Bs[(t + z) % q] for t in range(q)]
    for i, j in combinations(range(q), 2):
        assert set(As[i]) & set(As[j])
        assert set(Bs[(i + z) % q]) & set(Bs[(j + z) % q])
    allH = [e for P in paths for e in path_edges(P)]
    assert len(allH) == len(set(allH)) == q*q and set(allH) == H
    assert len({v for P in paths for v in (P[0], P[-1])}) == 2*q
    assert all(len(path_edges(P)) == q for P in paths)
    assert all(edge(ac, bc) in path_edges(nx.shortest_path(tree, P[0], P[-1]))
               for P in paths)
    # Explicit attainment: one whole path and maximum matchings of side paths
    # after its two leaf endpoints are removed from their q-cycles.
    fragments = [paths[0]]
    for i in range(p - 1):
        fragments.append(As[((2*i + 1) * z) % q])
        j = ((2 + 2*i + 1) * z) % q  # B cycle starts at removed endpoint 2z
        fragments.append(Bs[j])
    usedH = [e for P in fragments for e in path_edges(P)]
    assert len(usedH) == len(set(usedH))
    usedT = []
    for P in fragments:
        Q = nx.shortest_path(tree, P[0], P[-1])
        usedT.extend(path_edges(Q))
        assert set(P[1:-1]).isdisjoint(Q[1:-1])
    assert len(usedT) == len(set(usedT)) == len(T)
    assert set(usedT) == set(T)
    deleted = len(H) - len(usedH)
    assert deleted == 2*p*(p-1)
    assert len(usedH) == q + 2*(p-1)**2
    if p <= 4:
        assert frozen_oracle(paths, tree, H) == len(usedH)
    # These finite certificates are global path switches, not a general theorem.
    switched = {
        2: [[1, 2], [3, 1, 5, 6, 7], [5, 7, 3, 2, 6]],
        3: [[1, 2], [3, 4], [5, 1, 3, 2, 4, 10, 7, 9, 8, 11],
            [7, 8, 2, 5, 11, 9, 10], [8, 10, 11, 7, 1, 4, 5, 3, 9]],
    }
    if p in switched:
        check_switched_paths(tree, H, switched[p])
    repacked = prism_tree_repacking(p, A, B, G, tree, H)
    assert len(repacked) == q
    alt = prism_hamilton_partition(p, A, B, G)
    assert len(alt) == p
    return n, q, deleted, len(repacked), len(alt)


def frozen_checks():
    ans = [frozen_path_check(p) for p in (2, 3, 4, 6, 10, 16)]
    print('Frozen all-odd path family (n, paths, forced deletions, '
          'same-tree repacking cycles, optimal star-transversal cycles):', ans)


def main():
    atlas_checks()
    fano_checks()
    affine_checks()
    theta_checks()
    preservation_check()
    frozen_checks()
    print('All checks passed.')


if __name__ == '__main__':
    main()
