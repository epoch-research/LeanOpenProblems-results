#!/usr/bin/env python3
"""Exact finite checks for PathInterlacing184Research.md.

The infinite claims are proved in the note, not by these finite computations.
All constructed paths/cycles are checked edge by edge.  Exact set partition,
forest-certificate feasibility, frozen-factor recoloring and fixed-support
rounding are checked with OR-Tools CP-SAT.  The script also imports the local
GlobalExchange184Verify and TwoFactor184Verify construction data.

Run: python3 Submission/PathInterlacing184Verify.py
Use --full for an exhaustive ten-vertex search and larger overlay instances.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, permutations
from math import gcd
from fractions import Fraction
from random import Random
import argparse

from ortools.sat.python import cp_model
import GlobalExchange184Verify as exchange
import TwoFactor184Verify as twofactor


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p), p
    out = {edge(a, b) for a, b in zip(p, p[1:])}
    assert len(out) == len(p) - 1
    return out


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    out = {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
    assert len(out) == len(c)
    return out


def check_partition(ground, paths=(), cycles=(), singles=()):
    counts = Counter(e for p in paths for e in path_edges(p))
    counts.update(e for c in cycles for e in cycle_edges(c))
    counts.update(edge(*e) for e in singles)
    assert counts == {e: 1 for e in ground}, (len(counts), len(ground),
          [(e, counts[e]) for e in counts if counts[e] != 1][:5],
          list(set(ground) ^ set(counts))[:5])


def degrees(edges):
    return Counter(v for e in edges for v in e)


def split_even_cycles(edges):
    """Elementary extraction: every input degree is even, including zero."""
    remaining = set(edges)
    assert all(x % 2 == 0 for x in degrees(remaining).values())
    adj = defaultdict(set)
    for a, b in remaining:
        adj[a].add(b)
        adj[b].add(a)
    result = []
    while remaining:
        v = min(v for v in adj if adj[v])
        seq, where = [v], {v: 0}
        prev = None
        while True:
            choices = adj[v] - ({prev} if prev is not None else set())
            assert choices, (v, prev, adj[v])
            w = min(choices)
            if w in where:
                c = seq[where[w]:]
                assert len(c) >= 3
                break
            prev, v = v, w
            where[v] = len(seq)
            seq.append(v)
        ce = cycle_edges(c)
        assert ce <= remaining
        remaining.difference_update(ce)
        for a, b in ce:
            adj[a].remove(b)
            adj[b].remove(a)
        result.append(tuple(c))
    check_partition(edges, cycles=result)
    assert 3 * len(result) <= len(edges)
    return result


def is_prime(n):
    return n >= 2 and all(n % i for i in range(2, int(n ** 0.5) + 1))


def bip_edges(left, right, offsets):
    m = len(left)
    assert m == len(right) and set(left).isdisjoint(right)
    return {edge(left[x], right[(x + s) % m])
            for s in offsets for x in range(m)}


def bip_hamilton(left, right, a, b):
    """M_a union M_b: a Hamilton cycle if gcd(m,b-a)=1."""
    m = len(left)
    assert m == len(right) and m >= 2 and gcd(m, b - a) == 1
    c, x = [], 0
    for _ in range(m):
        c += [left[x], right[(x + a) % m]]
        x = (x + a - b) % m
    assert x == 0 and len(set(c)) == 2 * m
    assert cycle_edges(c) == bip_edges(left, right, (a, b))
    return tuple(c)


def full_progression(left, right, start, step, t):
    m = len(left)
    assert 0 <= t <= m and gcd(m, step) == 1
    offsets = [(start + j * step) % m for j in range(t)]
    assert len(set(offsets)) == t
    cycles = [bip_hamilton(left, right, offsets[j], offsets[j + 1])
              for j in range(0, t - 1, 2)]
    singles = list(bip_edges(left, right, offsets[-1:])) if t % 2 else []
    ground = bip_edges(left, right, offsets)
    check_partition(ground, cycles=cycles, singles=singles)
    assert len(cycles) + len(singles) == t // 2 + (m if t % 2 else 0)
    return cycles, singles


def punctured_progression(left, right, start, step, t, removed=0):
    """Two reserved matchings close all other punctured Hamilton paths.

    Every chosen connector's middle vertex is *on* its path.  Splitting at
    that vertex produces two genuine simple cycles; it is never assumed that
    a walk with a repeated vertex is one cycle.
    """
    m = len(left)
    assert m == len(right) and 0 <= removed < m and 0 <= t <= m
    assert gcd(m, step) == 1 and set(left).isdisjoint(right)
    offs = [(start + j * step) % m for j in range(t)]
    assert len(set(offs)) == t
    whole = bip_edges(left, right, offs)
    punctured = {e for e in whole if left[removed] not in e}
    if t < 2:
        out = ([], sorted(punctured))
        check_partition(punctured, cycles=out[0], singles=out[1])
        return out
    reserve = {e for e in bip_edges(left, right, offs[:2])
               if left[removed] not in e}
    used = set()
    cycles = []
    for j in range(2, t - 1, 2):
        a, b = offs[j:j+2]
        c = list(bip_hamilton(left, right, a, b))
        r = c.index(left[removed])
        p = c[r+1:] + c[:r]
        left_end = right[(removed + a) % m]
        right_end = right[(removed + b) % m]
        assert {p[0], p[-1]} == {left_end, right_end}
        if p[0] != left_end:
            p.reverse()
        w = left[(removed + a - offs[0]) % m]
        assert w != left[removed] and w in p[1:-1]
        e1, e2 = edge(left_end, w), edge(right_end, w)
        assert e1 in reserve and e2 in reserve and e1 != e2
        assert not ({e1, e2} & used)
        used.update((e1, e2))
        i = p.index(w)
        c1, c2 = tuple(p[:i+1]), tuple(p[i:])
        assert len(c1) >= 4 and len(c2) >= 4
        assert cycle_edges(c1) | cycle_edges(c2) == path_edges(p) | {e1, e2}
        assert not (cycle_edges(c1) & cycle_edges(c2))
        cycles.extend((c1, c2))
    singles = set(reserve) - used
    if t % 2:
        singles |= {e for e in bip_edges(left, right, offs[-1:])
                    if left[removed] not in e}
    check_partition(punctured, cycles=cycles, singles=singles)
    bound = (2 + (t % 2)) * (m - 1)
    assert len(cycles) + len(singles) <= bound <= 3 * (m - 1)
    return cycles, sorted(singles)


def check_punctured_progressions(full=False):
    cases = 0
    limit = 19 if full else 13
    for m in range(2, limit + 1):
        left, right = list(range(m)), list(range(m, 2*m))
        for g in range(1, m):
            if gcd(g, m) != 1:
                continue
            # Translation and deletion are both exercised, not just offset 0.
            for a in range(m if m <= 7 else 2):
                for removed in range(m if m <= 7 else 2):
                    for t in range(m + 1):
                        cs, ss = punctured_progression(left, right, a, g, t, removed)
                        offs = [(a + j*g) % m for j in range(t)]
                        all_edges = bip_edges(left, right, offs)
                        at_v = sorted(e for e in all_edges if left[removed] in e)
                        # Test extreme and alternating subsets of the kept star.
                        for present in ([], at_v, at_v[::2], at_v[1::2]):
                            graph = {e for e in all_edges if left[removed] not in e} | set(present)
                            check_partition(graph, cycles=cs, singles=ss + present)
                            assert len(cs) + len(ss) + len(present) <= 4*m
                        cases += 1
    print(f'Punctured cyclic progressions: {cases} cases, including composite '
          f'moduli and retained/deleted incident-edge subsets.')



def sparse_common_neighbor_close(paths, reserve):
    """Greedily route through a sparse reserve; intersections are allowed."""
    reserve = {edge(*e) for e in reserve}
    load = Counter(v for p in paths for v in (p[0], p[-1]))
    adj = defaultdict(set)
    for u, v in reserve:
        adj[u].add(v)
        adj[v].add(u)
    endpoint_set = set(load)
    assert all(len((adj[p[0]] & adj[p[-1]]) - endpoint_set) >=
               load[p[0]] + load[p[-1]] - 1 for p in paths)
    used, cycles = set(), []
    inside = 0
    for p in paths:
        a, b = p[0], p[-1]
        choices = sorted(w for w in (adj[a] & adj[b]) - endpoint_set
                         if edge(a, w) not in used and edge(b, w) not in used)
        assert choices
        w = choices[0]
        used.update((edge(a, w), edge(b, w)))
        if w in p:
            inside += 1
            j = p.index(w)
            c1, c2 = tuple(p[:j+1]), tuple(p[j:])
            assert len(c1) >= 3 and len(c2) >= 3
            cycles += [c1, c2]
        else:
            cycles.append(tuple(p) + (w,))
    ground = set(reserve)
    for p in paths:
        es = path_edges(p)
        assert not (es & ground)
        ground |= es
    singles = sorted(reserve - used)
    check_partition(ground, cycles=cycles, singles=singles)
    assert len(cycles) + len(singles) <= len(reserve)
    return cycles, singles, inside


def check_sparse_common_neighbor():
    p = (0, 1, 2, 3, 4)
    reserve = {edge(0, 2), edge(2, 4)}
    cs, ss, inside = sparse_common_neighbor_close([p], reserve)
    assert len(cs) == 2 and not ss and inside == 1
    rng = Random(184184)
    successes = interiors = 0
    for n in (5, 7, 9, 11, 13):
        all_edges = set(combinations(range(n), 2))
        for _ in range(300):
            paths, occupied = [], set()
            for __ in range(n//2):
                p = tuple(rng.sample(range(n), rng.randint(2, n)))
                es = path_edges(p)
                if not (es & occupied):
                    occupied |= es
                    paths.append(p)
            reserve = all_edges - occupied
            load = Counter(v for p in paths for v in (p[0], p[-1]))
            adj = defaultdict(set)
            for a, b in reserve:
                adj[a].add(b); adj[b].add(a)
            if not all(len((adj[p[0]] & adj[p[-1]]) - set(load)) >=
                       load[p[0]] + load[p[-1]] - 1 for p in paths):
                continue
            cs, ss, inside = sparse_common_neighbor_close(paths, reserve)
            assert all(d % 2 == 0 for d in degrees(ss).values())
            extra = split_even_cycles(ss)
            check_partition(all_edges, cycles=cs+extra)
            assert len(cs) + len(extra) <= 2*len(paths) + (len(reserve)-2*len(paths))//3
            successes += 1
            interiors += inside
    assert successes and interiors
    print(f'Sparse common-neighbor routing: {successes} random even instances, '
          f'{interiors} closures use an internal path vertex.')

    # Without excluding other endpoints as candidate centers the naive local
    # threshold is false, even with load 1 and all degrees of the union even.
    badpaths = [(0, 8, 2), (1, 9, 3)]
    S = {edge(0,1), edge(1,2), edge(2,3), edge(3,0),
         edge(0,4), edge(1,5), edge(2,6), edge(3,7),
         edge(4,5), edge(6,7)}
    badground = S | set().union(*(path_edges(p) for p in badpaths))
    assert all(d % 2 == 0 for d in degrees(badground).values())
    adj = defaultdict(set)
    for a, b in S:
        adj[a].add(b); adj[b].add(a)
    candidates = [sorted(adj[p[0]] & adj[p[-1]]) for p in badpaths]
    assert candidates == [[1, 3], [0, 2]]
    model = cp_model.CpModel()
    x = {(i,w):model.new_bool_var(f'route_{i}_{w}')
         for i, choices in enumerate(candidates) for w in choices}
    for i, choices in enumerate(candidates):
        model.add_exactly_one(x[i,w] for w in choices)
    for e in S:
        model.add(sum(x[i,w] for i, choices in enumerate(candidates) for w in choices
                      if e in {edge(badpaths[i][0],w), edge(badpaths[i][-1],w)}) <= 1)
    solver = cp_solver()
    status = solver.solve(model)
    assert status == cp_model.INFEASIBLE, solver.status_name(status)
    print('CP-SAT: endpoint-center shortcut without the exclusion is FALSE '
          'on an even 10-vertex load-1 graph.')


def paired_cycle(p, q):
    assert p[0] == q[0] and p[-1] == q[-1]
    assert set(p[1:-1]).isdisjoint(q[1:-1])
    c = tuple(p) + tuple(reversed(q[1:-1]))
    assert cycle_edges(c) == path_edges(p) | path_edges(q)
    return c


def interlaced_pair(p, q):
    """Return <=2 exact cycles for the extremal-intersection rule, or None."""
    p, q = tuple(p), tuple(q)
    if {p[0], p[-1]} != {q[0], q[-1]}:
        return None
    if q[0] != p[0]:
        q = q[::-1]
    assert q[0] == p[0] and q[-1] == p[-1]
    assert not (path_edges(p) & path_edges(q))
    common = set(p[1:-1]) & set(q[1:-1])
    if not common:
        return [paired_cycle(p, q)]
    lp = [v for v in p[1:-1] if v in common]
    lq = [v for v in q[1:-1] if v in common]
    if lp[-1] != lq[0]:
        if lq[-1] != lp[0]:
            return None
        p, q = q, p
        lp, lq = lq, lp
    w = lp[-1]
    assert w == lq[0]
    i, j = p.index(w), q.index(w)
    cs = [paired_cycle(p[:i+1], q[:j+1]),
          paired_cycle(p[i:], q[j:])]
    check_partition(path_edges(p) | path_edges(q), cycles=cs)
    return cs


def forest_paths(vertices, forest):
    """All forest paths, with None for disconnected pairs; validate acyclicity."""
    adj = {v: [] for v in vertices}
    parent = {v: v for v in vertices}
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b in forest:
        ra, rb = root(a), root(b)
        assert ra != rb, 'not a forest'
        parent[ra] = rb
        adj[a].append(b)
        adj[b].append(a)
    def route(a, b):
        if a not in adj or b not in adj:
            return None
        prev = {a: None}
        queue = deque([a])
        while queue and b not in prev:
            v = queue.popleft()
            for w in adj[v]:
                if w not in prev:
                    prev[w] = v
                    queue.append(w)
        if b not in prev:
            return None
        out, x = [], b
        while x is not None:
            out.append(x)
            x = prev[x]
        return tuple(reversed(out))
    return route


def cp_solver(seconds=30, workers=1):
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = 184
    return solver


def forest_certificate(vertices, paths, forest):
    """Exactly solve the sufficient forest/interlaced-pair certificate."""
    forest = {edge(*e) for e in forest}
    route = forest_paths(vertices, forest)
    choices = [route(p[0], p[-1]) for p in paths]
    model = cp_model.CpModel()
    used = [model.new_bool_var(f'route_{i}') for i in range(len(paths))]
    pairs, paircycles = {}, {}
    for i, j in combinations(range(len(paths)), 2):
        c = interlaced_pair(paths[i], paths[j])
        if c is not None:
            pairs[i, j] = model.new_bool_var(f'pair_{i}_{j}')
            paircycles[i, j] = c
    for i, q in enumerate(choices):
        if q is None:
            model.add(used[i] == 0)
        model.add(used[i] + sum(var for (a, b), var in pairs.items()
                                if i in (a, b)) == 1)
    for e in forest:
        model.add(sum(used[i] for i, q in enumerate(choices)
                      if q is not None and e in path_edges(q)) <= 1)
    solver = cp_solver()
    status = solver.solve(model)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE), solver.status_name(status)
    if status == cp_model.INFEASIBLE:
        return None
    out, claimed = [], set()
    for ij, var in pairs.items():
        if solver.value(var):
            out += paircycles[ij]
    for i, var in enumerate(used):
        if solver.value(var):
            q = choices[i]
            qe = path_edges(q)
            assert not (qe & claimed)
            claimed |= qe
            pe = path_edges(paths[i])
            assert not (pe & qe)
            cs = split_even_cycles(pe | qe)
            assert len(cs) <= len(qe)  # every cycle meets the connector
            out += cs
    singles = sorted(forest - claimed)
    ground = set(forest)
    for p in paths:
        pe = path_edges(p)
        assert not (pe & ground)
        ground |= pe
    check_partition(ground, cycles=out, singles=singles)
    return out, singles


def check_forest_certificate():
    # The interlacing pivot works although both paths share several vertices.
    p = (0, 1, 2, 3, 4)
    q = (0, 3, 1, 4)
    cs = interlaced_pair(p, q)
    assert cs is not None and len(cs) == 2
    assert forest_certificate(range(5), [p, q], []) is not None

    # Congestion 3 on every forest edge: pair two internal-disjoint branches,
    # route the remaining one through the forest.  Parity holds everywhere.
    ps = [(0, x, 1) for x in (2, 3, 4)]
    F = {edge(0, 5), edge(5, 1)}
    routed = forest_certificate(range(6), ps, F)
    assert routed is not None and len(routed[0]) == 2 and not routed[1]
    assert all(d % 2 == 0 for d in degrees(set().union(F, *(path_edges(p) for p in ps))).values())

    # A second example with a connector through an internal path vertex:
    # the connector 0-2-4 meets P=0-1-2-3-4 at 2; it makes two cycles.
    p = (0, 1, 2, 3, 4)
    F = {edge(0, 2), edge(2, 4)}
    routed = forest_certificate(range(5), [p], F)
    assert routed is not None and len(routed[0]) == 2 and not routed[1]

    # Exercise many small random certificates; whenever SAT, edge-check output.
    rng = Random(184)
    sat = unsat = 0
    for n in range(4, 9):
        for _ in range(80):
            all_e = list(combinations(range(n), 2))
            rng.shuffle(all_e)
            paths, occupied = [], set()
            for _ in range(4):
                r = rng.randint(2, n)
                p = tuple(rng.sample(range(n), r))
                es = path_edges(p)
                if not es & occupied:
                    paths.append(p)
                    occupied |= es
            adj = {v: set() for v in range(n)}
            forest = set()
            for e in all_e:
                if e in occupied or rng.random() >= .25:
                    continue
                a, b = e
                todo, seen = [a], set()
                while todo:
                    x = todo.pop()
                    if x in seen:
                        continue
                    seen.add(x)
                    todo += list(adj[x] - seen)
                if b not in seen:
                    forest.add(e)
                    adj[a].add(b)
                    adj[b].add(a)
            r = forest_certificate(range(n), paths, forest)
            sat += r is not None
            unsat += r is None
    assert sat and unsat
    print(f'Forest/interlacing CP-SAT certificate: {sat} SAT and {unsat} '
          f'UNSAT random examples; all SAT outputs checked edgewise.')


def walecki_odd(n):
    assert n >= 3 and n % 2
    m, mod, inf = (n - 1) // 2, n - 1, n - 1
    ans = []
    for i in range(m):
        c = [inf, i]
        for j in range(1, m):
            c.extend(((i - j) % mod, (i + j) % mod))
        c.append((i - m) % mod)
        ans.append(tuple(c))
    check_partition(set(combinations(range(n), 2)), cycles=ans)
    return ans


def complete_minus_matching(vertices, target):
    """Hamilton-factorize K_{2k} minus the prescribed perfect matching."""
    vertices, target = list(vertices), sorted(edge(*e) for e in target)
    n = len(vertices)
    assert n >= 4 and n % 2 == 0 and len(target) == n // 2
    assert set(v for e in target for v in e) == set(vertices)
    m = (n - 2) // 2
    missing = [edge(i, i + m) for i in range(m)] + [edge(n - 2, n - 1)]
    original = []
    for c in walecki_odd(n - 1):
        hit = cycle_edges(c) & set(missing[:-1])
        assert len(hit) == 1
        e = next(iter(hit))
        i = next(i for i in range(len(c)) if edge(c[i], c[(i + 1) % len(c)]) == e)
        original.append(c[:i+1] + (n - 1,) + c[i+1:])
    mapping = {}
    for (a, b), (x, y) in zip(missing, target):
        assert a not in mapping and b not in mapping
        mapping[a], mapping[b] = x, y
    assert len(mapping) == n
    cs = [tuple(mapping[x] for x in c) for c in original]
    expected = {edge(a, b) for a, b in combinations(vertices, 2)} - set(target)
    check_partition(expected, cycles=cs)
    assert len(cs) == n // 2 - 1 and all(len(c) == n for c in cs)
    return cs


def chain_instance(k, common_endpoints=False):
    """Two Hamilton paths, k K4 blocks; with either split or common caps."""
    assert k >= 1
    u, up, v, vp = 4*k, 4*k+1, 4*k+2, 4*k+3
    if common_endpoints:
        up, vp = u, v
    p, q = [u], [up]
    blocks = []
    for j in range(k):
        a, b, c, d = (4*j + i for i in range(4))
        blocks.append((a, b, c, d))
        p.extend((a, b, c, d))
        q.extend((b, d, a, c))
    p.append(v)
    q.append(vp)
    forest = set() if common_endpoints else {edge(u, up), edge(v, vp)}
    ground = path_edges(p) | path_edges(q) | forest
    assert len(ground) == 8*k+2+len(forest)
    n = 4*k+3 if common_endpoints else 4*k+4  # one isolated label in common form
    return n, tuple(p), tuple(q), forest, ground, blocks


def chain_witness(p, q, forest, blocks):
    u, v, up, vp = p[0], p[-1], q[0], q[-1]
    outer = [u]
    for a, b, c, d in blocks:
        outer.extend((a, d))
    if v == vp:
        outer.append(v)
    else:
        assert edge(v, vp) in forest
        outer.extend((v, vp))
    for a, b, c, d in reversed(blocks):
        outer.extend((c, b))
    if u != up:
        assert edge(u, up) in forest
        outer.append(up)
    squares = [(a, b, d, c) for a, b, c, d in blocks]
    ground = path_edges(p) | path_edges(q) | set(forest)
    ans = [tuple(outer)] + squares
    check_partition(ground, cycles=ans)
    assert len(ans) == len(blocks) + 1
    return ans


def biconnected(vertices, edges):
    vertices = set(vertices)
    if len(vertices) < 3:
        return False
    adj = {v: set() for v in vertices}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for deleted in [None] + list(vertices):
        alive = vertices - ({deleted} if deleted is not None else set())
        start = next(iter(alive))
        seen, todo = set(), [start]
        while todo:
            a = todo.pop()
            if a in seen:
                continue
            seen.add(a)
            todo.extend(adj[a] & alive - seen)
        if seen != alive:
            return False
    return True


def all_cycle_masks(vertices, edges):
    """List all simple cycles exactly once, and return labelled edge masks."""
    vertices, edges = sorted(vertices), sorted(edges)
    adj = {v: [] for v in vertices}
    for i, (a, b) in enumerate(edges):
        adj[a].append((b, 1 << i))
        adj[b].append((a, 1 << i))
    masks = []
    for s in vertices:
        def visit(v, seq, seen, mask):
            for w, bit in adj[v]:
                if w == s and len(seq) >= 3 and seq[1] < seq[-1]:
                    masks.append(mask | bit)
                elif w > s and w not in seen:
                    visit(w, seq + [w], seen | {w}, mask | bit)
        visit(s, [s], {s}, 0)
    assert len(set(masks)) == len(masks)
    by_edge = [[] for _ in edges]
    for j, mask in enumerate(masks):
        for i in range(len(edges)):
            if mask >> i & 1:
                by_edge[i].append(j)
    return edges, masks, by_edge


def cp_min_cycle_partition(vertices, edges):
    edges, masks, by_edge = all_cycle_masks(vertices, edges)
    model = cp_model.CpModel()
    selected = [model.new_bool_var(f'cycle_{i}') for i in range(len(masks))]
    for options in by_edge:
        model.add(sum(selected[j] for j in options) == 1)
    model.minimize(sum(selected))
    solver = cp_solver(60, 4)
    status = solver.solve(model)
    assert status == cp_model.OPTIMAL, solver.status_name(status)
    chosen = [masks[j] for j in range(len(masks)) if solver.value(selected[j])]
    assert all(sum(bool(mask >> i & 1) for mask in chosen) == 1
               for i in range(len(edges)))
    return len(chosen), len(masks)


def check_chain_solver():
    results = []
    for k in range(1, 7):
        n, p, q, forest, ground, blocks = chain_instance(k)
        assert biconnected(range(n), ground)
        assert all(d % 2 == 0 for d in degrees(ground).values())
        chain_witness(p, q, forest, blocks)
        optimum, count = cp_min_cycle_partition(range(n), ground)
        assert optimum == k + 1
        # For k>=1, singleton-only endpoint graph is a matching, but the
        # endpoint-demand routes are disconnected: the certificate is UNSAT.
        assert forest_certificate(range(n), [p, q], forest) is None
        results.append((k, n, count, optimum))
    # The common-endpoint version disproves two cycles even with biconnectivity.
    n, p, q, F, ground, blocks = chain_instance(2, True)
    active = set(v for e in ground for v in e)
    assert len(active) == 10 and biconnected(active, ground)
    optimum, _ = cp_min_cycle_partition(active, ground)
    assert optimum == 3
    assert interlaced_pair(p, q) is None
    print('Exact CP-SAT chain optima (blocks, vertices, all cycles, optimum):', results)
    print('Biconnected two-Hamilton-path counterexample: 10 vertices, optimum 3.')


def exhaust_two_hamilton_paths(max_n=9):
    summaries = []
    for n in range(5, max_n + 1):
        p = tuple(range(n))
        ep = path_edges(p)
        total = two = bad = bic = 0
        first = None
        for middle in permutations(range(1, n-1)):
            q = (0,) + middle + (n-1,)
            eq = path_edges(q)
            if ep & eq:
                continue
            total += 1
            ground = ep | eq
            if not biconnected(range(n), ground):
                continue
            bic += 1
            es, masks, by = all_cycle_masks(range(n), ground)
            full = (1 << len(es)) - 1
            mset = set(masks)
            if any((full ^ masks[j]) in mset for j in by[0]):
                two += 1
            else:
                bad += 1
                if first is None:
                    first = q
        summaries.append((n, total, bic, two, bad))
        if n <= 9:
            assert bad == 0
        if n == 10:
            assert (total, bic, two, bad) == (4174, 4174, 4170, 4)
    print('Exhaustive Hamilton-pair search (n, disjoint, 2-connected, '
          'two-cycle, counterexamples):', summaries)


def overlay_instance(q, regular=False):
    """The dense quadratic endpoint-component trap and two global escapes."""
    assert is_prime(q) and q >= 53
    t = 2 * ((q - 1) // 48)
    I = list(range(2*t + 1, 3*t + 1))
    assert t >= 2 and t % 2 == 0 and len(I) == t
    assert not (set(I) & {3*i % q for i in I})
    assert not (set(I) & {-i % q for i in I})
    parts = [[h*q+x for x in range(q)] for h in range(4)]
    def v(h, x):
        return parts[h][x % q]
    paths, forest, layers, witnesses = [], set(), [], []
    occupied = set()
    for k, i in enumerate(I):
        u, up, z, zp = (4*q + 4*k + h for h in range(4))
        p, s = [u], [up]
        blocks = []
        for j in range(q):
            x = 2*i*j % q
            A, B, C, D = (v(0, x), v(1, x+i), v(2, x+2*i), v(3, x+3*i))
            blocks.append((A, B, C, D))
            p.extend((A, B, C, D))
            s.extend((B, D, A, C))
        p.append(z)
        s.append(zp)
        f = {edge(u, up), edge(z, zp)}
        ep, es = path_edges(p), path_edges(s)
        assert not (ep & es) and not ((ep | es | f) & occupied)
        occupied |= ep | es | f
        paths += [tuple(p), tuple(s)]
        forest |= f
        layers.append(ep | es | f)
        witnesses.append(chain_witness(p, s, f, blocks))
        assert len(p) == len(s) == 4*q + 2
        assert set(p[1:-1]) == set(s[1:-1]) == set(range(4*q))
        assert blocks[-1][2] == v(2, 0) and blocks[-1][3] == v(3, i)
    endpoints = list(range(4*q, 4*q+4*t))
    old_cycles = complete_minus_matching(endpoints, forest) if regular else []
    ground = occupied | set().union(*(cycle_edges(c) for c in old_cycles))
    n = 4*q+4*t
    check_partition(ground, paths=paths, cycles=old_cycles, singles=forest)
    deg = degrees(ground)
    assert all(deg[x] == 4*t for x in range(4*q))
    assert all(deg[x] == (4*t if regular else 2) for x in endpoints)
    assert all(deg[x] % 2 == 0 for x in range(n))
    assert len(paths) + len(forest) + len(old_cycles) <= n//2
    assert Counter(x for p in paths for x in (p[0], p[-1])) == {x: 1 for x in endpoints}
    assert all(len(w) == q+1 for w in witnesses)

    # The unique endpoint virtual circuit per layer is a 4-cycle.  Solve the
    # pair+forest certificate on one representative (the whole overlay is
    # UNSAT by the same independent reasoning).
    assert forest_certificate(range(n), paths[:2],
             {edge(paths[0][0], paths[1][0]),
              edge(paths[0][-1], paths[1][-1])}) is None

    # Exhaust all cap pivots on small representatives.  The only possible
    # left pivots are A_0,B_i and the only right pivots C_0,D_i.  For *every*
    # compatible choice, the extreme-intersection matching graph is empty.
    # This refutes the capped-matching shortcut, not more general switches.
    if not regular and q <= 101:
        a0, c0 = parts[0][0], parts[2][0]
        alternatives = []
        for j, i in enumerate(I):
            p, s = paths[2*j:2*j+2]
            common = set(p[1:-1]) & set(s[1:-1])
            left = {x for x in common if not (set(p[:p.index(x)]) & set(s[:s.index(x)]))}
            right = {x for x in common if not (set(p[p.index(x)+1:]) & set(s[s.index(x)+1:]))}
            assert left == {a0, parts[1][i]} and right == {c0, parts[3][i]}
            cases = []
            for a in left:
                for b in right:
                    ia, ib, ja, jb = p.index(a), p.index(b), s.index(a), s.index(b)
                    assert 0 < ia < ib < len(p)-1 and 0 < ja < jb < len(s)-1
                    caps = [tuple(p[:ia+1]) + tuple(reversed(s[:ja])),
                            tuple(p[ib:]) + tuple(reversed(s[jb+1:]))]
                    middle = [p[ia:ib+1], s[ja:jb+1]]
                    f = {edge(p[0],s[0]), edge(p[-1],s[-1])}
                    check_partition(path_edges(p) | path_edges(s) | f,
                                    paths=middle, cycles=caps)
                    assert interlaced_pair(*middle) is None
                    cases.append(middle)
            alternatives.append(cases)
        for j, k in combinations(range(t), 2):
            for leftcase in alternatives[j]:
                for rightcase in alternatives[k]:
                    assert all(interlaced_pair(p, s) is None
                               for p in leftcase for s in rightcase)

    # Global cyclic-matching rewrite, retaining old endpoint cycles if any.
    cs, singles = list(old_cycles), []
    for a, b, multiplier in ((0,1,1), (0,2,2), (0,3,3),
                             (1,2,1), (1,3,2), (2,3,1)):
        cc, ss = full_progression(parts[a], parts[b], multiplier*I[0], multiplier, t)
        cs += cc
        singles += ss
    cc, ss = punctured_progression(parts[0], parts[3], I[0], 1, t)
    cs += cc
    singles += ss
    # Reverse the B,C orientation: the connector is B-C offset +i.
    cc, ss = punctured_progression(parts[2], parts[1], I[0], 1, t)
    cs += cc
    singles += ss
    for p in paths:
        singles += [edge(p[0], p[1]), edge(p[-2], p[-1])]
    singles += sorted(forest)
    check_partition(ground, cycles=cs, singles=singles)
    assert len(cs) - len(old_cycles) == 5*t - 4
    assert all(x % 2 == 0 for x in degrees(singles).values())
    special = {parts[0][0], parts[2][0]}
    assert all(degrees(singles)[v] == t for v in special)
    # Deleting these two branch vertices leaves the two punctured-reserve
    # Hamilton paths and pendant stubs, hence a forest.  This supplies the
    # bound t on the number of residual cycles, independent of q.
    no_special = {e for e in singles if not (set(e) & special)}
    forest_paths(range(n), no_special)
    residual = split_even_cycles(singles)
    assert len(residual) <= t
    cs += residual
    check_partition(ground, cycles=cs)
    assert len(cs) <= (8*t-5 if regular else 6*t-4)
    old_trans = {(p[j], min(p[j-1],p[j+1]), max(p[j-1],p[j+1]))
                 for p in paths for j in range(1, len(p)-1)}
    new_trans = set().union(*(transitions(c) for c in cs))
    broken = len(old_trans - new_trans)
    assert len(old_trans) == 8*q*t and broken == 8*q*t

    chord_output = None
    if regular:
        # Every P can also be closed intact through a new endpoint chord.
        # This destroys/reorganizes the old endpoint cycles, not P's edges.
        chord_matching = {edge(p[0], p[-1]) for p in paths}
        assert len(chord_matching) == 2*t
        assert not (chord_matching & forest)
        closed = [tuple(p) for p in paths]
        for p in paths:
            assert edge(p[0], p[-1]) in ground
            assert len(p) == len(set(p)) and len(p) >= 3
        rest = complete_minus_matching(endpoints, chord_matching)
        chord_output = closed + rest
        check_partition(ground, cycles=chord_output)
        assert len(chord_output) == 4*t-1
        after_chords = set().union(*(transitions(c) for c in chord_output))
        assert old_trans <= after_chords
    return dict(q=q, t=t, n=n, edges=len(ground), initial=len(paths)+len(forest)+len(old_cycles),
                independent=t*(q+1), global_count=len(cs), broken=broken,
                chord_count=None if chord_output is None else len(chord_output))


def check_overlays(full=False):
    primes = [53, 101, 241]
    if full:
        primes += [503, 1009]
    rows = []
    for q in primes:
        a, b = overlay_instance(q, False), overlay_instance(q, True)
        assert a['independent'] == b['independent'] == a['t'] * (q+1)
        assert b['chord_count'] == 4*b['t']-1
        rows.append((q, a['t'], a['n'], a['edges'], a['independent'],
                     a['global_count'], a['broken'], b['global_count'], b['chord_count']))
    print('Overlay (q,t,n,base edges, layerwise optimum, base-global, '
          'broken path transitions, regular-global, regular-chord):')
    for row in rows:
        print(' ', *row)


def transitions(c):
    return {(c[i], min(c[i-1], c[(i+1) % len(c)]),
                  max(c[i-1], c[(i+1) % len(c)])) for i in range(len(c))}


# A simultaneous capped-path switch with O(1) transition breaks per path.
def capped_path_switch(path_pairs, cap_edges, pivots, pairing):
    """Check and enact the cap/pivot matching certificate from the note.

    Pivots are in the stated order on both paths.  Their cap prefixes and
    suffixes must be internally disjoint.  Each matched pair of middle paths
    must pass the extreme-common-intersection test.  A closed walk is never
    accepted in place of a simple cycle.
    """
    t = len(path_pairs)
    assert len(pivots) == t and len(pairing) == t
    old_paths = [p for pair in path_pairs for p in pair]
    cap_edges = {edge(*e) for e in cap_edges}
    ground = set().union(*(path_edges(p) for p in old_paths)) | cap_edges
    check_partition(ground, paths=old_paths, singles=cap_edges)
    caps, middle = [], []
    for (p, q), (a, b) in zip(path_pairs, pivots):
        assert edge(p[0], q[0]) in cap_edges
        assert edge(p[-1], q[-1]) in cap_edges
        ia, ib, ja, jb = p.index(a), p.index(b), q.index(a), q.index(b)
        assert 0 < ia < ib < len(p)-1 and 0 < ja < jb < len(q)-1
        caps.append(tuple(p[:ia+1]) + tuple(reversed(q[:ja])))
        caps.append(tuple(p[ib:]) + tuple(reversed(q[jb+1:])))
        cycle_edges(caps[-2])  # independently requires a *simple* cycle
        cycle_edges(caps[-1])
        middle.extend((tuple(p[ia:ib+1]), tuple(q[ja:jb+1])))
    assert {x for pair in pairing for x in pair} == set(range(2*t))
    cycles = list(caps)
    for a, b in pairing:
        assert a != b
        found = interlaced_pair(middle[a], middle[b])
        assert found is not None
        cycles.extend(found)
    assert len(cycles) <= 4*t
    check_partition(ground, cycles=cycles)
    before = set().union(*(path_transitions(p) for p in old_paths))
    after = set().union(*(transitions(c) for c in cycles))
    broken = len(before - after)
    assert broken <= 6*t
    return cycles, middle, broken


def path_transitions(p):
    return {(p[j], min(p[j-1], p[j+1]), max(p[j-1], p[j+1]))
            for j in range(1, len(p)-1)}


def low_fragmentation_orders(q, offsets):
    """Greedy dense-graph construction of the block order for every layer.

    At each layer the allowable successor digraph has at most 3t-2
    forbidden in- and out-neighbors per vertex; its bidirected subgraph has
    at most 6t forbidden neighbors.  Start with a maximal greedy path in
    the common neighborhood of the prescribed ends and insert the rest.
    """
    I = list(offsets)
    t = len(I)
    assert is_prime(q) and t >= 2 and t % 2 == 0 and q >= 32*t+3
    assert len(set(I)) == t and 0 not in I
    assert {(-i) % q for i in I} == set(I)
    full_off = {(-2*i) % q for i in I}
    assert len(full_off) == t
    ad_used, bc_used, result = set(), set(), {}
    d = 6*t
    for i in I:
        start, finish = 0, 2*i % q
        def allowed(x, y):
            return (x != y and (x-y-2*i) % q not in full_off
                    and (y, (x-2*i) % q) not in ad_used
                    and ((y+i) % q, (x-i) % q) not in bc_used)
        def mutual(x, y):
            return allowed(x, y) and allowed(y, x)
        common = {x for x in range(q) if x not in (start, finish)
                  and mutual(start, x) and mutual(finish, x)}
        assert len(common) >= q-2-2*d
        remaining = set(common)
        h = [min(remaining)]
        remaining.remove(h[0])
        while True:
            z = next((x for x in range(q) if x in remaining and mutual(h[-1], x)), None)
            if z is None:
                break
            h.append(z)
            remaining.remove(z)
        assert len(h) >= len(common)-d
        order = [start] + h + [finish]
        assert len(order) >= q-3*d >= 2*d+2
        unused = set(range(q)) - set(order)
        while unused:
            x = min(unused)
            # > half the vertices are neighbors of x, so some two consecutive
            # vertices of the current path are both neighbors of x.
            j = next((j for j in range(len(order)-1)
                      if mutual(x, order[j]) and mutual(x, order[j+1])), None)
            assert j is not None
            order.insert(j+1, x)
            unused.remove(x)
        assert len(order) == len(set(order)) == q
        assert order[0] == start and order[-1] == finish
        for x, y in zip(order, order[1:]):
            assert allowed(x, y)
            ad = (y, (x-2*i) % q)              # A_y D_(x-2i)
            bc = ((y+i) % q, (x-i) % q)       # B_(y+i) C_(x-i)
            assert ad not in ad_used and bc not in bc_used
            ad_used.add(ad)
            bc_used.add(bc)
        result[i] = tuple(order)
    return result


def switchable_overlay(q, offsets, orders):
    """The linearly dense, low-fragmentation endpoint-component trap."""
    I = list(offsets)
    t = len(I)
    assert is_prime(q) and q > 3 and t >= 2 and t % 2 == 0
    assert len(set(I)) == t and 0 not in I
    assert {(-i) % q for i in I} == set(I)
    assert set(orders) == set(I)
    def v(h, x):
        return h*q + x % q
    pairs, forest, layer_edges = [], set(), []
    for k, i in enumerate(I):
        order = orders[i]
        assert len(order) == len(set(order)) == q
        assert set(order) == set(range(q)) and order[0] == 0 and order[-1] == 2*i % q
        u, up, z, zp = (4*q+4*k+h for h in range(4))
        p, s, blocks = [u], [up], []
        for x in order:
            A, B, C, D = (v(0, x), v(1, x+i), v(2, x-i), v(3, x-2*i))
            blocks.append((A, B, C, D))
            p.extend((A, B, C, D))
            s.extend((B, D, A, C))
        p.append(z)
        s.append(zp)
        f = {edge(u, up), edge(z, zp)}
        ep, es = path_edges(p), path_edges(s)
        assert not ep & es
        layer = ep | es | f
        assert all(not (layer & previous) for previous in layer_edges)
        layer_edges.append(layer)
        forest |= f
        pairs.append((tuple(p), tuple(s)))
        # This supplies the matching upper witness q+1 independently for every
        # lifted component; the lower bound is the paper's two-edge-cut count.
        assert len(chain_witness(p, s, f, blocks)) == q+1
    paths = [p for pair in pairs for p in pair]
    ground = set().union(*layer_edges)
    n = 4*q+4*t
    check_partition(ground, paths=paths, singles=forest)
    assert len(ground) == (8*q+4)*t
    if q <= 131:
        assert biconnected(range(n), ground)
    deg = degrees(ground)
    assert all(deg[x] == (4*t if x < 4*q else 2) for x in range(n))
    assert len(paths)+len(forest) == 4*t <= n//2
    assert Counter(x for p in paths for x in (p[0], p[-1])) == {x: 1 for x in range(4*q,n)}
    A0, D0 = v(0,0), v(3,0)
    idx = {i: j for j, i in enumerate(I)}
    pairing = [(2*idx[i], 2*idx[-i % q]+1) for i in I]
    cycles, middle, broken = capped_path_switch(pairs, forest, [(A0,D0)]*t, pairing)
    assert len(cycles) == 4*t and broken == 6*t
    assert sorted(map(len, cycles)) == ([5]*(2*t) + [4*q-5]*t + [4*q-1]*t)
    assert sum(len(path_transitions(p)) for p in paths) == 8*q*t
    assert all(middle[2*idx[i]][-2] == middle[2*idx[-i % q]+1][1] == v(2,i)
               for i in I)
    # There is one long output cycle per original path.  Each differs from
    # that path in only 4 (P type) or 8 (Q type) symmetric-difference edges.
    for j, i in enumerate(I):
        p = pairs[idx[i]][0]
        s = pairs[idx[-i % q]][1]
        assert len(cycle_edges(cycles[2*t+2*j]) ^ path_edges(p)) == 4
        assert len(cycle_edges(cycles[2*t+2*j+1]) ^ path_edges(s)) == 8

    # Regular augmentation: verify both retaining the old endpoint cycles and
    # the separate zero-fragmentation chord escape that rearranges them.
    endpoints = list(range(4*q, n))
    old_endpoint_cycles = complete_minus_matching(endpoints, forest)
    augmented = ground | set().union(*(cycle_edges(c) for c in old_endpoint_cycles))
    check_partition(augmented, paths=paths, singles=forest, cycles=old_endpoint_cycles)
    augmented_deg = degrees(augmented)
    assert all(augmented_deg[v] == 4*t for v in range(n))
    assert len(paths)+len(forest)+len(old_endpoint_cycles) == 6*t-1 <= n//2
    check_partition(augmented, cycles=cycles+old_endpoint_cycles)
    assert len(cycles)+len(old_endpoint_cycles) == 6*t-1
    matching = {edge(p[0],p[-1]) for p in paths}
    assert len(matching) == 2*t and not (matching & forest)
    chord_cycles = [tuple(p) for p in paths] + complete_minus_matching(endpoints, matching)
    check_partition(augmented, cycles=chord_cycles)
    before = set().union(*(path_transitions(p) for p in paths))
    after = set().union(*(transitions(c) for c in chord_cycles))
    assert before <= after and len(chord_cycles) == 4*t-1
    return dict(q=q, t=t, n=n, ground=ground, paths=paths, forest=forest,
                cycles=cycles, independent=t*(q+1), broken=broken,
                fragments=len(paths)+broken)


def small_fragmentation_solver(data):
    """Rule out <=11 breaks on the q=7 example, even with arbitrary cycles.

    Fifteen colors suffice: a partition with B breaks has at most p+B path
    fragments; every cycle uses a path fragment because the reserve is a
    forest.  Each color may contain several vertex-disjoint simple cycles,
    so this 0/2-degree model is a relaxation of all relevant cycle partitions.
    """
    paths, ground = data['paths'], data['ground']
    n, k, bound = data['n'], 15, 11
    edges = sorted(ground)
    index = {e: j for j, e in enumerate(edges)}
    incident = defaultdict(list)
    for j, (u, v) in enumerate(edges):
        incident[u].append(j)
        incident[v].append(j)
    model = cp_model.CpModel()
    x = {(j,c): model.new_bool_var(f'x_{j}_{c}')
         for j in range(len(edges)) for c in range(k)}
    for j in range(len(edges)):
        model.add_exactly_one(x[j,c] for c in range(k))
    for v in range(n):
        for c in range(k):
            active = model.new_bool_var(f'active_{v}_{c}')
            model.add(sum(x[j,c] for j in incident[v]) == 2*active)
    colors = []
    for j in range(len(edges)):
        color = model.new_int_var(0, k-1, f'color_{j}')
        model.add(color == sum(c*x[j,c] for c in range(k)))
        colors.append(color)
    broken = []
    for p in paths:
        pe = [index[edge(a,b)] for a,b in zip(p,p[1:])]
        for a,b in zip(pe,pe[1:]):
            z = model.new_bool_var(f'broken_{len(broken)}')
            model.add(colors[a] != colors[b]).only_enforce_if(z)
            model.add(colors[a] == colors[b]).only_enforce_if(z.Not())
            broken.append(z)
    model.add(sum(broken) <= bound)
    # Canonicalize colors by their first edge; relabeling any genuine cycle
    # partition achieves this ordering, so the symmetry break is sound.
    first, used = [], []
    m = len(edges)
    for c in range(k):
        z = model.new_int_var(0, m, f'first_{c}')
        model.add_min_equality(z, [j+(m-j)*(1-x[j,c]) for j in range(m)])
        u = model.new_bool_var(f'used_{c}')
        model.add(z < m).only_enforce_if(u)
        model.add(z == m).only_enforce_if(u.Not())
        first.append(z)
        used.append(u)
    for c in range(k-1):
        model.add(first[c] < first[c+1]).only_enforce_if(used[c+1])
        model.add(first[c] <= first[c+1])
    solver = cp_solver(120, 8)
    status = solver.solve(model)
    assert status == cp_model.INFEASIBLE, solver.status_name(status)
    return solver.wall_time


def check_low_fragmentation_overlays(full=False):
    # Small explicit member, outside the sufficient q>=32t+3 guarantee.
    tiny_orders = {1: (0,1,3,4,6,5,2), 6: (0,1,3,6,2,4,5)}
    tiny = switchable_overlay(7, [1,6], tiny_orders)
    # Solver-discovered seven-cycle witness disproves the tempting claim that
    # each individual original path must lose at least three transitions.
    seven = [
        [0,8,20,26,1,9,14,27,3,11,16,22,4,12,17,23,6,7,19,25,5,13,18,24,2,10,15],
        [0,13,15,23,1,7,16,24,3,9,18,26,6,12,14,22,2,8,29,28],
        [0,20,5,21,11,19,4,27,10,17,2,25,8,26],
        [0,23,13,33,32],
        [1,14,11,22,3,16,12,23,4,17,7,25,6,19,13,24,5,18,10,21,34,35,20,9,27],
        [1,16,9,26,3,18,12,22,6,14,8,17,25,4,10,19,27,5,11,20,21,2,15,7,24],
        [15,21,30,31],
    ]
    check_partition(tiny['ground'], cycles=seven)
    after = set().union(*(transitions(c) for c in seven))
    broken_each = [len(path_transitions(p) - after) for p in tiny['paths']]
    assert broken_each == [2,4,3,4] and sum(broken_each) == 13
    if full:
        elapsed = small_fragmentation_solver(tiny)
        print('CP-SAT q=7: <=11 breaks INFEASIBLE for any cycle/singleton '
              f'partition; 12-break construction exact ({elapsed:.2f}s).')
    print('q=7 solver-discovered 7-cycle witness: breaks per path', broken_each,
          '(not every path needs 3 breaks).')
    rows = []
    primes = [67, 131, 331] + ([643, 1291] if full else [])
    for q in primes:
        assert is_prime(q)
        t = 2*((q-3)//64)
        I = [i % q for j in range(1, t//2+1) for i in (j,-j)]
        orders = low_fragmentation_orders(q, I)
        out = switchable_overlay(q, I, orders)
        rows.append((q, t, out['n'], out['independent'], len(out['cycles']),
                     out['broken'], out['fragments']))
    print('Low-fragmentation overlay (q,t,n,independent optimum,cycles,'
          ' broken transitions,path fragments):')
    for row in rows:
        print(' ', *row)


def affine_pair_partition(p):
    assert is_prime(p) and p >= 7
    parts = [[h*p+x for x in range(p)] for h in range(3)]
    graph, factors, old_triangles = twofactor.affine_factors(p, list(range(p)))
    cycles = []
    for a, b in combinations(range(3), 2):
        for s in range(1, p-1, 2):
            cycles.append(bip_hamilton(parts[a], parts[b], s, s+1))
    cycles += [(parts[0][x], parts[1][x], parts[2][x]) for x in range(p)]
    check_partition(graph, cycles=cycles)
    assert len(cycles) == (5*p-3)//2
    before = set().union(*(transitions(c) for c in old_triangles))
    after = set().union(*(transitions(c) for c in cycles))
    assert len(before) == 3*p*p
    assert len(before - after) == 3*p*(p-1)
    # Only slope 0 original triangles are retained as output triangles.
    old = {frozenset(cycle_edges(c)) for c in old_triangles}
    new = {frozenset(cycle_edges(c)) for c in cycles}
    assert len(old & new) == p
    return graph, factors, old_triangles, cycles, len(before-after)


def affine_freeze_solver():
    p = 7
    graph, oldfactors, _, _, _ = affine_pair_partition(p)
    old = {e: i for i, es in enumerate(oldfactors) for e in es}
    model = cp_model.CpModel()
    x = {(e, c): model.new_bool_var(f'x{e}_{c}') for e in graph for c in range(p)}
    for e in graph:
        model.add_exactly_one(x[e, c] for c in range(p))
    for v in range(3*p):
        incident = [e for e in graph if v in e]
        for c in range(p):
            model.add(sum(x[e, c] for e in incident) == 2)
    changed = sum(1 - x[e, old[e]] for e in graph)
    model.add(changed >= 1)
    model.add(changed <= 5)
    solver = cp_solver(60, 4)
    status = solver.solve(model)
    assert status == cp_model.INFEASIBLE, solver.status_name(status)
    print('Affine p=7: CP-SAT proves no degree-preserving recoloring of 1..5 edges.')


def check_affine(full=False):
    rows = []
    for p in ([7, 11, 17, 31, 101] if full else [7, 11, 31]):
        graph, factors, old, out, broken = affine_pair_partition(p)
        rows.append((p, len(old), len(out), broken))
    affine_freeze_solver()
    print('Affine global 3-layer switch (p, old triangles, output cycles, '
          'broken old transitions):', rows)


def octahedral_support(m):
    """Use the independently defined old optimal basic support."""
    full, columns, blocks = set(), [], []
    def cv(z):
        base, x = z
        return (base // 2) * (2*m) + (base % 2) * m + x
    for layer in range(m):
        volt = {e: (exchange.B[e]*layer + exchange.C[e]) % m
                for e in exchange.OCT_E}
        layer_edges = {edge(cv(a), cv(b)) for a, b in
                       exchange.lift_edges(exchange.OCT_E, volt, m)}
        assert not (layer_edges & full)
        full |= layer_edges
        for base_edge in exchange.OCT_E:
            block = {edge(cv(a), cv(b)) for a, b in
                     exchange.lift_edges({base_edge}, volt, m)}
            assert len(block) == m and block <= layer_edges
            blocks.append(block)
        for base in exchange.OCT_CS:
            c = tuple(cv(x) for x in exchange.lift_cycle(base, volt, m))
            assert len(c) == 6*m
            columns.append(c)
    cover = Counter(e for c in columns for e in cycle_edges(c))
    assert cover == {e: 2 for e in full}
    assert len(full) == 12*m*m and len(columns) == 4*m
    return full, columns, blocks


def rational_rank(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    h, w = len(rows), len(rows[0]) if rows else 0
    r = 0
    for col in range(w):
        pivot = next((i for i in range(r, h) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r+1, h):
            f = rows[i][col] / rows[r][col]
            if f:
                rows[i] = [x - f*y for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == h:
            break
    return r


def fixed_support_solver(m):
    ground, support, blocks = octahedral_support(m)
    memberships = defaultdict(list)
    for i, c in enumerate(support):
        for e in cycle_edges(c):
            memberships[e].append(i)
    assert all(len(v) == 2 for v in memberships.values())
    model = cp_model.CpModel()
    x = [model.new_bool_var(f'z_{i}') for i in range(len(support))]
    wrong = []
    for j, e in enumerate(sorted(ground)):
        i, k = memberships[e]
        w = model.new_bool_var(f'wrong_{j}')
        model.add_allowed_assignments([x[i], x[k], w],
                    [(0,0,1), (0,1,0), (1,0,0), (1,1,1)])
        wrong.append(w)
    model.minimize(sum(wrong))
    solver = cp_solver(60, 4)
    status = solver.solve(model)
    assert status == cp_model.OPTIMAL, solver.status_name(status)
    value = sum(solver.value(w) for w in wrong)
    assert value == 4*m*m
    r = 2*m
    parts = [[h*r+x for x in range(r)] for h in range(3)]
    output = [bip_hamilton(parts[a], parts[b], s, s+1)
              for a, b in combinations(range(3), 2)
              for s in range(0, r, 2)]
    check_partition(ground, cycles=output)
    assert len(output) == 3*m
    assert all(len(c) == 4*m for c in output)
    assert all(len(c) == 6*m for c in support)
    # At least one new vector is outside the whole binary span, not just
    # absent from the original list: the graph vector itself is outside.
    idx = {e: j for j, e in enumerate(sorted(ground))}
    bits = lambda es: sum(1 << idx[e] for e in es)
    cols = [bits(cycle_edges(c)) for c in support]
    rank = exchange.gf2_rank(cols)
    outside = sum(exchange.gf2_rank(cols + [bits(cycle_edges(c))]) > rank
                  for c in output)
    assert outside == len(output)
    # Every prescribed column is constant on each lifted base-edge block.
    # For m>=2, each new cyclic factor partially selects one such block.
    # This proves it is outside even the real span, not just the GF(2) span.
    sets = [cycle_edges(c) for c in support]
    assert all(len(c & block) in (0, m) for c in sets for block in blocks)
    if m >= 2:
        assert all(any(0 < len(cycle_edges(c) & block) < m for block in blocks)
                   for c in output)
    else:
        base_rows = [[int(e in c) for c in sets] for e in sorted(ground)]
        rr = rational_rank(base_rows)
        assert all(rational_rank([row + [int(e in cycle_edges(c))]
                                  for row, e in zip(base_rows, sorted(ground))]) > rr
                   for c in output)
    return value, len(output), outside


def check_fixed_support(full=False):
    rows = []
    for m in range(1, 7 if full else 5):
        err, out, outside = fixed_support_solver(m)
        rows.append((m, 6*m, err, out, outside))
    print('Optimal old LP support: CP-SAT binary discrepancy and new two-part '
          'partition (m,n,discrepancy,cycles,cycles outside old span):', rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    check_punctured_progressions(args.full)
    check_sparse_common_neighbor()
    check_forest_certificate()
    check_chain_solver()
    exhaust_two_hamilton_paths(10 if args.full else 9)
    check_overlays(args.full)
    check_low_fragmentation_overlays(args.full)
    check_affine(args.full)
    check_fixed_support(args.full)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
