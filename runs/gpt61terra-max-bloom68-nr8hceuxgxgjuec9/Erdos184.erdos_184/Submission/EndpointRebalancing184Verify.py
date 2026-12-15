#!/usr/bin/env python3
"""Finite tests for EndpointRebalancing184Research.md; standard library only.

The saturation invariants and the extremal graph families have independent
paper proofs in the companion note.  This script checks them on exhaustive
small inputs and several larger concrete constructions; it does not prove
CFS, Lovasz, or the audited bipartite theorem.
"""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, log2
from random import Random


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def path_edges(path):
    assert len(path) >= 2 and len(path) == len(set(path)), path
    ans = {edge(a, b) for a, b in zip(path, path[1:])}
    assert len(ans) == len(path)-1
    return ans


def cycle_edges(cycle):
    assert len(cycle) >= 3 and len(cycle) == len(set(cycle)), cycle
    ans = {edge(cycle[i], cycle[(i+1) % len(cycle)])
           for i in range(len(cycle))}
    assert len(ans) == len(cycle)
    return ans


def ceil_log2(n):
    assert n >= 1
    return (n-1).bit_length()


def check_edge_partition(expected, paths=(), cycles=(), singles=()):
    seen = set()
    for seq, get_edges in ((paths, path_edges), (cycles, cycle_edges)):
        for piece in seq:
            e = get_edges(piece)
            assert not e.intersection(seen), (piece, e & seen)
            seen.update(e)
    for e in singles:
        e = edge(*e)
        assert e not in seen
        seen.add(e)
    assert seen == set(expected), (len(seen), len(expected), seen ^ set(expected))


def long_cycle(vertices, edges):
    """Find a cycle longer than m/s when m>s, by degree peeling."""
    vertices, edges = set(vertices), set(edges)
    s, m = len(vertices), len(edges)
    assert s and m > s
    adj = {v: set() for v in vertices}
    for x, y in edges:
        assert x in adj and y in adj and x != y
        adj[x].add(y)
        adj[y].add(x)
    alive = set(vertices)
    queue = deque(v for v in vertices if len(adj[v])*s < m)
    while queue:
        v = queue.popleft()
        if v not in alive or len(adj[v])*s >= m:
            continue
        alive.remove(v)
        for w in list(adj[v]):
            adj[w].remove(v)
            if len(adj[w])*s < m:
                queue.append(w)
        adj[v].clear()
    assert alive and all(len(adj[v])*s >= m for v in alive)
    path = [min(alive)]
    position = {path[0]: 0}
    while True:
        choices = adj[path[-1]] - position.keys()
        if not choices:
            break
        v = min(choices)
        position[v] = len(path)
        path.append(v)
    first = min(position[v] for v in adj[path[-1]])
    c = tuple(path[first:])
    assert cycle_edges(c) <= edges
    assert len(c)*s > m
    return c


def elementary_partition(vertices, edges):
    """Cycle/edge partition, with the proved s(1+ceil(log_2 s)) bound."""
    vertices, remaining = set(vertices), set(edges)
    original = set(remaining)
    s = len(vertices)
    if not s:
        assert not remaining
        return [], []
    cycles = []
    while len(remaining) > s:
        c = long_cycle(vertices, remaining)
        remaining.difference_update(cycle_edges(c))
        cycles.append(c)
    singles = sorted(remaining)
    assert len(cycles) + len(singles) <= s*(1+ceil_log2(s))
    check_edge_partition(original, cycles=cycles, singles=singles)
    return cycles, singles


def reselect(paths, eligible, cap):
    """Freeze first/last currently available eligible vertices, or drop P."""
    assert cap >= 1
    eligible = set(eligible)
    loads = Counter()
    kept = []
    deleted = set()
    original = set()
    for i, p in enumerate(paths):
        p = tuple(p)
        ep = path_edges(p)
        assert not original.intersection(ep)
        original.update(ep)
        free = [j for j, v in enumerate(p)
                if v in eligible and loads[v] < cap]
        if len(free) >= 2:
            left, right = free[0], free[-1]
            q = p[left:right+1]
            assert len(q) >= 2 and q[0] != q[-1]
            kept.append((i, q))
            loads[q[0]] += 1
            loads[q[-1]] += 1
            deleted.update(ep - path_edges(q))
        else:
            deleted.update(ep)
    saturated = {v for v, d in loads.items() if d == cap}
    assert all(0 < d <= cap for d in loads.values())
    assert sum(loads.values()) == 2*len(kept)
    assert cap*len(saturated) <= 2*len(kept)
    check_edge_partition(original, paths=[q for _, q in kept], singles=deleted)
    return kept, loads, saturated, deleted, original


def verify_reselect(paths, universe, eligible, cap, unrestricted=False,
                    materialize_core=False):
    universe, eligible = set(universe), set(eligible)
    assert eligible <= universe
    p = len(paths)
    kept, loads, sat, deleted, original = reselect(paths, eligible, cap)
    assert len(kept) <= p
    assert all(q[0] in eligible and q[-1] in eligible for _, q in kept)
    for i, q in kept:
        source = tuple(paths[i])
        loc = source.index(q[0])
        assert source[loc:loc+len(q)] == q
    bad = universe - eligible
    bb = {e for e in deleted if e[0] in bad and e[1] in bad}
    exceptional = {e for e in deleted-bb if not set(e).intersection(sat)}
    cover = deleted-bb-exceptional
    assert len(exceptional) <= 2*p
    assert all(set(e).intersection(sat) for e in cover)
    assert bb.isdisjoint(cover) and bb.isdisjoint(exceptional)
    assert cover.isdisjoint(exceptional) and bb | cover | exceptional == deleted
    if all((x in eligible) != (y in eligible) for x, y in original):
        assert not bb
        assert all((x in sat and y in bad) or (y in sat and x in bad)
                   for x, y in cover)
    if unrestricted:
        assert eligible == universe
        inside = {e for e in deleted if e[0] in sat and e[1] in sat}
        crossing = {e for e in deleted if (e[0] in sat) != (e[1] in sat)}
        assert inside | crossing == deleted
        assert len(crossing) <= 2*p
        s = len(sat)
        basic_cost = len(crossing) + (s*(1+ceil_log2(s)) if s else 0)
        if p and cap >= 1+ceil_log2(2*p):
            assert basic_cost <= 4*p
        if materialize_core:
            cs, ss = elementary_partition(sat, inside)
            check_edge_partition(deleted, cycles=cs, singles=list(crossing)+ss)
            assert len(cs)+len(ss)+len(crossing) <= basic_cost
    return kept, loads, sat, deleted, bb, exceptional, cover


def exhaustive_elementary_core():
    tested = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            es = {e for i, e in enumerate(pairs) if mask >> i & 1}
            elementary_partition(range(n), es)
            tested += 1
    print('Elementary cycle partition: all', tested, 'graphs on 0..6 vertices')


def all_paths_with_masks(n):
    pairs = {e: i for i, e in enumerate(combinations(range(n), 2))}
    result = []
    for length in range(2, n+1):
        for q in permutations(range(n), length):
            if q > q[::-1]:
                continue
            mask = sum(1 << pairs[edge(a, b)] for a, b in zip(q, q[1:]))
            result.append((q, mask))
    return result


def path_families(n, maxpaths):
    choices = all_paths_with_masks(n)
    def visit(chosen, used):
        if chosen:
            yield tuple(chosen)
        if len(chosen) == maxpaths:
            return
        for path, mask in choices:
            if not used & mask:
                chosen.append(path)
                yield from visit(chosen, used | mask)
                chosen.pop()
    yield from visit([], 0)


def exhaustive_unrestricted():
    families = cases = drops = 0
    for n in range(2, 6):
        for paths in path_families(n, 3):
            families += 1
            for r in (1, 2, 3):
                out = verify_reselect(paths, range(n), range(n), r, True)
                cases += 1
                drops += len(out[0]) < len(paths)
    for n in range(5):
        verify_reselect([], range(n), range(n), 1, True, True)
    print('Unrestricted: ordered edge-disjoint families, capacity cases, '
          'cases with dropped paths:', families, cases, drops)


def exhaustive_eligible():
    families = cases = with_bb = exceptional_cases = bipartite_cases = 0
    for n in range(2, 6):
        maxpaths = 3 if n <= 4 else 2
        for paths in path_families(n, maxpaths):
            families += 1
            es = set().union(*(path_edges(p) for p in paths))
            for mask in range(1 << n):
                allowed = {v for v in range(n) if mask >> v & 1}
                is_bip = all((x in allowed) != (y in allowed) for x, y in es)
                for r in (1, 2):
                    out = verify_reselect(paths, range(n), allowed, r)
                    cases += 1
                    with_bb += bool(out[4])
                    exceptional_cases += bool(out[5])
                    bipartite_cases += is_bip
    print('Eligible-set: ordered families, capacity/subset cases, nonempty '
          'B-B residue, exceptions, bipartite cases:',
          families, cases, with_bb, exceptional_cases, bipartite_cases)


def weighted_quota_checks():
    """Independent check with vertex quotas 0 (ineligible), 1, or 2."""
    cases = 0
    for n in range(2, 6):
        maxpaths = 2 if n <= 4 else 1
        for paths in path_families(n, maxpaths):
            for caps in product(range(3), repeat=n):
                allowed = {v for v in range(n) if caps[v]}
                loads = Counter()
                kept = []
                deleted, original = set(), set()
                for path in paths:
                    es = path_edges(path)
                    assert not (original & es)
                    original.update(es)
                    available = [j for j, v in enumerate(path)
                                 if v in allowed and loads[v] < caps[v]]
                    if len(available) >= 2:
                        q = path[available[0]:available[-1]+1]
                        kept.append(q)
                        loads[q[0]] += 1
                        loads[q[-1]] += 1
                        deleted.update(es-path_edges(q))
                    else:
                        deleted.update(es)
                sat = {v for v in allowed if loads[v] == caps[v]}
                assert all(loads[v] <= caps[v] for v in allowed)
                assert sum(caps[v] for v in sat) <= 2*len(kept)
                if allowed:
                    assert min(caps[v] for v in allowed)*len(sat) <= 2*len(kept)
                check_edge_partition(original, paths=kept, singles=deleted)
                bad = set(range(n))-allowed
                bb = {e for e in deleted if e[0] in bad and e[1] in bad}
                exc = {e for e in deleted-bb if not set(e) & sat}
                assert len(exc) <= 2*len(paths)
                if not bad:
                    assert not exc
                    cross = {e for e in deleted if (e[0] in sat) != (e[1] in sat)}
                    assert len(cross) <= 2*len(paths)
                cases += 1
    print('Nonuniform and zero-as-ineligible quota cases:', cases)


def verify_random_families():
    rng = Random(1842026)
    cases = 0
    for n in (10, 20, 40, 70):
        for _ in range(75):
            paths, used = [], set()
            for _ in range(5*n):
                length = rng.randint(2, min(n, 10))
                seq = tuple(rng.sample(range(n), length))
                es = path_edges(seq)
                if not es & used:
                    paths.append(seq)
                    used.update(es)
                if len(paths) >= n:
                    break
            rng.shuffle(paths)
            cap = rng.randint(1, 8)
            verify_reselect(paths, range(n), range(n), cap, True, True)
            eligible = {v for v in range(n) if rng.randrange(2)}
            verify_reselect(paths, range(n), eligible, cap)
            cases += 2
    print('Random order/dense-family cases:', cases)


def walecki(s):
    assert s >= 3 and s % 2 == 1
    mod, m = s-1, (s-1)//2
    out = []
    for i in range(m):
        c = [s-1, i]
        for j in range(1, m):
            c.extend(((i-j) % mod, (i+j) % mod))
        c.append((i-m) % mod)
        assert len(c) == s and len(set(c)) == s
        out.append(tuple(c))
    return out


def core_obstruction(a):
    assert a >= 3 and a % 2 == 1
    s = a*a
    cs = walecki(s)
    paths = []
    for c in cs:
        for j in range(a):
            segment = [c[(j*a+i) % s] for i in range(a+1)]
            paths.append(tuple([s+len(paths)] + segment))
    p = a*(s-1)//2
    n = 2*p
    assert len(paths) == p and s+p <= n
    full_core = set(combinations(range(s), 2))
    check_edge_partition(full_core, cycles=cs)
    initial = set().union(*(path_edges(q) for q in paths))
    assert len(initial) == p*(a+1)
    attachment = {edge(q[0], q[1]) for q in paths}
    assert initial == full_core | attachment and len(attachment) == p
    end_loads = Counter(q[-1] for q in paths)
    assert end_loads[s-1] == (s-1)//2
    assert all(end_loads[v] == (a-1)//2 for v in range(s-1))
    check_edge_partition(initial, cycles=cs, singles=attachment)
    return s, p, n, cs, paths


def exact_prefix_matching(paths, s, cap):
    """Exact b-matching via shortest augmenting paths in a residual network."""
    p = len(paths)
    source, p0, v0, sink = 0, 1, 1+p, 1+p+s
    size = sink+1
    adj = [[] for _ in range(size)]
    def add(u, v, capacity, cost):
        fwd = [v, len(adj[v]), capacity, cost]
        rev = [u, len(adj[u]), 0, -cost]
        adj[u].append(fwd)
        adj[v].append(rev)
        return fwd
    choices = []
    for i, path in enumerate(paths):
        add(source, p0+i, 1, 0)
        add(p0+i, sink, 1, 0)
        row = []
        for j, v in enumerate(path[1:]):
            row.append((v, j+1, add(p0+i, v0+v, 1, -(j+1))))
        choices.append(row)
    for v in range(s):
        add(v0+v, sink, cap, 0)
    total_cost = 0
    for _ in range(p):
        inf = 10**9
        dist = [inf]*size
        prev = [None]*size
        in_queue = [False]*size
        dist[source] = 0
        queue = deque([source])
        in_queue[source] = True
        while queue:
            u = queue.popleft()
            in_queue[u] = False
            for j, (v, _, capacity, cost) in enumerate(adj[u]):
                if capacity and dist[v] > dist[u]+cost:
                    dist[v] = dist[u]+cost
                    prev[v] = (u, j)
                    if not in_queue[v]:
                        queue.append(v)
                        in_queue[v] = True
        assert prev[sink] is not None
        v = sink
        while v != source:
            u, j = prev[v]
            e = adj[u][j]
            e[2] -= 1
            adj[v][e[1]][2] += 1
            v = u
        total_cost += dist[sink]
    selected = []
    for i, row in enumerate(choices):
        chosen = [(v, length) for v, length, e in row if e[2] == 0]
        assert len(chosen) <= 1
        if chosen:
            selected.append((i, *chosen[0]))
    assert sum(length for _, _, length in selected) == -total_cost
    assert max(Counter(v for _, v, _ in selected).values(), default=0) <= cap
    return -total_cost


def exact_small_dp(paths, s, cap):
    dp = {(0,)*s: 0}
    for path in paths:
        nxt = dict(dp)
        for state, weight in dp.items():
            for j, v in enumerate(path[1:]):
                if state[v] < cap:
                    st = state[:v]+(state[v]+1,)+state[v+1:]
                    nxt[st] = max(nxt.get(st, -1), weight+j+1)
        dp = nxt
    return max(dp.values())


def verify_core_obstructions():
    results = []
    for a in (3, 5, 7, 9, 11, 15):
        s, p, n, cycles, paths = core_obstruction(a)
        caps = {1, max(1, (a-1)//4), (a-1)//2}
        cfs_cap = ceil(1+log2(log2(2*n+2)))
        if cfs_cap <= (a-1)//2:
            caps.add(cfs_cap)
        for r in sorted(caps):
            by_terminal = {v: [] for v in range(s)}
            for i, q in enumerate(paths):
                by_terminal[q[-1]].append(i)
            selected = {i for inds in by_terminal.values() for i in inds[:r]}
            assert len(selected) == r*s
            kept = [paths[i] for i in sorted(selected)]
            dropped = [paths[i] for i in range(p) if i not in selected]
            load = Counter(v for q in kept for v in (q[0], q[-1]))
            assert max(load.values(), default=0) == r
            discarded = set().union(*(path_edges(q) for q in dropped)) if dropped else set()
            assert len(discarded) == (p-r*s)*(a+1)
            core_del = {e for e in discarded if e[0] < s and e[1] < s}
            pendant = discarded-core_del
            assert len(pendant) == p-r*s
            cc, ss = elementary_partition(range(s), core_del)
            check_edge_partition(discarded, cycles=cc, singles=ss+sorted(pendant))
            assert len(cc)+len(ss)+len(pendant) <= p-r*s+s*(1+ceil_log2(s))
            greedy = verify_reselect(paths, range(n), range(n), r, True, True)
            assert len(greedy[0]) <= r*s
            assert len(greedy[3]) >= (p-r*s)*(a+1)
            if a in (3, 5, 7) and r in (1, (a-1)//2):
                profit = exact_prefix_matching(paths, s, r)
                assert p*(a+1)-profit == (p-r*s)*(a+1)
                if a == 3:
                    assert profit == exact_small_dp(paths, s, r)
            results.append((a, r, n, p, len(discarded), len(cc)+len(ss)+len(pendant)))
    # A capacity outside the closed-form range is still checked by two
    # independent exact optimizers, rather than by the lower-bound formula.
    s, p, _, _, paths = core_obstruction(3)
    profit = exact_prefix_matching(paths, s, 2)
    assert profit == exact_small_dp(paths, s, 2) == 46
    assert p*4-profit == 2
    print('Walecki exact obstruction: (a,load,n,paths,discarded,global pieces)')
    for row in results:
        print(' ', *row)
    print('Outside-range check: a=3, load=2, exact singleton deletions=2')


def path_cover_solver(n):
    pairs = list(combinations(range(n), 2))
    choices = all_paths_with_masks(n)
    by_edge = [[] for _ in pairs]
    for seq, mask in choices:
        for i in range(len(pairs)):
            if mask >> i & 1:
                by_edge[i].append((seq, mask))
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        i = (mask & -mask).bit_length()-1
        best = None
        for seq, sub in by_edge[i]:
            if sub & mask == sub:
                candidate = (seq,) + solve(mask ^ sub)
                if best is None or len(candidate) < len(best):
                    best = candidate
        assert best is not None
        return best
    return pairs, solve


def fixed_order_frontier():
    count = 0
    for s in range(2, 6):
        pairs, solve = path_cover_solver(s)
        for mask in range(1 << len(pairs)):
            graph = {e for i, e in enumerate(pairs) if mask >> i & 1}
            core_paths = list(solve(mask))
            assert len(core_paths) <= s
            check_edge_partition(graph, paths=core_paths)
            for r in (1, 2, 3):
                leaf_paths = [(v, s+v*r+j) for v in range(s) for j in range(r)]
                paths = leaf_paths+core_paths
                p = len(paths)
                n0 = s+r*s
                assert n0 <= 2*p
                out = verify_reselect(paths, range(2*p), range(2*p), r, True)
                assert len(out[0]) == r*s
                assert {i for i, _ in out[0]} == set(range(r*s))
                assert out[3] == graph
                count += 1
    print('Fixed-order frontier: arbitrary small cores reproduced exactly:', count)


def side_restricted_earlier_example(k, M):
    assert k % 4 == 0 and M % k == 0 and M >= k
    bcount = M//2
    paths = []
    for j in range(bcount):
        q = [0]
        for i in range(k-1):
            b = 2*((j+i//2) % bcount)+i % 2
            q.extend((k+b, i+1))
        paths.append(tuple(q))
    es = set().union(*(path_edges(q) for q in paths))
    assert len(es) == bcount*(2*k-2)
    assert all((x < k) != (y < k) for x, y in es)
    cap = M//k
    out = verify_reselect(paths, range(k+M), range(k), cap)
    kept, _, sat, deleted, bb, exc, covered = out
    assert not bb and len(deleted) >= M*k//8
    assert all((x in sat and y >= k) or (y in sat and x >= k)
               for x, y in covered)
    cs, ss = elementary_partition(range(k+M), covered)
    check_edge_partition(deleted, cycles=cs, singles=ss+sorted(exc))
    # This concrete decomposition is a finite check, not the audited bound.
    return (k, M, len(paths), len(kept), len(deleted), len(cs)+len(ss)+len(exc))


def check_reservoir_routing():
    results = []
    for a in (3, 5, 7):
        s, p, n0, _, paths = core_obstruction(a)
        for r in (1, 2, 3):
            kept, _, sat, deleted, _, _, _ = verify_reselect(
                paths, range(n0), range(n0), r, True, True)
            inner = {e for e in deleted if e[0] in sat and e[1] in sat}
            crossing = deleted-inner
            core_cycles, core_singles = elementary_partition(sat, inner)
            u = 2*r-1
            reservoir = set(range(n0, n0+u))
            all_reservoir = {edge(x, y) for x in range(n0) for y in reservoir}
            all_reservoir.update(combinations(sorted(reservoir), 2))
            used = set()
            closed = []
            for _, path in kept:
                x, y = path[0], path[-1]
                z = next((v for v in sorted(reservoir)
                          if edge(x, v) not in used and edge(y, v) not in used), None)
                assert z is not None
                used.add(edge(x, z))
                used.add(edge(y, z))
                closed.append(tuple(path)+(z,))
            assert len(used) == 2*len(kept)
            residue = all_reservoir-used
            res_cycles, res_singles = elementary_partition(range(n0+u), residue)
            original = set().union(*(path_edges(q) for q in paths)) | all_reservoir
            check_edge_partition(original,
                cycles=closed+core_cycles+res_cycles,
                singles=sorted(crossing)+core_singles+res_singles)
            results.append((a, r, n0+u, p, len(kept), len(deleted),
                            len(closed)+len(core_cycles)+len(core_singles)+
                            len(crossing)+len(res_cycles)+len(res_singles)))
    print('Actual routed partitions (a,load,n,p,closed,deleted edges,pieces):')
    for row in results:
        print(' ', *row)



def check_bipartite_reservoir():
    """Reselect the earlier A-only family, close through B-side helpers."""
    results = []
    for k, M in ((4, 16), (8, 64), (12, 144)):
        bcount = M//2
        paths = []
        for j in range(bcount):
            q = [0]
            for i in range(k-1):
                b = 2*((j+i//2) % bcount)+i % 2
                q.extend((k+b, i+1))
            paths.append(tuple(q))
        original_paths = set().union(*(path_edges(q) for q in paths))
        outside = {edge(a, k+b) for a in range(k) for b in range(M)}
        initial_singles = outside-original_paths
        assert len(initial_singles) == M
        r = M//k
        kept, _, sat, deleted, bb, exc, covered = verify_reselect(
            paths, range(k+M), range(k), r)
        assert not bb and len(exc) <= 2*len(paths)
        core_cycles, core_singles = elementary_partition(range(k+M), covered)
        check_edge_partition(deleted, cycles=core_cycles,
                             singles=core_singles+sorted(exc))
        n0 = k+M
        reservoir = set(range(n0, n0+2*r-1))
        all_reservoir = {edge(a, u) for a in range(k) for u in reservoir}
        used, closed = set(), []
        for _, path in kept:
            x, y = path[0], path[-1]
            assert x in range(k) and y in range(k) and x != y
            u = next((z for z in sorted(reservoir)
                      if edge(x, z) not in used and edge(y, z) not in used), None)
            assert u is not None
            used.add(edge(x, u))
            used.add(edge(y, u))
            cycle = tuple(path)+(u,)
            assert len(cycle) >= 4 and len(cycle) % 2 == 0
            closed.append(cycle)
        assert len(used) == 2*len(kept)
        residue = all_reservoir-used
        res_cycles, res_singles = elementary_partition(
            range(n0+len(reservoir)), residue)
        check_edge_partition(outside | all_reservoir,
            cycles=closed+core_cycles+res_cycles,
            singles=sorted(initial_singles)+sorted(exc)+core_singles+res_singles)
        results.append((k, M, r, len(kept), len(deleted),
                        len(closed)+len(core_cycles)+len(res_cycles)+
                        len(initial_singles)+len(exc)+len(core_singles)+len(res_singles)))
    print('A-only reselect + bipartite routing (k,M,load,closed,deleted,pieces):')
    for row in results:
        print(' ', *row)


def main():
    exhaustive_elementary_core()
    exhaustive_unrestricted()
    exhaustive_eligible()
    weighted_quota_checks()
    verify_random_families()
    fixed_order_frontier()
    verify_core_obstructions()
    print('Earlier side-A examples (k,M,paths,kept,deleted,actual pieces):')
    for k, M in ((4, 16), (8, 64), (12, 144)):
        print(' ', *side_restricted_earlier_example(k, M))
    check_reservoir_routing()
    check_bipartite_reservoir()
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
