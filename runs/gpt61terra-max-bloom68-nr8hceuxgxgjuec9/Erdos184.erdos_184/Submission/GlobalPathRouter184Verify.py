#!/usr/bin/env python3
"""Finite checks for GlobalPathRouter184Research.md (standard library only).

Checks the actual trimming/attachment/routing algorithm and simple-cycle edge
partitions, the layered expansion inequalities on small graphs, a matching of
bad-codegree pairs, and the Walecki capacity obstruction.  These finite tests
are not substitutes for the all-orders arguments in the accompanying note.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations
from math import ceil, isqrt
from random import Random

from Original184Verify import (walecki, edge, cycle_edges, complete_edges,
                               euclid_bipartite, even_complete_decomposition, check_partition)


def ceil_sqrt(x):
    k = isqrt(x)
    return k if k * k == x else k + 1


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p)
    return [edge(x, y) for x, y in zip(p, p[1:])]


def trim(paths, r):
    """Shorten only at ends; return edge-disjoint paths and singleton edges."""
    paths = [list(p) for p in paths]
    before = Counter(e for p in paths for e in path_edges(p))
    assert all(c == 1 for c in before.values())
    initial_ends = 2 * len(paths)
    singles = []
    moves = 0
    while True:
        load = Counter(v for p in paths for v in (p[0], p[-1]))
        over = [v for v, d in load.items() if d > r]
        if not over:
            break
        v = over[0]
        potential = sum(max(0, d - r) for d in load.values())
        candidates = []
        for j, p in enumerate(paths):
            if p[0] == v:
                candidates.append((j, False, p[1], len(p) == 2))
            if p[-1] == v:
                candidates.append((j, True, p[-2], len(p) == 2))
        assert len(candidates) == load[v]
        assert len({x[2] for x in candidates}) == len(candidates)
        chosen = next((x for x in candidates if x[3] or load[x[2]] < r), None)
        assert chosen is not None
        j, reverse, u, is_one_edge = chosen
        p = paths[j]
        if reverse:
            p.reverse()
        singles.append(edge(v, u))
        if is_one_edge:
            paths.pop(j)
        else:
            paths[j] = p[1:]
        new_load = Counter(x for q in paths for x in (q[0], q[-1]))
        new_potential = sum(max(0, d - r) for d in new_load.values())
        assert new_potential < potential
        moves += 1
        assert moves <= initial_ends
    after = Counter(e for p in paths for e in path_edges(p))
    after.update(singles)
    assert after == before
    assert max(Counter(v for p in paths for v in (p[0], p[-1])).values(), default=0) <= r
    return paths, singles


def maxdegree(edge_set):
    deg = Counter(v for e in edge_set for v in e)
    return max(deg.values(), default=0)


def core_bfs(adj, a, b, forbidden_edges, forbidden_vertices, ell):
    q = deque([a])
    pred = {a: None}
    depth = {a: 0}
    while q:
        x = q.popleft()
        if x == b:
            ans = []
            while x is not None:
                ans.append(x)
                x = pred[x]
            ans.reverse()
            assert len(ans) - 1 <= ell
            return ans
        if depth[x] >= ell:
            continue
        for y in sorted(adj[x]):
            if y in pred or (y in forbidden_vertices and y not in (a, b)):
                continue
            if edge(x, y) in forbidden_edges:
                continue
            pred[y] = x
            depth[y] = depth[x] + 1
            q.append(y)
    return None


def route(paths, singles, U, core, cross, L, H, ell, force_distinct=False):
    """Execute the general bounded-congestion router and certify its output."""
    U = set(U)
    p = len(paths)
    endload = Counter(v for P in paths for v in (P[0], P[-1]))
    d = max(endload.values(), default=0)
    assert not (set(endload) & U)
    assert all(len(cross[v] & U) > d - 1 + 2 * p // L for v in endload)
    original = Counter(e for P in paths for e in path_edges(P))
    original.update(singles)
    assert all(z == 1 for z in original.values())
    used_cross = set()
    load = Counter()
    addresses = []
    for P in paths:
        chosen = []
        for x in (P[0], P[-1]):
            opts = [u for u in sorted(cross[x] & U)
                    if load[u] < L and edge(x, u) not in used_cross]
            assert opts
            if force_distinct and chosen:
                opts2 = [u for u in opts if u != chosen[0]]
                if opts2:
                    opts = opts2
            a = opts[0]
            load[a] += 1
            used_cross.add(edge(x, a))
            chosen.append(a)
        addresses.append(tuple(chosen))
    assert max(load.values(), default=0) <= L
    assert len(used_cross) == 2 * p
    used_core = set()
    h = Counter()
    cycles = []
    full_history = 0
    lengths = Counter()
    for P, (a, b) in zip(paths, addresses):
        W = {u for u in U if h[u] >= H}
        full_history = max(full_history, len(W))
        assert len(W) <= (ell - 1) * p // H
        assert maxdegree(used_core) <= L + 2 * H
        if a == b:
            Q = [a]
        else:
            Q = core_bfs(core, a, b, used_core, W, ell)
            assert Q is not None, (a, b, len(W), maxdegree(used_core))
            for e in path_edges(Q):
                assert e not in used_core
                used_core.add(e)
            for u in Q[1:-1]:
                assert u not in W
                h[u] += 1
                assert h[u] <= H
        lengths[len(Q) - 1] += 1
        C = list(P) + list(reversed(Q))
        es = cycle_edges(C)
        for x, y in zip(Q, Q[1:]):
            assert y in core[x]
        assert edge(P[0], a) in used_cross and edge(P[-1], b) in used_cross
        cycles.append(C)
    assert maxdegree(used_core) <= L + 2 * H
    seen = Counter(e for C in cycles for e in cycle_edges(C))
    seen.update(singles)
    expected = original.copy()
    expected.update(used_cross)
    expected.update(used_core)
    assert all(v == 1 for v in seen.values())
    assert seen == expected
    return len(cycles), len(singles), dict(lengths), full_history, len(used_core)


def test_bipartite_core_router():
    # All starts attach only to one side and all ends only to the other.
    # Hence no original path can close with a 2-edge U-connector.
    p = 100
    side = 200
    N = 2 * p + 1 + 2 * side
    r = ceil_sqrt(N)
    assert side > 7 * r + 2
    left = set(range(2 * p + 1, 2 * p + 1 + side))
    right = set(range(2 * p + 1 + side, N))
    U = left | right
    core = {u: right for u in left} | {u: left for u in right}
    initial = [[0, i + 1, p + 1 + i] for i in range(p)]
    assert max(Counter(v for P in initial for v in (P[0], P[-1])).values()) == p
    paths, singles = trim(initial, r)
    assert len(singles) == p - r and len(paths) == p
    cross = {0: left}
    cross.update({i + 1: left for i in range(p)})
    cross.update({p + 1 + i: right for i in range(p)})
    assert all(not (cross[P[0]] & cross[P[-1]]) for P in paths)
    out = route(paths, singles, U, core, cross, r, r, 3)
    assert out[0] == p and out[1] == p-r
    assert out[2].get(3, 0) > 0
    print('router / complete bipartite core:', out, 'N=', N, 'r=', r)


def test_same_side_router():
    p, side = 90, 200
    N = 2 * p + 1 + 2 * side
    r = ceil_sqrt(N)
    assert side > 7 * r + 2
    left = set(range(2*p+1, 2*p+1+side))
    right = set(range(2*p+1+side, N))
    a = set(sorted(left)[:side//2])
    b = left - a
    assert len(a) >= 2*r and len(b) >= 2*r
    U = left | right
    core = {u: right for u in left} | {u: left for u in right}
    initial = [[0, i+1, p+1+i] for i in range(p)]
    paths, singles = trim(initial, r)
    cross = {0: a} | {i+1: a for i in range(p)} | {p+1+i: b for i in range(p)}
    out = route(paths, singles, U, core, cross, r, r, 3)
    assert out[2].get(2, 0) == p
    stressed = route(paths, singles, U, core, cross, r, 3, 3)
    assert stressed[2].get(2, 0) == p and stressed[3] > 0
    print('router / same-side attachments:', out, 'stressed:', stressed, 'N=', N, 'r=', r)


def make_expansion_layers(adj, s_num, s_den):
    """All deterministic layered sets; s=s_num/s_den, using integer arithmetic."""
    n = len(adj)
    layers, ranks, one, star = {}, {}, {}, {}
    for x in range(n):
        N = {x} | set(adj[x])
        assert len(N) * s_den >= s_num
        n1 = set(N)
        history = []
        rank = {}
        while 4 * len(N) < 3 * n:
            a = len(N)
            M = {z for z in range(n) if z not in N and
                 2 * n * s_den * len(adj[z] & N) >= s_num * a}
            assert M
            if 2 * a <= n:
                assert 2 * s_den * len(M) >= s_num
            else:
                assert 2 * n * s_den * len(M) >= s_num * (n-a)
            history.append(set(N))
            for z in M:
                rank[z] = len(history) - 1
                assert 2*n*s_den*s_den*len(adj[z] & N) >= s_num*s_num
            N |= M
            # Verify the exact stated growth-round bound.
            K = (n*s_den+s_num-1)//s_num + (2*n*s_den+s_num-1)//s_num
            assert len(history) <= K
        layers[x] = history
        ranks[x] = rank
        one[x] = n1
        star[x] = set(N)
        assert 4 * len(N) >= 3 * n
    return layers, ranks, one, star


def small_graph_expansion(adj):
    n = len(adj)
    best_num, best_den = None, 1
    for mask in range(1, 1 << n):
        a = mask.bit_count()
        if 2*a > n:
            continue
        cut = sum(len(adj[v] - {u for u in range(n) if (mask >> u) & 1})
                  for v in range(n) if (mask >> v) & 1)
        if best_num is None or cut*best_den < best_num*a:
            best_num, best_den = cut, a
    return best_num, best_den


def exhaustive_small_layers():
    count = 0
    for n in range(2, 7):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            adj = [set() for _ in range(n)]
            for i, (x, y) in enumerate(possible):
                if mask >> i & 1:
                    adj[x].add(y)
                    adj[y].add(x)
            sn, sd = small_graph_expansion(adj)
            if sn == 0:
                continue
            L, R, O, S = make_expansion_layers(adj, sn, sd)
            for x in range(n):
                for y in range(x+1, n):
                    assert 2*len(S[x] & S[y]) >= n
            count += 1
    print('expansion layers: exhaustively checked connected labelled graphs on 2..6 vertices:', count)


def loop_erase(walk):
    ans = []
    pos = {}
    for v in walk:
        if v in pos:
            k = pos[v]
            for w in ans[k+1:]:
                del pos[w]
            ans = ans[:k+1]
        else:
            pos[v] = len(ans)
            ans.append(v)
    return ans


def layered_connect(adj, U, layers, rank, one, star, a, b, F, W):
    nf = defaultdict(set)
    for x, y in F:
        nf[x].add(y)
        nf[y].add(x)
    T = set(W) | nf[a] | nf[b] | {a, b}
    choices = U & star[a] & star[b] - T
    assert choices
    z = min(choices)
    def down(root):
        cur = z
        seq = [cur]
        while cur not in one[root]:
            j = rank[root][cur]
            options = (adj[cur] & layers[root][j] & U) - T - nf[cur]
            assert options, (root, cur, j)
            nxt = min(options)
            assert nxt not in seq
            seq.append(nxt)
            cur = nxt
        assert cur != root and cur in adj[root] and edge(cur, root) not in F
        seq.append(root)
        return seq
    aa, bb = down(a), down(b)
    walk = list(reversed(aa)) + bb[1:]
    Q = loop_erase(walk)
    assert Q[0] == a and Q[-1] == b and len(Q) == len(set(Q))
    assert all(e not in F for e in path_edges(Q))
    assert not (set(Q[1:-1]) & W)
    assert set(Q) <= U
    return Q


def test_layered_fault_tolerance():
    n = 100
    left, right = set(range(50)), set(range(50, n))
    adj = [set(right) if x in left else set(left) for x in range(n)]
    # K_50,50 has expansion exactly 25; the layer bounds use s=25.
    layers, ranks, one, star = make_expansion_layers(adj, 25, 1)
    rng = Random(184)
    U = {v for v in range(n) if rng.randrange(5) != 0}
    Fs = set()
    # A partial 3-regular cross graph, with max degree <=3.
    for x in sorted(left & U):
        for shift in range(3):
            y = 50 + ((x + 7*shift) % 50)
            if y in U:
                Fs.add(edge(x, y))
    assert maxdegree(Fs) <= 3
    W = set(sorted(U)[:3])
    # Verify exactly the finite assumptions used in the lemma's construction.
    qmin = min(len((adj[z] & prev) & U)
               for root in range(n) for j, prev in enumerate(layers[root])
               for z, k in ranks[root].items() if k == j)
    imin = min(len(U & star[a] & star[b]) for a, b in combinations(range(n), 2))
    assert qmin > len(W) + 3*maxdegree(Fs) + 2
    assert imin > len(W) + 2*maxdegree(Fs) + 2
    num = 0
    for a, b in combinations(sorted(U), 2):
        Q = layered_connect(adj, U, layers, ranks, one, star, a, b, Fs, W)
        assert len(Q) - 1 <= ceil(16*n/25)
        num += 1
    print('layered fault-tolerant routes:', num, 'pairs; min predecessor/intersection =', qmin, imin)


def test_bad_pair_matching():
    # Complementary hub neighbourhoods; K_{p,p} outside keeps x_i,y_i
    # codegree exactly zero, while all other pairs have large codegree.
    p, t = 41, 600
    rng = Random(1842026)
    ALL = (1 << t) - 1
    A = [rng.getrandbits(t) for _ in range(p)]
    parts = [(a, ALL ^ a) for a in A]
    threshold = t // 8
    assert all(min(a.bit_count(), b.bit_count()) >= t//4 for a, b in parts)
    for i, j in combinations(range(p), 2):
        assert min((a & b).bit_count() for a in parts[i] for b in parts[j]) >= threshold
    X, Y = set(range(p)), set(range(p, 2*p))
    U = set(range(2*p, 2*p+t))
    core = {u: U - {u} for u in U}
    cross = {}
    for i in range(p):
        cross[i] = {2*p+j for j in range(t) if (A[i] >> j) & 1}
        cross[p+i] = U - cross[i]
        assert not (cross[i] & cross[p+i])
    # Exact codegrees via bitsets, including all K_{p,p} outside edges.
    ids = list(range(2*p+t))
    neigh = [0] * len(ids)
    for x in X:
        for y in Y:
            neigh[x] |= 1 << y
            neigh[y] |= 1 << x
    for x in X | Y:
        for u in cross[x]:
            neigh[x] |= 1 << u
            neigh[u] |= 1 << x
    umask = sum(1 << u for u in U)
    for u in U:
        neigh[u] |= umask ^ (1 << u)
    bad = set()
    for i, j in combinations(ids, 2):
        co = (neigh[i] & neigh[j]).bit_count()
        if co < threshold:
            bad.add((i, j))
    assert bad == {(i, p+i) for i in range(p)}
    assert max(Counter(v for e in bad for v in e).values()) == 1
    r = ceil_sqrt(len(ids))
    paths = [[i, p+i] for i in range(p)]
    out = route(paths, [], U, core, cross, r, r, 3)
    assert out[0] == p and all(not (cross[P[0]] & cross[P[-1]]) for P in paths)
    print('bad-codegree matching:', p, 'bad pairs, max bad-degree 1, actual closures:', out)



def check_path_preservation(paths, a, b, cycles):
    """Check the two injective charges in the Walecki obstruction."""
    p = len(paths)
    owner = {e: j for j, C in enumerate(cycles) for e in cycle_edges(C)}
    old_owner = {e: j for j, P in enumerate(paths) for e in path_edges(P)}
    intact = {}
    for j, P in enumerate(paths):
        ids = {owner.get(e) for e in path_edges(P)}
        if len(ids) == 1 and None not in ids:
            intact[j] = next(iter(ids))
    assert len(set(intact.values())) == len(intact)
    broken = set(range(p)) - set(intact)
    charged_cross = set()
    charged_broken = set()
    cross = {edge(x, y) for x in a for y in b}
    for j, c in intact.items():
        C_edges = cycle_edges(cycles[c])
        shortcut = edge(paths[j][0], paths[j][-1])
        if shortcut in C_edges:
            k = old_owner[shortcut]
            assert k != j and k in broken and k not in charged_broken
            charged_broken.add(k)
        else:
            candidates = cross & C_edges
            assert candidates
            unused = candidates - charged_cross
            assert unused
            charged_cross.add(next(iter(unused)))
    assert len(intact) == len(charged_cross) + len(charged_broken)
    assert len(intact) <= len(cross) + len(broken)
    assert 2*len(broken) >= p-len(cross)
    return (len(intact), len(broken), len(charged_cross), len(charged_broken))


def test_walecki_capacity():
    for t in (2, 4, 6, 8):
        p, m = t**3, 2*t**3
        cs = walecki(2*p+1)
        paths = [C[1:] for C in cs]
        assert len(paths) == p and all(len(P) == m and len(set(P)) == m for P in paths)
        ground = Counter(e for P in paths for e in path_edges(P))
        assert len(ground) == m*(m-1)//2 and all(v == 1 for v in ground.values())
        X = {P[0] for P in paths}
        Y = {P[-1] for P in paths}
        assert len(X) == len(Y) == p and not X & Y and X | Y == set(range(m))
        assert X == set(range(p)) and Y == set(range(p, 2*p))
        M = {edge(P[0], P[-1]) for P in paths}
        assert len(M) == p
        assert all(len(set(path_edges(P)) & M) == 1 for P in paths)
        for P in paths:
            assert edge(P[0], P[-1]) not in set(path_edges(P))
        capacity = (t//2) * (t-t//2)
        assert p > capacity
        # Actual full cycle/singleton partitions for small instances, including
        # both cliques and both complete bipartite attachment graphs.
        if t <= 6:
            a = list(range(m, m+t//2))
            b = list(range(m+t//2, m+t))
            cycles, singles = even_complete_decomposition(m)
            cc, ss = even_complete_decomposition(t)
            cycles.extend([[m+u for u in C] for C in cc])
            singles.extend([edge(m+u, m+v) for u, v in ss])
            expected = set(ground) | {edge(m+u, m+v) for u, v in combinations(range(t), 2)}
            for A, B in ((a, sorted(X)), (b, sorted(Y))):
                cc, ss, mass = euclid_bipartite(A, B)
                assert 2*(len(cc)+len(ss)) <= 3*mass
                cycles.extend(cc)
                singles.extend(ss)
                expected.update(edge(x, y) for x in A for y in B)
            check_partition(expected, cycles, singles)
            # Check the stated (5/2)n-2 upper bound, not just linearity.
            assert 2*(len(cycles) + len(singles)) <= 5*(m+t)-4

            # Verify the path-preservation charges on an actual full partition.
            check_path_preservation(paths, a, b, cycles)

            if t == 2:
                # Deliberately preserve one path through A--B and another by
                # its shortcut, so both parts of the charge are exercised.
                old_owner = {e: j for j, P in enumerate(paths) for e in path_edges(P)}
                j = next(j for j in range(1, p)
                         if old_owner[edge(paths[j][0], paths[j][-1])] != 0)
                witness_cycles = [list(paths[0]) + [b[0], a[0]], list(paths[j])]
                used = set().union(*(cycle_edges(C) for C in witness_cycles))
                assert used <= expected
                witness_singles = sorted(expected-used)
                check_partition(expected, witness_cycles, witness_singles)
                charge = check_path_preservation(paths, a, b, witness_cycles)
                assert charge == (2, p-2, 1, 1)
                print('Walecki preservation charges (intact, broken, cross, shortcut):', charge)
        assert (p-capacity+1)//2 > 0
        print('Walecki capacity t,p,available crossing,forced broken:',
              t, p, capacity, (p-capacity+1)//2)


def integer_ceil_root(z, k):
    lo, hi = 0, 1
    while hi**k < z:
        hi *= 2
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**k >= z:
            hi = m
        else:
            lo = m
    return hi


def test_numeric_constants():
    count = 0
    # q=1/(4F), using exact integer arithmetic with several stand-in F's.
    for n in (10**8, 10**10, 10**12, 10**15, 10**20):
        for f in (1, 2, 16, 256, 4096):
            den = 4*f
            s = integer_ceil_root(10**6 * n**4 * den**2, 5)
            if s >= n:
                continue
            ell = (16*n+s-1)//s
            H = ceil_sqrt(n*ell)
            r = ceil_sqrt(n)
            assert H >= r
            # b=q*s^2/(4n) > 12H; and q*s/2 >= 2r.
            assert s*s > 48*H*n*den
            assert s >= 4*r*den
            assert s**5 >= 10**6*n**4*den**2
            count += 1
    assert count > 0
    assert 32**5 > 16*10**6
    print('expansion numerical inequalities: checked', count, 'large exact integer instances')


def main():
    exhaustive_small_layers()
    test_layered_fault_tolerance()
    test_bipartite_core_router()
    test_same_side_router()
    test_bad_pair_matching()
    test_walecki_capacity()
    test_numeric_constants()
    print('All finite certificates passed; the universal conjecture is not claimed.')


if __name__ == '__main__':
    main()
