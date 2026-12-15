#!/usr/bin/env python3
"""Finite checks for HierarchyRouter184Research.md.

The checks below do not prove the all-orders statements.  The script checks
actual edge partitions, rational expansion inequalities, separator potentials,
and (where explicitly stated) independently computed strengths/connectivity.
It imports existing finite construction/checking routines from Submission/.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, log, log2
from random import Random

from GlobalPathRouter184Verify import (small_graph_expansion,
                                       test_bipartite_core_router,
                                       integer_ceil_root)
from Original184Verify import (edge, walecki, even_complete_decomposition,
                               euclid_bipartite)
from CycleOverlapFactorVerify import (certified_cycles, check_partition,
                                     cycle_edges as edge_set_cycle)
from CycleDecompositionPeelingVerify import torus


def ceil_sqrt(z):
    r = isqrt(z)
    return r if r*r == z else r+1


def ceil_sqrt_ratio(num, den):
    assert num >= 0 and den > 0
    r = isqrt(num // den)
    if r*r*den < num:
        r += 1
    assert r*r*den >= num and (r == 0 or (r-1)*(r-1)*den < num)
    return r


def new_layers(adj, sn, sd):
    """Threshold s*|N_i|/(4n); check every displayed growth inequality."""
    n = len(adj)
    assert sn > 0 and sd > 0 and sn <= (n-1)*sd
    outputs = {}
    for root in range(n):
        first = {root} | set(adj[root])
        assert len(first)*sd >= sn
        N = set(first)
        history, additions, sizes = [], [], [len(N)]
        while 4*len(N) < 3*n:
            a, c = len(N), n-len(N)
            cut = sum(len(adj[v] - N) for v in N)
            assert cut*sd >= sn*min(a, c)
            M = {v for v in range(n) if v not in N and
                 4*n*sd*len(adj[v] & N) >= sn*a}
            assert M, (n, root, sn, sd, N)
            assert all(4*n*sd*sd*len(adj[v] & N) >= sn*sn for v in M)
            if additions:
                prev = additions[-1]
                between = sum(len(adj[v] & M) for v in prev)
                assert 2*between*sd >= sn*min(a, c)
                assert 6*len(prev)*len(M)*sd >= sn*a
                assert 3*(len(prev)+len(M))**2*sd >= 2*sn*a
                # Every disjoint pair of additions gives the claimed sqrt gain.
                if len(additions) % 2 == 1:
                    x = sizes[-2]
                    y = a+len(M)
                    assert (y**0.5-x**0.5)+1e-12 >= (sn/sd)**0.5/3
            history.append(set(N))
            additions.append(M)
            N |= M
            sizes.append(len(N))
        K = len(additions)
        assert 4*len(N) >= 3*n
        assert max(K-1, 0)**2 * sn <= 36*n*sd
        outputs[root] = (first, history, additions, set(N))
    return outputs


def exhaustive_layer_checks():
    count, root_count, pair_rounds = 0, 0, 0
    for n in range(2, 7):
        poss = list(combinations(range(n), 2))
        for mask in range(1 << len(poss)):
            adj = [set() for _ in range(n)]
            for i, (u, v) in enumerate(poss):
                if mask >> i & 1:
                    adj[u].add(v)
                    adj[v].add(u)
            sn, sd = small_graph_expansion(adj)
            if sn == 0:
                continue
            layers = new_layers(adj, sn, sd)
            for x in range(n):
                for y in range(x+1, n):
                    assert 2*len(layers[x][3] & layers[y][3]) >= n
                root_count += 1
                pair_rounds += len(layers[x][2]) // 2
            count += 1
    assert count == 27475
    print(f'Improved layers: {count} connected labelled graphs, {root_count} roots, '
          f'{pair_rounds} disjoint two-round growth checks.')


def fractional_layer_checks():
    # Also test s strictly below the actual expansion, in rational arithmetic.
    count = 0
    for n in range(2, 6):
        poss = list(combinations(range(n), 2))
        for mask in range(1 << len(poss)):
            adj = [set() for _ in range(n)]
            for i, (u, v) in enumerate(poss):
                if mask >> i & 1:
                    adj[u].add(v); adj[v].add(u)
            sn, sd = small_graph_expansion(adj)
            if not sn:
                continue
            for num, den in ((1, 2), (1, 3), (2, 3)):
                new_layers(adj, sn*num, sd*den)
                count += 1
    assert count == 771*3
    print(f'Improved layers: {count} additional strict rational expansion bounds.')


def cycle_erased(walk):
    ans, where = [], {}
    for v in walk:
        if v in where:
            i = where[v]
            for z in ans[i+1:]:
                del where[z]
            ans = ans[:i+1]
        else:
            where[v] = len(ans)
            ans.append(v)
    return ans


def descent(adj, data, root, z, U, T, F):
    first, history, additions, _ = data
    p = [z]
    while p[-1] not in first:
        cur = p[-1]
        i = next(j for j, M in enumerate(additions) if cur in M)
        choices = sorted(v for v in adj[cur] & history[i] & U
                         if v not in T and edge(cur, v) not in F)
        assert choices
        p.append(choices[0])
    assert p[-1] != root and root in adj[p[-1]]
    assert edge(p[-1], root) not in F
    p.append(root)
    assert len(p) == len(set(p))
    return p


def fault_routes():
    # The all-orders sampling assumption has enormous constants, so this
    # finite test checks the route construction's actual inequalities directly.
    m, sample_side = 50, 32
    n = 2*m
    L, R = set(range(m)), set(range(m, 2*m))
    adj = [set(R) if i in L else set(L) for i in range(n)]
    U = set(range(sample_side)) | set(range(m, m+sample_side))
    sn, sd = m, 2  # h(K_{m,m}) = m/2 for even m
    layers = new_layers(adj, sn, sd)
    rng = Random(184703)
    E = [(a, b) for a in sorted(U & L) for b in sorted(U & R)]
    trials = 0
    for a, b in combinations(sorted(U), 2):
        order = E[:]
        rng.shuffle(order)
        F, deg = set(), Counter()
        for e in order[:350]:
            x, y = e
            if deg[x] < 3 and deg[y] < 3 and rng.randrange(3) == 0:
                F.add(edge(x, y))
                deg[x] += 1
                deg[y] += 1
        W = set(rng.sample(sorted(U), 2))
        T = W | {a, b} | {v for v in U if v != a and edge(a, v) in F} | \
            {v for v in U if v != b and edge(b, v) in F}
        assert len(T) <= 10
        both = (layers[a][3] & layers[b][3] & U) - T
        assert len(both) > 0
        z = min(both)
        pa = descent(adj, layers[a], a, z, U, T, F)
        pb = descent(adj, layers[b], b, z, U, T, F)
        p = cycle_erased(list(reversed(pa)) + pb[1:])
        assert p[0] == a and p[-1] == b and len(p) == len(set(p))
        assert set(p[1:-1]).isdisjoint(W)
        assert all(edge(x, y) not in F and y in adj[x]
                   for x, y in zip(p, p[1:]))
        ell = ceil_sqrt_ratio(1024*n*sd, sn)
        assert len(p)-1 <= ell
        trials += 1
    print(f'Improved-layer descent: {trials} actual edge-fault/vertex-fault routes.')
    test_bipartite_core_router()


def chain_h(t, m):
    # Exact cut optimization using the number selected from each clique.
    n = t*m
    dp = {(a, a): a*(m-a) for a in range(m+1) if a <= n//2}
    for _ in range(1, t):
        nd = {}
        for (total, x), c in dp.items():
            for y in range(min(m, n//2-total)+1):
                val = c+y*(m-y)+x*(m-y)+y*(m-x)
                key = (total+y, y)
                if key not in nd or val < nd[key]:
                    nd[key] = val
        dp = nd
    return min(Fraction(c, a) for (a, _), c in dp.items() if a > 0)


def chain_checks():
    ntests = 0
    for t in range(2, 13):
        for m in range(2, 9):
            h = chain_h(t, m)
            assert Fraction(m, t) <= h <= Fraction(m, t//2)
            assert 8*h*(t-1)**2 >= t*m
            ntests += 1
    print(f'Clique chains: {ntests} exact cut-DP checks; diameter=t-1 is '
          'Theta(sqrt(n/h)).')


def numeric_constants():
    count = 0
    for n in (10**24, 10**30, 10**36, 10**45, 10**60):
        for f in (1, 2, 16, 256, 4096):
            den = 4*f
            # s >= 128*n^(7/9)*f^(4/9), all in integers.
            s = integer_ceil_root(128**9 * n**7 * f**4, 9)
            if s > n-1:
                continue
            assert s**9 >= 128**9*n**7*f**4
            assert s**9 >= (4096*den)**4*n**7
            ell = ceil_sqrt_ratio(1024*n, s)
            H = ceil_sqrt(n*ell)
            r = ceil_sqrt(n)
            assert H >= r
            assert s*s >= 320*H*n*den  # b=q*s^2/(8n) >= 40H
            assert s >= 4*r*den        # q*s/2 >= 2r
            assert s*s <= 2*n*n        # q*n/4 >= b
            count += 1
    assert count > 0
    print(f'Expansion constants: {count} exact large-parameter checks.')


def grid(domains):
    V = list(product(*domains))
    E = set()
    for x in V:
        for i, D in enumerate(domains):
            for y in D:
                if y != x[i]:
                    z = list(x)
                    z[i] = y
                    E.add(edge(x, tuple(z)))
    return V, E


def factor_complete(domain):
    n = len(domain)
    if n <= 1:
        return [], []
    if n % 2:
        cc, mm = walecki(n), []
    else:
        cc, mm = even_complete_decomposition(n)
    return [[domain[i] for i in c] for c in cc], [(domain[u], domain[v]) for u, v in mm]


def product_partition(domains):
    """Actual small Hamming partitions, using checked finite torus certificates."""
    domains = [tuple(d) for d in domains]
    V, E = grid(domains)
    if not V:
        return [], []
    factor = [factor_complete(d) for d in domains]
    cycles, singles = [], []
    maxlevel = max((len(f[0]) for f in factor), default=0)
    for j in range(maxlevel):
        active = sorted((i for i, f in enumerate(factor) if len(f[0]) > j),
                        key=lambda i: len(factor[i][0][j]))
        inactive = [i for i in range(len(domains)) if i not in active]
        lengths = tuple(len(factor[i][0][j]) for i in active)
        if len(active) == 1:
            canon = [edge_set_cycle(list(range(lengths[0])))]
        elif lengths == (3, 3):
            canon = list(torus(3, 1))
        else:
            canon = certified_cycles(lengths)
        for fixed in product(*(domains[i] for i in inactive)):
            base = [None]*len(domains)
            for i, x in zip(inactive, fixed):
                base[i] = x
            def lift(x):
                v = base[:]
                if len(active) == 1:
                    x = (x,)
                for i, xi in zip(active, x):
                    v[i] = factor[i][0][j][xi]
                return tuple(v)
            cycles.extend({edge(lift(u), lift(v)) for u, v in C} for C in canon)
    active = [i for i, f in enumerate(factor) if f[1]]
    if len(active) % 2:
        j = active.pop()
        others = [i for i in range(len(domains)) if i != j]
        for fixed in product(*(domains[i] for i in others)):
            base = [None]*len(domains)
            for i, x in zip(others, fixed):
                base[i] = x
            for x, y in factor[j][1]:
                u, v = base[:], base[:]
                u[j], v[j] = x, y
                singles.append(edge(tuple(u), tuple(v)))
    assert len(active) in (0, 2), 'finite tests use at most three matching factors'
    if active:
        i, j = active
        others = [x for x in range(len(domains)) if x not in active]
        for fixed in product(*(domains[x] for x in others)):
            base = [None]*len(domains)
            for z, x in zip(others, fixed):
                base[z] = x
            for (a, b), (c, d) in product(factor[i][1], factor[j][1]):
                verts = []
                for x, y in ((a,c), (a,d), (b,d), (b,c)):
                    z = base[:]
                    z[i], z[j] = x, y
                    verts.append(tuple(z))
                cycles.append(edge_set_cycle(verts))
    check_partition(E, cycles, singles)
    assert 4*(len(cycles)+len(singles)) <= 5*len(V)
    return cycles, singles


def box_partition(sizes, box):
    domains = [tuple(range(k)) for k in sizes]
    box = [tuple(x) for x in box]
    assert all(x and set(x) <= set(d) and (len(x) == len(d) or 2*len(x) <= len(d))
               for x, d in zip(box, domains))
    V, full = grid(domains)
    Q = set(product(*box))
    clean = {e for e in full if not (set(e) & Q)}
    cyc, singles = [], []
    prefix = [tuple(d) for d in domains]
    peel_sizes = []
    for i in range(len(domains)):
        X, T = prefix[i], box[i]
        assert set(T) <= set(X)
        outside = tuple(x for x in X if x not in T)
        if outside:
            A_domains = prefix[:]
            A_domains[i] = outside
            A = set(product(*A_domains))
            cc, ss = product_partition(A_domains)
            cyc.extend(cc)
            singles.extend(ss)
            peel_sizes.append(len(A))
            others = [j for j in range(len(domains)) if j != i]
            for fixed in product(*(prefix[j] for j in others)):
                base = [None]*len(domains)
                for j, x in zip(others, fixed):
                    base[j] = x
                left, right = [], []
                for x in outside:
                    v = base[:]; v[i] = x; left.append(tuple(v))
                for x in T:
                    v = base[:]; v[i] = x
                    if tuple(v) not in Q:
                        right.append(tuple(v))
                if right:
                    cc, ss, _ = euclid_bipartite(left, right)
                    cyc.extend(edge_set_cycle(c) for c in cc)
                    singles.extend(ss)
        prefix[i] = T
    assert sum(peel_sizes) == len(V)-len(Q)
    check_partition(clean, cyc, singles)
    assert 4*(len(cyc)+len(singles)) <= 17*(len(V)-len(Q))
    return V, full, Q, cyc, singles


def box_checks():
    examples = [((4, 4), ((0, 1), (0, 1))),
                ((3, 4, 2), ((0,), (0, 2), (0,))),
                ((3, 3, 3), ((0,), (0,), (0,))),
                ((4, 3), ((0,), (0, 1, 2)))]
    rng = Random(184706)
    for sizes, box in examples:
        V, full, Q, cycles, singles = box_partition(sizes, box)
        clean = {e for e in full if not (set(e) & Q)}
        all_touching = [edge(u, v) for u, v in combinations(V, 2) if u in Q or v in Q]
        altered = {e for e in all_touching if rng.randrange(3) == 0}
        check_partition(clean | altered, cycles, singles + sorted(altered))
        outside = [v for v in V if v not in Q]
        cc, ss, _ = euclid_bipartite(sorted(Q), outside)
        internal = {edge(u, v) for u, v in combinations(sorted(Q), 2) if rng.randrange(2)}
        check_partition(clean | {edge(u, v) for u in Q for v in outside} | internal,
                        cycles + [edge_set_cycle(c) for c in cc], singles + ss + sorted(internal))
        print('Box:', sizes, 'n=', len(V), '|Q|=', len(Q),
              'clean pieces=', len(cycles)+len(singles),
              'arbitrarily altered incident edges=', len(altered))

    # A 4-connected graph with a 4-edge cut around the corrupted box.
    # Both induced sides have their actual product partitions materialized.
    import igraph as ig
    V, full, Q, cycles, singles = box_partition(
        (4, 3, 3), ((0,), tuple(range(3)), tuple(range(3))))
    internal = {e for e in full if set(e) <= Q}
    qcycles, qsingles = product_partition(((0,), range(3), range(3)))
    cross = {edge((0, a, b), (1, a, b))
             for a, b in ((0, 0), (0, 1), (0, 2), (1, 0))}
    clean = {e for e in full if not (set(e) & Q)}
    E = clean | internal | cross
    check_partition(E, cycles+qcycles, singles+qsingles+sorted(cross))
    assert len(cross) == 4 and len(Q) <= len(V)//2
    ids = {v: i for i, v in enumerate(sorted(V))}
    graph = ig.Graph(n=len(V), edges=[(ids[u], ids[v]) for u, v in E])
    assert graph.vertex_connectivity() == 4
    print('Corrupted box: n=', len(V), '|Q|=', len(Q),
          'vertex connectivity=4, cut=4, actual partition=',
          len(cycles)+len(qcycles)+len(singles)+len(qsingles)+len(cross))


def phi(n, k=4):
    return max(n-k, 0)


def small_separator(vertices, edges, k=4):
    vertices = set(vertices)
    for q in range(k):
        for S0 in combinations(sorted(vertices), q):
            S = set(S0)
            rem = vertices-S
            if len(rem) < 2:
                continue
            adj = {v: set() for v in rem}
            for a, b in edges:
                if a in rem and b in rem:
                    adj[a].add(b); adj[b].add(a)
            reached, stack = set(), [min(rem)]
            while stack:
                v = stack.pop()
                if v not in reached:
                    reached.add(v); stack.extend(adj[v]-reached)
            if reached != rem:
                return S, reached, rem-reached
    return None


def separator_peel(vertices, edges, D=2, k=4):
    # Concrete subfamily of the abstract scheme: good sets are independent,
    # and interface edges are all put into singleton pieces.  The general
    # theorem permits much larger certified families and arbitrary cycles.
    assert k >= 1 and D > 0
    vertices, edges = set(vertices), set(edges)
    n = len(vertices)
    if n <= k:
        # parts, exceptional cores, peeled mass, split count,
        # order of small leaves, sum of separator orders
        return [set(edges)], [], 0, 0, n, 0
    ordered = sorted(vertices)
    for mask in range(1, 1 << n):
        A = {ordered[i] for i in range(n) if mask >> i & 1}
        if any(a in A and b in A for a, b in edges):
            continue
        boundary = {e for e in edges if (e[0] in A) != (e[1] in A)}
        if len(boundary) <= D*len(A):
            residual = {e for e in edges if not (set(e) & A)}
            pieces, cores, mass, splits, smallmass, sepsum = separator_peel(
                vertices-A, residual, D, k)
            return [boundary]+pieces, cores, mass+len(A), splits, smallmass, sepsum
    sep = small_separator(vertices, edges, k)
    if sep is None:
        return [], [(set(vertices), set(edges))], 0, 0, 0, 0
    S, A, B = sep
    E1 = {e for e in edges if set(e) <= A|S}
    E2 = edges-E1
    assert all(set(e) <= B|S for e in E2)
    assert phi(len(A|S), k)+phi(len(B|S), k) <= phi(n, k)-1
    P1, C1, a1, s1, v1, q1 = separator_peel(A|S, E1, D, k)
    P2, C2, a2, s2, v2, q2 = separator_peel(B|S, E2, D, k)
    return P1+P2, C1+C2, a1+a2, s1+s2+1, v1+v2, q1+q2+len(S)


def separator_checks():
    graphs, nonempty_cores = 0, 0
    for k in range(1, 7):
        for D in (1, 2, 3):
            for n in range(6):
                poss = list(combinations(range(n), 2))
                for mask in range(1 << len(poss)):
                    E = {e for j, e in enumerate(poss) if mask >> j & 1}
                    parts, cores, mass, splits, smallmass, sepsum = separator_peel(
                        range(n), E, D, k)
                    counts = Counter(e for X in parts for e in X)
                    counts.update(e for _, X in cores for e in X)
                    assert set(counts) == E and all(c == 1 for c in counts.values())
                    coremass = sum(len(v) for v, _ in cores)
                    assert splits <= phi(n, k) and sepsum <= (k-1)*splits
                    assert mass + smallmass + coremass == n + sepsum
                    assert mass + smallmass + coremass <= n+(k-1)*phi(n, k) <= k*n
                    for v, ee in cores:
                        assert len(v) >= k+1 and small_separator(v, ee, k) is None
                        for r in range(1, len(v)+1):
                            for z in combinations(sorted(v), r):
                                A = set(z)
                                if all(not (a in A and b in A) for a, b in ee):
                                    boundary = sum((a in A) != (b in A) for a, b in ee)
                                    assert boundary > D*len(A)
                        nonempty_cores += 1
                    graphs += 1
    assert graphs == 1100*6*3 and nonempty_cores > 0
    # Overlapping K5 chains force several separator levels without peels.
    # Their cut vertices occur in two different terminal cores, but no edge
    # is duplicated and the duplicated order is exactly the separator sum.
    for blocks in range(2, 5):
        last, nextv, E = 0, 1, set()
        for _ in range(blocks):
            C = [last] + list(range(nextv, nextv+4))
            nextv += 4
            E.update(combinations(C, 2))
            last = C[-1]
        n = nextv
        parts, cores, mass, splits, smallmass, sepsum = separator_peel(
            range(n), E, D=2, k=4)
        counts = Counter(e for X in parts for e in X)
        counts.update(e for _, X in cores for e in X)
        assert set(counts) == E and all(c == 1 for c in counts.values())
        assert mass == smallmass == 0 and len(cores) == blocks
        assert splits == sepsum == blocks-1
        assert sum(len(v) for v, _ in cores) == 5*blocks == n+sepsum
    # Also stress the potential identity directly for all feasible sizes/cuts.
    identities = 0
    for k in range(1, 13):
        for n in range(k+1, 151):
            for q in range(k):
                for a in range(1, n-q):
                    b = n-q-a
                    assert phi(a+q, k)+phi(b+q, k) <= phi(n, k)-1
                    identities += 1
    print(f'Separator recursion: {graphs} labelled graph/parameter instances, '
          f'{nonempty_cores} exceptional leaves, {identities} potential identities; '
          'exact edge accounting.')


def strength_obstruction(k, t, sigma):
    assert k >= 4 and k & (k-1) == 0 and 4 <= sigma <= k and t >= 2
    S = list(range(sigma))
    nextv = sigma
    Ws, ys, es = [], [], set(combinations(S, 2))
    low = set()
    w = 2*k+1-sigma
    for _ in range(t):
        W = list(range(nextv, nextv+w)); nextv += w
        y = nextv; nextv += 1
        Ws.append(W); ys.append(y)
        es.update(combinations(W, 2))
        es.update(edge(x, z) for x in S for z in W)
        L = {edge(y, z) for z in W[:k]}
        low |= L; es |= L
    return nextv, es, S, Ws, ys, low


def exchange_checks():
    # Four half-Hamilton columns are an optimal exact fractional solution,
    # but no integer combination of this support gives the edge vector.
    paths = [[0, 2, 1, 4, 3, 5], [0, 2, 5, 1, 3, 4],
             [0, 3, 1, 4, 2, 5], [0, 3, 5, 1, 2, 4]]
    extra = [0, 4, 2, 5, 1, 3]
    cycles = [edge_set_cycle(p) for p in paths]
    D = edge_set_cycle(extra)
    E = {edge(x, y) for x, y in combinations(range(6), 2) if x//2 != y//2}
    assert all(len(c) == 6 for c in cycles+[D])
    membership = {e: tuple(i for i, c in enumerate(cycles) if e in c) for e in E}
    assert Counter(membership.values()) == {p: 2 for p in combinations(range(4), 2)}
    assert all(sum(e in c for c in cycles) == 2 for e in E)
    check_partition(E, [cycles[0], D])
    min_error = min(sum(abs(sum(z[i]*(e in cycles[i]) for i in range(4))-1)
                        for e in E) for z in product(range(-2, 3), repeat=4))
    assert min_error == 4
    assert all(2*(e in D) == -(e in cycles[0]) + (e in cycles[1]) +
               (e in cycles[2]) + (e in cycles[3]) for e in E)
    print('2-factor exchange: exact half-cycle LP, all six pair types, '
          'four-edge integer error, and a new two-cycle partition.')


def resilience_checks():
    from Original184Verify import exact_tau
    rng = Random(184709)
    # Deletion does not monotonically decrease the partition number.
    k5 = set(combinations(range(5), 2))
    k4 = set(combinations(range(4), 2))
    assert exact_tau(5, k5)[0] == 2 and exact_tau(5, k4)[0] == 3
    count = 0
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for _ in range(40):
            E = {e for e in pairs if rng.randrange(3)}
            R = set(rng.sample(range(n), rng.randrange(n+1)))
            touching = {e for e in E if set(e) & R}
            rest = E-touching
            deleted = {e for e in rest if rng.randrange(4) == 0}
            sub = rest-deleted
            tau_g = exact_tau(n, E)[0]
            tau_sub = exact_tau(n, sub)[0]
            tau_reservoir = exact_tau(n, touching)[0]
            assert tau_g <= tau_sub + len(deleted) + tau_reservoir
            t = len(R)
            f = 1 if t < 2 else log2(2*t)**5 * log(2*log2(2*t))**6
            assert tau_reservoir <= n+t*f
            assert tau_sub >= tau_g-(n+t*f)-len(deleted)
            count += 1
    print(f'Deletion resilience: {count} exact small-graph tests; '
          'tau(K5)=2 < tau(K4)=3.')


def complete_partition(V):
    V = list(V)
    if len(V) <= 1:
        return [], []
    if len(V) % 2:
        cs, ss = walecki(len(V)), []
    else:
        cs, ss = even_complete_decomposition(len(V))
    return [[V[x] for x in C] for C in cs], [edge(V[x], V[y]) for x, y in ss]


def strength_obstruction_checks():
    import igraph as ig
    from StrengthGlobal184Verify import strength_mincuts, level_data
    for k, t, sigma in ((4, 4, 4), (8, 8, 4), (8, 8, 5), (16, 16, 4)):
        n, E, S, Ws, ys, low = strength_obstruction(k, t, sigma)
        E = sorted(E)
        st = strength_mincuts(n, E)
        assert all(s == (k if e in low else 2*k) for e, s in zip(E, st))
        data = level_data(n, E, st)
        level = next(z for z in data if z[0] == k.bit_length()-1)
        _, ids, rank, _, children, degrees = level
        assert rank == t and {E[i] for i in ids} == low
        assert max(max(d.values()) for d in degrees.values()) == k
        groups = Counter(children)
        capacity = sum(min(size, 2*k-1) for size in groups.values())
        assert capacity == 2*k-1+t
        assert len(low) == k*t and Fraction(k*t, 2*sigma) > 0
        if k <= 8:
            g = ig.Graph(n=n, edges=E)
            assert g.vertex_connectivity() == sigma
        cycles, singles = complete_partition(S)
        for W in Ws:
            c, s = complete_partition(W); cycles += c; singles += s
            c, s, _ = euclid_bipartite(S, W); cycles += c; singles += s
        singles += sorted(low)
        from Original184Verify import check_partition as check_paths
        check_paths(set(E), cycles, singles)
        assert len(cycles)+len(singles) <= 6*n
        # A cycle can use at most sigma lobes, hence at most 2*sigma low edges.
        # Check this structural implication on random actual cycles as well.
        rng = Random(184800+k+sigma)
        adj = [set() for _ in range(n)]
        for a, b in E:
            adj[a].add(b); adj[b].add(a)
        lobe = {v:i for i, W in enumerate(Ws) for v in W+[ys[i]]}
        tested = 0
        for _ in range(2000):
            start = rng.randrange(n)
            p = [start]
            for _ in range(min(n, 40)):
                choices = list(adj[p[-1]] - set(p[1:]))
                if not choices: break
                v = rng.choice(choices)
                if v == start and len(p) >= 3:
                    ee = {edge(p[i], p[(i+1) % len(p)]) for i in range(len(p))}
                    lobes = {lobe[x] for x in p if x in lobe}
                    assert len(lobes) <= sigma
                    assert len(ee & low) <= 2*sigma
                    tested += 1
                    break
                if v in p: break
                p.append(v)
        print('Strong-child obstruction:', (k, t, sigma), 'n=', n,
              'local capacity=', capacity, 'cover lower=', Fraction(k*t, 2*sigma),
              'actual partition=', len(cycles)+len(singles), 'sample cycles=', tested)


def main():
    exhaustive_layer_checks()
    fractional_layer_checks()
    fault_routes()
    chain_checks()
    numeric_constants()
    box_checks()
    separator_checks()
    exchange_checks()
    resilience_checks()
    strength_obstruction_checks()
    print('All finite certificates passed.  These checks do not settle Erdős 184.')


if __name__ == '__main__':
    main()
