#!/usr/bin/env python3
"""Finite checks for OddEndpoint184Research.md; not proofs of asymptotics.
Run: python3 -B Submission/OddEndpoint184Verify.py
Uses NetworkX and the previous GlobalRepacking184Verify.py block constructor.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import networkx as nx
from GlobalRepacking184Verify import block_paths, block_partition, edge, path_edges, cycle_edges, walecki


def prime(q):
    return q > 1 and all(q % d for d in range(2, int(q**0.5)+1))


def exact_cycle_number(E):
    """Exhaustive cycle enumeration + exact-cover recursion, small graphs only."""
    E = sorted(E)
    idx = {e: j for j, e in enumerate(E)}
    H = nx.Graph(E)
    cycles = list(nx.simple_cycles(H))
    masks = []
    for c in cycles:
        ce = cycle_edges(c)
        assert ce <= set(E)
        masks.append(sum(1 << idx[e] for e in ce))
    through = [[] for _ in E]
    for cm in masks:
        for j in range(len(E)):
            if cm & (1 << j):
                through[j].append(cm)
    all_mask = (1 << len(E)) - 1

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        cand = [([cm for cm in through[j] if cm & mask == cm], j)
                for j in range(len(E)) if mask & (1 << j)]
        choices, _ = min(cand, key=lambda z: len(z[0]))
        if not choices:
            return 10**6
        return 1 + min(solve(mask ^ cm) for cm in choices)
    return solve(all_mask), len(cycles), solve.cache_info().currsize


def verify_blocks():
    for k in range(1, 5):
        q = 4*k+3
        p, r = block_paths(k, 1, q, 0, q-2)
        ep, er = path_edges(p), path_edges(r)
        assert ep.isdisjoint(er)
        E = ep | er
        graph = nx.Graph(E)
        assert nx.is_biconnected(graph)
        groups = [cycle_edges(c) for c in block_partition(k, 1, q, 0, q-2)]
        assert len(groups) == k+1
        assert sum(map(len, groups)) == len(E) and set().union(*groups) == E
        exact, num_cycles, states = exact_cycle_number(E)
        assert exact == k+1
        print(f'block k={k}: exact cycles={exact}, enumerated={num_cycles}, states={states}')


def construct(q):
    assert prime(q) and q % 4 == 3 and q >= 31
    k = (q-3)//4
    I = list(range(q//8 + 1, (q-1)//6 + 1))
    t = len(I)
    D = [j*i for j in (1, 2, 3) for i in I]
    assert len(set(D)) == len(D) and all(3 < d < q/2 for d in D)
    vertices = set(range(1, q))
    red, blue, owner = [], [], {}
    indep = []
    group_edges = defaultdict(set)

    def add(path, color, group):
        pe = path_edges(path)
        assert len(pe) == len(path)-1
        assert not (set(owner) & pe)
        for e in pe:
            owner[e] = group
        group_edges[group] |= pe
        (red if color == 'R' else blue).append(path)

    for z, i in enumerate(I):
        a, b = q+2*z, q+2*z+1
        vertices.update((a,b))
        p, r = block_paths(k, i, q, a, b)
        add(p, 'R', ('hard', i))
        add(r, 'B', ('hard', i))
        assert set(p[1:-1]) == set(r[1:-1]) == set(range(1,q)) - {(-i)%q,(-2*i)%q}
        parts = [cycle_edges(c) for c in block_partition(k, i, q, a, b)]
        assert len(parts) == k+1
        assert sum(map(len, parts)) == len(group_edges[('hard', i)])
        assert set().union(*parts) == group_edges[('hard', i)]
        indep.extend(parts)

    for u in range(1, q, 2):
        v, w = u+1, (u+3) % q
        assert w in range(1,q) and len({u,v,w}) == 3
        add([u,v], 'R', ('tri',u))
        add([u,w,v], 'B', ('tri',u))
        assert group_edges[('tri',u)] == cycle_edges([u,v,w])
        indep.append(group_edges[('tri',u)])

    assert set(v for p in red for v in p) == vertices
    assert set(v for p in blue for v in p) == vertices
    for family in (red,blue):
        endpoints = Counter(v for p in family for v in (p[0],p[-1]))
        assert set(endpoints) == vertices and set(endpoints.values()) == {1}
    match_r = {edge(p[0],p[-1]) for p in red}
    match_b = {edge(p[0],p[-1]) for p in blue}
    assert match_r == match_b and len(match_r)*2 == len(vertices)
    assert len(red) == len(blue) == len(vertices)//2
    color_edges = [set().union(*(path_edges(p) for p in F)) for F in (red,blue)]
    assert color_edges[0].isdisjoint(color_edges[1])
    for CE in color_edges:
        deg = Counter(v for e in CE for v in e)
        assert set(deg) == vertices and all(d%2 for d in deg.values())
    assert sum(map(len, indep)) == len(owner)
    assert set().union(*indep) == set(owner)
    G = nx.Graph()
    G.add_nodes_from(vertices)
    G.add_edges_from(owner)
    assert all(d%2 == 0 for _,d in G.degree())
    assert nx.is_biconnected(G)
    core = G.subgraph(range(1,q))
    delta = min(dict(core.degree()).values())
    assert delta >= 4*t-12
    if q >= 397:
        assert 8*delta >= q-1
    assert len(indep) == t*(k+1)+(q-1)//2
    assert len(owner) == t*(2*q-4)+3*(q-1)//2
    print(f'overlay q={q}: n={len(vertices)} edges={len(owner)} colors=2 '
          f'paths/color={len(red)} hard-pairs={t} '
          f'independent-cycles={len(indep)} core-delta={delta}')
    return G, owner, len(indep)


def longest_dfs_cycle(adj):
    """A deterministic long DFS-back-edge cycle, not necessarily longest."""
    visited = set()
    active = {}
    best = []
    for start in sorted(adj):
        if start in visited or not adj[start]:
            continue
        visited.add(start)
        active[start] = 0
        stack = [start]
        iters = [iter(sorted(adj[start]))]
        while stack:
            try:
                nxt = next(iters[-1])
            except StopIteration:
                active.pop(stack.pop())
                iters.pop()
                continue
            if len(stack) > 1 and nxt == stack[-2]:
                continue
            if nxt not in visited:
                visited.add(nxt)
                active[nxt] = len(stack)
                stack.append(nxt)
                iters.append(iter(sorted(adj[nxt])))
            elif nxt in active:
                j = active[nxt]
                if len(stack)-j > len(best) and len(stack)-j >= 3:
                    best = stack[j:].copy()
    return best


def test_global_repacking(G, owner, separated):
    adj = {v:set(G[v]) for v in G}
    cycles = []
    while any(adj.values()):
        c = longest_dfs_cycle(adj)
        assert c, 'even nonempty graph must contain a cycle'
        E = cycle_edges(c)
        cycles.append(E)
        for u,v in E:
            assert v in adj[u] and u in adj[v]
            adj[u].remove(v); adj[v].remove(u)
    assert set().union(*cycles) == set(owner)
    assert sum(map(len, cycles)) == len(owner)
    mixed = sum(len({owner[e] for e in C}) > 1 for C in cycles)
    assert len(cycles) < separated and mixed > 0
    print(f'  explicit DFS repacking: cycles={len(cycles)}, mixed={mixed}; '
          f'any local-pair sequence from independent partition needs >= '
          f'{separated-len(cycles)} switches')


def all_perfect_matchings(G):
    @lru_cache(None)
    def recur(remaining):
        if not remaining:
            return ((),)
        R = set(remaining)
        u = min(R, key=lambda x: (len(R & set(G[x])), x))
        out = []
        for v in sorted(R & set(G[u])):
            for rest in recur(tuple(sorted(R-{u,v}))):
                out.append((edge(u,v),)+rest)
        return tuple(out)
    return recur(tuple(sorted(G)))


def verify_petals(m):
    assert m % 2 == 1 and m >= 3
    core = set(range(m))
    G = nx.complete_graph(m)
    petal_cycles = []
    for v in range(m):
        a,b,c = m+3*v, m+3*v+1, m+3*v+2
        E = cycle_edges([v,a,b,c])
        G.add_edges_from(E)
        petal_cycles.append(E)
    assert len(G) == 4*m and all(d%2 == 0 for _,d in G.degree())
    Ms = all_perfect_matchings(G)
    assert len(Ms) == 2**m
    core_edges = {edge(u,v) for u,v in combinations(range(m),2)}
    for M in Ms:
        assert len(M) == len(G)//2 and set(M).isdisjoint(core_edges)
        assert set(v for e in M for v in e) == set(G)
        H = G.copy(); H.remove_edges_from(M)
        assert all(d%2 == 1 for _,d in H.degree())
    cycles = [cycle_edges(c) for c in nx.simple_cycles(G)]
    for C in cycles:
        if C & core_edges:
            assert C <= core_edges
        else:
            assert any(C == P for P in petal_cycles)
    walecki_parts = [cycle_edges(c) for c in walecki(m)]
    assert set().union(*walecki_parts) == core_edges
    assert sum(map(len, walecki_parts)) == len(core_edges)
    assert len(walecki_parts) == (m-1)//2
    print(f'petals m={m}: matchings={len(Ms)}, simple cycles={len(cycles)}, '
          f'forced blue-only pieces >= {(m-1)//2}, exact tau={(m-1)//2+m}')



def verify_switch_delta():
    """Exhaustively test the one-switch circuit-count invariant on K5."""
    G = nx.complete_graph(5)
    neighbors = {v: sorted(G[v]) for v in G}
    pairings = (((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)))
    E = {edge(u,v) for u,v in G.edges()}
    def count(config):
        aux = nx.Graph()
        aux.add_nodes_from(E)
        for v, choice in enumerate(config):
            inc = [edge(v,u) for u in neighbors[v]]
            for a,b in pairings[choice]:
                aux.add_edge(inc[a], inc[b])
        assert all(d == 2 for _,d in aux.degree())
        return nx.number_connected_components(aux)
    dist = Counter()
    for config in product(range(3), repeat=5):
        before = count(config)
        for v in range(5):
            for j in range(3):
                if j != config[v]:
                    test = list(config); test[v] = j
                    delta = count(test)-before
                    assert abs(delta) <= 1
                    dist[delta] += 1
    print(f'K5 one-switch audit: delta counts {dict(sorted(dist.items()))}')


def verify_quadratic_bad_partition(d):
    """All affine F_3^d lines partition the complete graph into triangles."""
    m = 3**d
    def third(x,y):
        out = 0; place = 1
        for _ in range(d):
            out += ((-(x % 3)-(y % 3)) % 3)*place
            x //= 3; y //= 3; place *= 3
        return out
    lines = set()
    for x,y in combinations(range(m),2):
        z = third(x,y)
        assert len({x,y,z}) == 3
        lines.add(tuple(sorted((x,y,z))))
    assert len(lines) == m*(m-1)//6
    core_parts = [cycle_edges(list(L)) for L in lines]
    core_edges = {edge(u,v) for u,v in combinations(range(m),2)}
    assert set().union(*core_parts) == core_edges
    assert sum(map(len, core_parts)) == len(core_edges)
    G = nx.complete_graph(m)
    red = set(); petals = []
    for v in range(m):
        a,b,c = m+3*v,m+3*v+1,m+3*v+2
        E = cycle_edges([v,a,b,c]); petals.append(E)
        G.add_edges_from(E)
        red.update((edge(v,a), edge(b,c)))
    assert set(v for e in red for v in e) == set(G)
    assert len(red) == len(G)//2
    assert all(d%2 == 0 for _,d in G.degree())
    H = G.copy(); H.remove_edges_from(red)
    assert all(d%2 == 1 for _,d in H.degree())
    pieces = core_parts + petals
    assert set().union(*pieces) == {edge(u,v) for u,v in G.edges()}
    assert sum(map(len,pieces)) == G.number_of_edges()
    # Core triangles are blue; each alternating petal has four color changes.
    assert all(E.isdisjoint(red) for E in core_parts)
    assert all(len(E & red) == 2 for E in petals)
    assert len(walecki(m)) + m == (m-1)//2+m
    print(f'affine m={m}: quadratic pieces={len(pieces)}, '
          f'color changes={4*m}=n, alternative cycles={(m-1)//2+m}')


def main():
    verify_blocks()
    for q in (31, 43, 67, 103, 199, 419, 1019):
        G, owner, sep = construct(q)
        if q in (31,67,103,199,419,1019):
            test_global_repacking(G, owner, sep)
    for m in (3,5,7):
        verify_petals(m)
    verify_switch_delta()
    for d in (2,3,4):
        verify_quadratic_bad_partition(d)
    print('all finite checks passed')

if __name__ == '__main__':
    main()
