#!/usr/bin/env python3
"""Finite certificate and arithmetic checks for OverlapDense184Research.md.

These are sanity checks, not proofs of the asymptotic claims.  The script uses
NetworkX, NumPy for finite spectral checks, a fixed random seed, and an
explicit small repair certificate.  It never edits the Lean specification.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from math import comb, log2, sqrt
from random import Random
import networkx as nx
import numpy as np

RNG = Random(184031)


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def clique_edges(B):
    return {edge(u, v) for u, v in combinations(sorted(B), 2)}


def hypergraph_graph(blocks, vertices=None):
    """Build the shadow; reject repeated point-pairs and short blocks."""
    G = nx.Graph()
    if vertices is not None:
        G.add_nodes_from(vertices)
    owner = {}
    for i, block in enumerate(blocks):
        assert len(block) >= 2
        for e in clique_edges(block):
            assert e not in owner, (e, owner[e], i)
            owner[e] = i
            G.add_edge(*e)
    return G, owner


def is_berge_triangle_free(G, owner):
    """In a linear system all shadow triangles must lie in one block."""
    for a in G:
        neighbors = list(G[a])
        for b, c in combinations(neighbors, 2):
            if G.has_edge(b, c):
                if len({owner[edge(a, b)], owner[edge(a, c)],
                        owner[edge(b, c)]}) != 1:
                    return False
    return True


def overlap_I(blocks, U):
    return sum(max(0, len(B & U) - 1) for B in blocks)


def hamming(k, r):
    coords = list(product(range(k), repeat=r))
    ids = {x: i for i, x in enumerate(coords)}
    blocks = []
    for j in range(r):
        others = [i for i in range(r) if i != j]
        for values in product(range(k), repeat=r-1):
            z = [0] * r
            for i, value in zip(others, values):
                z[i] = value
            line = []
            for a in range(k):
                z[j] = a
                line.append(ids[tuple(z)])
            blocks.append(frozenset(line))
    return coords, ids, blocks


def shadow_neighbors(G, S):
    return set().union(*(set(G[v]) for v in S)) - S if S else set()


def test_all_small_partial_spaces():
    """Exhaust every linear system on five points with blocks of sizes 2--4."""
    n = 5
    candidates = [frozenset(B) for k in (2, 3, 4)
                  for B in combinations(range(n), k)]
    pairs = list(combinations(range(n), 2))
    pair_index = {e: i for i, e in enumerate(pairs)}
    bmasks = []
    for B in candidates:
        mask = 0
        for e in clique_edges(B):
            mask |= 1 << pair_index[e]
        bmasks.append(mask)
    space_count = subset_count = 0

    def visit(i, used, selected):
        nonlocal space_count, subset_count
        if i < len(candidates):
            visit(i+1, used, selected)
            if not (used & bmasks[i]):
                selected.append(candidates[i])
                visit(i+1, used | bmasks[i], selected)
                selected.pop()
            return
        space_count += 1
        # Every possible local graph on a block of order <= 4 is (1/2,1)
        # sparse.  It is enough to check the full shadow here.
        for m in range(1, 1 << n):
            U = {v for v in range(n) if m >> v & 1}
            u = len(U)
            ts = [len(B & U) for B in selected]
            ts = [t for t in ts if t >= 2]
            I = sum(t-1 for t in ts)
            E = sum(comb(t, 2) for t in ts)
            assert sum(t*(t-1) for t in ts) <= u*(u-1)
            assert sum(t*t for t in ts) <= 2*u*u
            assert sum(ts) <= 2*I
            # I <= 2 u^(3/2); for epsilon=delta=1/2 and gamma=1
            # the theorem gives E <= 2 sqrt(2) u^(7/4).
            assert I*I <= 4*u**3
            assert E**4 <= 64*u**7
            subset_count += 1

    visit(0, 0, [])
    print(f"arbitrary small partial linear spaces: {space_count} systems, "
          f"{subset_count} vertex subsets")


def affine_lines_3(d):
    V = list(product(range(3), repeat=d))
    ids = {v: i for i, v in enumerate(V)}
    blocks = set()
    for x in V:
        for direction in V:
            if not any(direction):
                continue
            B = frozenset(ids[tuple((x[i]+a*direction[i]) % 3
                                    for i in range(d))] for a in range(3))
            blocks.add(B)
    return V, sorted(blocks, key=lambda b: tuple(sorted(b)))


def check_regular_posa_sets(blocks, G, r, k, Usets):
    assert all(len(B) == k for B in blocks)
    assert all(G.degree(v) == r*(k-1) for v in G)
    D = (r-1)*(k-1)
    mu = max(len((set(G[x]) & set(G[y])) - B)
             for B in blocks for x, y in combinations(B, 2))
    checked = 0
    for S in Usets:
        if not S:
            continue
        N = shadow_neighbors(G, S)
        if len(N) > 2*len(S):
            continue
        U = S | N
        a = max(len(B & S) for B in blocks)
        assert 3*a >= k
        if D:
            assert (len(U)-k)*(D+mu*(a-1)) >= a*D*D
        checked += 1
    return mu, checked


def all_sets(V):
    V = list(V)
    for m in range(1, 1 << len(V)):
        yield {V[i] for i in range(len(V)) if m >> i & 1}


def test_designs_and_hamming():
    # Fano plane: the 7 nonzero vectors of F_2^3 and their 7 lines.
    V = list(range(1,8))
    fano = sorted({frozenset((a,b,a ^ b)) for a,b in combinations(V,2)},
                  key=lambda b: tuple(sorted(b)))
    F, _ = hypergraph_graph(fano, V)
    assert len(fano) == 7 and F.number_of_edges() == comb(7,2)
    mu, checks = check_regular_posa_sets(fano,F,3,3,all_sets(F))
    assert mu == 4
    print(f"Fano projective plane: n=7, blocks=7, mu={mu}, "
          f"checked Posa sets={checks}")
    # Affine STS(9) and STS(27): the point-shadow is complete even though
    # the original block supports overlap many times.
    for d in (2, 3):
        V, blocks = affine_lines_3(d)
        G, _ = hypergraph_graph(blocks, range(len(V)))
        n = len(V)
        assert G.number_of_edges() == comb(n, 2)
        assert len(blocks) == n*(n-1)//6
        assert overlap_I(blocks, set(G)) == n*(n-1)//3
        r = (n-1)//2
        sets = all_sets(G) if n <= 9 else [set(RNG.sample(list(G), RNG.randrange(1,n+1)))
                                          for _ in range(1000)]
        mu, checks = check_regular_posa_sets(blocks, G, r, 3, sets)
        assert mu == n-3
        assert nx.is_connected(G)
        print(f"affine 2-design d={d}: n={n}, blocks={len(blocks)}, "
              f"mu={mu}, checked Posa sets={checks}")

    for k, r in ((3, 2), (3, 3), (5, 2)):
        V, _, blocks = hamming(k, r)
        G, owner = hypergraph_graph(blocks, range(len(V)))
        assert is_berge_triangle_free(G, owner)
        sets = list(all_sets(G)) if len(V) <= 9 else [
            set(RNG.sample(list(G), RNG.randrange(1,len(G)+1)))
            for _ in range(2000)]
        for U in sets:
            u = len(U)
            assert overlap_I(blocks, U) <= .5*u*log2(u) + 1e-9
        mu, checked = check_regular_posa_sets(blocks, G, r, k, sets)
        assert mu == 0
        print(f"Hamming k={k}, r={r}: n={len(V)}, mu=0, "
              f"profile sets={len(sets)}, Posa sets={checked}")


def test_high_girth_and_packing():
    # Seven 3-blocks whose incidence structure is a loose 7-cycle.
    blocks = [frozenset((i,(i+1)%7,7+i)) for i in range(7)]
    shadow, owner = hypergraph_graph(blocks, range(14))
    assert is_berge_triangle_free(shadow,owner)
    I_checks = 0
    for U in all_sets(shadow):
        I = overlap_I(blocks,U)
        assert I*I <= len(U)**3
        I_checks += 1
    R = nx.Graph(); R.add_nodes_from(shadow)
    for i in range(7):
        R.add_edge(i,(i+1)%7); R.add_edge(i,7+i)
    assert R.number_of_edges() == 14
    assert all(len(set(R[a]) & set(R[b])) <= 1
               for a,b in combinations(R,2))
    assert min(map(len,nx.simple_cycles(R))) == 7
    # Construct the independent k-partition by the actual improving swap.
    totalswaps = 0
    for k in (3,4,5):
        degree_bound = 2; parts = k*degree_bound+2
        Q = parts*k
        F = nx.cycle_graph(Q)
        order = list(F); RNG.shuffle(order)
        groups = [order[k*i:k*(i+1)] for i in range(parts)]
        def violations():
            return sum(F.has_edge(a,b) for B in groups for a,b in combinations(B,2))
        while violations():
            old = violations()
            A = next(B for B in groups if any(F.has_edge(a,b)
                                                for a,b in combinations(B,2)))
            u = next(a for a,b in combinations(A,2) if F.has_edge(a,b))
            B = next(B for B in groups if B is not A and
                     not any(F.has_edge(a,b) for a in A for b in B))
            w = B[0]; A[A.index(u)] = w; B[0] = u
            assert violations() < old
            totalswaps += 1
        assert all(len(B)==k and not any(F.has_edge(a,b)
                                         for a,b in combinations(B,2)) for B in groups)
    print(f"Berge-girth control: {I_checks} subsets; forest union girth 7; "
          f"independent-set packing used {totalswaps} verified swaps")


def test_arbitrary_residual_posa():
    _, _, blocks = hamming(3, 2)
    original, _ = hypergraph_graph(blocks, range(9))
    tested = set_count = 0
    for _ in range(70):
        G = original.copy()
        G.remove_edges_from(e for e in list(G.edges()) if RNG.random() < .22)
        d = min(dict(G.degree()).values())
        if d < 2:
            continue
        # This test enumerates actual cycles rather than just verifying the
        # algebraic boundary inequalities.
        C = max((len(c) for c in nx.simple_cycles(G)), default=0)
        assert C >= 3
        assert 5*2*C >= d*(d-3+2)
        for S in all_sets(G):
            N = shadow_neighbors(G, S)
            if len(N) > 2*len(S):
                continue
            a = max(len(B & S) for B in blocks)
            assert 3*2*a >= d+2
            assert len(S | N) >= a*(d-3+2)
            set_count += 1
        tested += 1
    print(f"arbitrary edge-deleted shadows: {tested} residual graphs, "
          f"{set_count} small-boundary sets; exact cycle lengths checked")


def test_actual_high_scale_peeling():
    # Sixteen cap directions in F_3^5: first coordinate 1, followed by a
    # binary 4-vector.  Three distinct directions have no linear relation
    # with nonzero F_3 coefficients, so there is no Berge triangle.
    k, r = 3, 16
    V = list(product(range(3),repeat=5)); ids = {x:i for i,x in enumerate(V)}
    directions = [(1,)+z for z in product(range(2),repeat=4)]
    blocks = set()
    for v in V:
        for a in directions:
            blocks.add(frozenset(ids[tuple((v[i]+j*a[i])%3 for i in range(5))]
                                 for j in range(3)))
    G,owner = hypergraph_graph(list(blocks),range(len(V)))
    assert len(V)==243 and len(blocks)==1296
    assert all(d==32 for _,d in G.degree())
    assert is_berge_triangle_free(G,owner)
    n = len(V); phases = set(); cycles = 0
    while 2*G.number_of_edges() >= 4*(k-1)*n:
        m = G.number_of_edges(); D = 2*m/n
        j = 0
        while D >= 8*2**(j+1): j += 1
        phases.add(j)
        h = (m+n-1)//n
        core = nx.k_core(G,k=h)
        assert len(core) > 0 and min(dict(core.degree()).values()) >= h
        path = [next(iter(core))]; visited = {path[0]}
        while True:
            new = next((v for v in core[path[-1]] if v not in visited),None)
            if new is None: break
            visited.add(new); path.append(new)
        idx = {v:i for i,v in enumerate(path)}
        start = min(idx[v] for v in core[path[-1]])
        C = path[start:]
        es = cycle_edges(C)
        assert es <= {edge(a,b) for a,b in G.edges()}
        assert len(es) > k and len(es)*40*r*n*n >= 4*m*m
        G.remove_edges_from(es); cycles += 1
    assert cycles <= 20*r*n/(k-1) and phases == {0,1,2}
    print(f"actual hereditary high-scale peeling: {cycles} mixed cycles, "
          f"phases {sorted(phases)}, final m={G.number_of_edges()} on n={n}")


def odd_complete_cycles(k):
    assert k >= 3 and k % 2 == 1
    m, q, inf = (k-1)//2, k-1, k-1
    result = []
    for j in range(m):
        c = [inf, j]
        for h in range(1, m):
            c += [(j-h) % q, (j+h) % q]
        c.append((j-m) % q)
        result.append(c)
    return result


def cycle_edges(C):
    assert len(C) >= 3 and len(C) == len(set(C))
    return {edge(C[i], C[(i+1) % len(C)]) for i in range(len(C))}


def check_simple_cycle(es):
    H = nx.Graph()
    H.add_edges_from(es)
    assert len(es) >= 3 and nx.is_connected(H)
    assert all(d == 2 for _, d in H.degree()) and H.number_of_nodes() == len(es)


def torus(k):
    H = {edge((i,j), ((i+1) % k,j)) for i in range(k) for j in range(k)}
    V = {edge((i,j), (i,(j+1) % k)) for i in range(k) for j in range(k)}
    initial = H | V
    assert not H & V
    for i in range(k-1):
        hh = {edge((i,i),(i+1,i)), edge((i,i+1),(i+1,i+1))}
        vv = {edge((i,i),(i,i+1)), edge((i+1,i),(i+1,i+1))}
        assert hh <= H and vv <= V
        H = (H-hh) | vv
        V = (V-vv) | hh
    assert not H & V and H | V == initial
    check_simple_cycle(H); check_simple_cycle(V)
    return H, V


def product_partition(k, r):
    assert k % 2 == 1 and r % 2 == 0
    V, ids, blocks = hamming(k, r)
    G, _ = hypergraph_graph(blocks, range(len(V)))
    factors = odd_complete_cycles(k)
    assert set().union(*(cycle_edges(c) for c in factors)) == set(combinations(range(k), 2))
    pieces = []
    for j in range(0, r, 2):
        others = [i for i in range(r) if i not in (j, j+1)]
        for vals in product(range(k), repeat=r-2):
            base = [0]*r
            for i, v in zip(others, vals):
                base[i] = v
            for factor in factors:
                for torus_cycle in torus(k):
                    lifted = set()
                    for (a,b), (c,d) in torus_cycle:
                        x, y = base.copy(), base.copy()
                        x[j], x[j+1] = factor[a], factor[b]
                        y[j], y[j+1] = factor[c], factor[d]
                        lifted.add(edge(ids[tuple(x)], ids[tuple(y)]))
                    check_simple_cycle(lifted)
                    assert len(lifted) == k*k
                    pieces.append(lifted)
    union = set().union(*pieces) if pieces else set()
    assert union == {edge(a,b) for a,b in G.edges()}
    assert sum(map(len,pieces)) == len(union)
    assert len(pieces) == r*(k-1)*len(V)//(2*k*k)
    return pieces


def multipartite_factors(t):
    parts = odd_complete_cycles(t)
    all_cycles = []
    for groups in parts:
        for j in range(t):
            es = set()
            for i in range(t):
                shift = (j+1) % t if i == t-1 else j
                for a in range(t):
                    v = groups[i]*t+a
                    w = groups[(i+1)%t]*t+(a+shift)%t
                    es.add(edge(v,w))
            check_simple_cycle(es)
            assert len(es) == t*t
            all_cycles.append(es)
    union = set().union(*all_cycles)
    expected = {edge(a,b) for a,b in combinations(range(t*t),2)
                if a//t != b//t}
    assert union == expected
    assert sum(map(len, all_cycles)) == len(expected)
    assert len(all_cycles) == t*(t-1)//2
    return all_cycles


def test_product_and_multipartite():
    for k,r in ((3,4),(5,4)):
        pcs = product_partition(k,r)
        print(f"Hamming product k={k}, r={r}: {len(pcs)} disjoint cycles "
              f"of length {k*k}")
    # The cyclic lift gives t Hamilton cycles for each group Hamilton
    # cycle, and therefore a Hamilton decomposition of K_{t x t}.
    for t in (3,5,7):
        all_cycles = multipartite_factors(t)
        print(f"complete {t}-partite graph with parts {t}: "
              f"{len(all_cycles)} Hamilton cycles verified")
    # A literal finite two-coordinate instance of the nested-scale
    # construction, including the actual edge-disjoint residual cycles.
    t, k = 3, 9
    factors = multipartite_factors(t)
    complement = []
    for F in factors:
        H = nx.Graph(); H.add_edges_from(F)
        order = nx.cycle_basis(H)[0]
        assert cycle_edges(order) == F
        for C in torus(k):
            es = {edge((order[a],order[b]),(order[c],order[d]))
                  for (a,b),(c,d) in C}
            check_simple_cycle(es)
            complement.append(es)
    residual = []
    for a,b in product(range(t),repeat=2):
        for C in torus(t):
            es = {edge((a*t+x,b*t+y),(a*t+z,b*t+w))
                  for (x,y),(z,w) in C}
            check_simple_cycle(es)
            residual.append(es)
    all_es = set().union(*(complement+residual))
    X = nx.cartesian_product(nx.complete_graph(k), nx.complete_graph(k))
    assert all_es == {edge(a,b) for a,b in X.edges()}
    assert sum(map(len,complement+residual)) == len(all_es)
    assert len(complement) == 6 and len(residual) == 18
    print("nested-scale 2D control: 6 length-81 complement cycles and "
          "18 length-9 residual cycles, exact edge partition")


# Small k=3,r=4 analogue of the large regular two-port repair.  The 14
# blocks are an exact cover of the 40 deficient vertices plus the two hubs;
# each pair of nonhub points in a block has Hamming distance at least 3.
REPAIR = [(0,18,33),(1,27,32),(2,11,26),(3,10,39),(4,19,40),
          (5,28,37),(6,23,38),(7,14,25),(8,17,34),(9,22,24),
          (12,16,41),(13,21,30),(15,29,36),(20,31,35)]


def small_two_port_cell():
    k, r = 3, 4
    V, ids, lines = hamming(k, r)
    centers = [(a,b,(a+b)%3,(a+2*b)%3)
               for a in range(3) for b in range(3)][:5]
    assert all(sum(x != y for x,y in zip(a,b)) >= 3
               for a,b in combinations(centers,2))
    D = []
    for c in centers:
        for i in range(r):
            for x in range(k):
                if x != c[i]:
                    v = list(c); v[i] = x
                    D.append(tuple(v))
    assert len(D) == len(set(D)) == 40
    P = [ids[x] for x in D] + [81,82]
    assert sorted(x for B in REPAIR for x in B) == list(range(42))
    repaired = [frozenset(P[i] for i in B) for B in REPAIR]
    assert not any({81,82} <= B for B in repaired)
    for B in repaired:
        for a,b in combinations(B-{81,82},2):
            assert sum(x != y for x,y in zip(V[a],V[b])) >= 3
    deleted = {ids[c] for c in centers}
    old = [B for B in lines if B.isdisjoint(deleted)]
    assert len(lines)-len(old) == len(centers)*r
    vertices = (set(range(len(V))) - deleted) | {81,82}
    blocks = old + repaired
    G, owner = hypergraph_graph(blocks, vertices)
    assert is_berge_triangle_free(G, owner)
    incidence = {v:sum(v in B for B in blocks) for v in vertices}
    assert incidence[81] == incidence[82] == 1
    assert all(incidence[v] == 4 for v in vertices-{81,82})
    assert all(G.degree(v) == (2 if v in {81,82} else 8) for v in vertices)
    assert nx.is_biconnected(G)
    assert nx.is_biconnected(G.subgraph(vertices-{81,82}))
    return V, lines, deleted, old, repaired, G


def test_two_hub_repair():
    V, lines, deleted, old, repaired, cell = small_two_port_cell()
    private = sorted(set(range(len(V)))-deleted)
    m, copies = len(private), 4
    blocks = []
    for i in range(copies):
        mapping = {81:0, 82:1}
        mapping.update({x:2+i*m+j for j,x in enumerate(private)})
        blocks += [frozenset(mapping[x] for x in B) for B in old+repaired]
    N = 2+copies*m
    G, owner = hypergraph_graph(blocks, range(N))
    assert N == 306 and len(blocks) == 408
    assert all(d == 8 for _,d in G.degree())
    assert all(sum(v in B for B in blocks) == 4 for v in G)
    assert not G.has_edge(0,1) and nx.is_biconnected(G)
    assert is_berge_triangle_free(G, owner)
    H = G.copy(); H.remove_nodes_from((0,1))
    assert sorted(map(len,nx.connected_components(H))) == [m]*copies
    # The two hubs have only 16 incident edges, so at most 8 paths can
    # connect the 152 distinct terminal pairs obtained by pairing cells.
    assert copies*m//2 == 152 and (G.degree(0)+G.degree(1))//2 == 8
    posa_sets = 0
    for _ in range(1500):
        sz = RNG.randrange(N+1)
        U = set(RNG.sample(range(N),sz))
        if U:
            assert overlap_I(blocks,U) <= .5*sz*log2(sz)+sz+1e-9
            Bnd = shadow_neighbors(G,U)
            if len(Bnd) <= 2*len(U):
                a = max(len(B & U) for B in blocks)
                assert 3*a >= 3
                assert len(U | Bnd) >= 3+6*a
                posa_sets += 1
    assert posa_sets > 0

    # Actual product cycles versus all deleted old-line edges and repairs.
    pieces = product_partition(3,4)
    old_edges = set().union(*(clique_edges(B) for B in old))
    repair_edges = set().union(*(clique_edges(B) for B in repaired))
    kept = [C for C in pieces if C <= old_edges]
    represented = set().union(*kept) if kept else set()
    singleton_edges = (old_edges-represented) | repair_edges
    assert represented.isdisjoint(singleton_edges)
    assert represented | singleton_edges == {edge(a,b) for a,b in cell.edges()}
    assert all(d % 2 == 0 for _,d in cell.degree())
    R = nx.Graph(); R.add_edges_from(singleton_edges)
    assert all(d % 2 == 0 for _,d in R.degree())
    cycles = []
    while R.number_of_edges():
        c = nx.find_cycle(R)
        es = {edge(a,b) for a,b in c}
        check_simple_cycle(es)
        cycles.append(es); R.remove_edges_from(es)
    assert len(cycles) <= len(singleton_edges)//3
    assert set().union(*cycles) == singleton_edges
    cell_count = len(kept)+len(cycles)
    assert copies*cell_count < N
    print(f"regular two-hub fixture: n={N}, clique-degree=4, graph-degree=8, "
          f"four 76-vertex interiors; {cell_count} cycles/cell, "
          f"{copies*cell_count} globally; {posa_sets} boundary sets")


def test_resolvable_line_obstruction():
    for k in (3,5,7):
        # k copies of K_{k,k} minus one edge, reattached to two hubs.
        B = nx.Graph(); x,y = 0,1
        left, right = {x}, {y}
        ports = []
        interiors = []
        for i in range(k):
            L = [2+2*k*i+j for j in range(k)]
            R = [2+2*k*i+k+j for j in range(k)]
            left.update(L); right.update(R)
            for a in L:
                for b in R:
                    if (a,b) != (L[0],R[0]):
                        B.add_edge(a,b)
            B.add_edge(x,R[0]); B.add_edge(y,L[0])
            ports.append((edge(x,R[0]),edge(y,L[0])))
            interiors.append({edge(a,b) for a in L for b in R
                              if (a,b) != (L[0],R[0])})
        assert set(B) == left | right and nx.is_bipartite(B)
        assert all(d == k for _,d in B.degree()) and nx.is_biconnected(B)
        points = sorted(edge(a,b) for a,b in B.edges())
        idx = {e:i for i,e in enumerate(points)}
        blocks = [frozenset(idx[edge(v,w)] for w in B[v]) for v in B]
        G, owner = hypergraph_graph(blocks, range(len(points)))
        assert is_berge_triangle_free(G, owner)
        assert len(points) == k*(k*k+1)
        assert all(d == 2*(k-1) for _,d in G.degree())
        for i in range(k):
            a,b = map(idx.get,ports[i])
            P = {idx[e] for e in interiors[i]}
            assert not G.has_edge(a,b)
            outside = set(G)-P-{a,b}
            assert all(not G.has_edge(u,v) for u in P for v in outside)
        # Any Hamilton cycle would choose a perfect matching in the hub
        # K_k, impossible for odd k.  Count the direct clique cycles.
        assert k % 2 == 1
        count = len(B)*(k-1)//2
        assert count == (k*k+1)*(k-1) < len(G)
        print(f"two resolvable clique classes k={k}: n={len(G)}, "
              f"odd-hub parity forbids Hamilton cycle; {count} clique cycles")


def test_asymptotic_arithmetic():
    for k in range(13,102,2):
        r = k-1; s = 2*k**4-2; n0 = k**r
        delta2 = r*(k-1)+comb(r,2)*(k-1)**2
        Q = s*r*r+2
        assert Q % k == 0
        q = Q//k
        assert s*(1+delta2) < n0
        assert q > k*delta2+1
        f = s*r*comb(k,2)
        assert f <= k**7
        assert q*comb(k,2) <= k**7
        assert k**9 + k**7 + s < n0//2
        assert (k-1)*(k-9) > k
        assert r*(n0-s)+2 > 2*r*r
        # Counts for the embedded smaller Hamming remainder, t odd.
    for t in range(3,50,2):
        k = t*t; r = k-1; s = t-1
        assert r % 2 == s % 2 == (r-s) % 2 == 0
        assert (r-s)*(k-1)+s*(k-t) == (k-1)**2-(t-1)**2
        assert (t-1)**2 < 4*(k-1)
    print("symbolic construction inequalities: all odd k=13..101 and "
          "nested odd t=3..49")


def block_intersection_graph(blocks):
    H = nx.Graph()
    H.add_nodes_from(range(len(blocks)))
    for i, j in combinations(range(len(blocks)), 2):
        shared = blocks[i] & blocks[j]
        assert len(shared) <= 1
        if shared:
            H.add_edge(i, j)
    return H


def exact_block_expansion(H):
    """Exact normalized expansion for small regular block graphs."""
    b = len(H)
    assert 2 <= b <= 16 and set(H) == set(range(b))
    D = H.degree(0)
    assert D > 0 and all(d == D for _, d in H.degree())
    masks = [sum(1 << y for y in H[x]) for x in range(b)]
    ans = Fraction(1)
    for m in range(1, 1 << b):
        sz = m.bit_count()
        if sz > b // 2:
            continue
        cut = sum((masks[i] & ~m).bit_count()
                  for i in range(b) if m >> i & 1)
        ans = min(ans, Fraction(cut, D*sz))
    return ans


def check_block_transfer(blocks, G, subsets, phi=None):
    """Check every counting step of (8.2), using exact rational arithmetic."""
    n, b = len(G), len(blocks)
    k = len(blocks[0])
    assert all(len(B) == k for B in blocks)
    degrees = [sum(x in B for B in blocks) for x in G]
    assert len(set(degrees)) == 1 and degrees[0] >= 2
    r = degrees[0]
    assert b*k == n*r
    assert all(d == r*(k-1) for _, d in G.degree())
    H = block_intersection_graph(blocks)
    assert all(d == k*(r-1) for _, d in H.degree())
    if phi is None:
        phi = exact_block_expansion(H)
    assert Fraction(0) <= phi <= 1
    checks = 0
    for S in subsets:
        S = set(S)
        if not S or len(S) > n//2:
            continue
        ts = [len(B & S) for B in blocks]
        T = {i for i, t in enumerate(ts) if 2*t >= k}
        M = sum(min(t,k-t) for t in ts)
        cut = sum(1 for x in S for y in G[x] if y not in S)
        block_cut = sum((a in T) != (b in T) for a,b in H.edges())
        assert 2*cut >= k*M
        assert abs(k*len(T)-r*len(S)) <= M
        assert k*min(len(T),b-len(T)) >= r*len(S)-M
        assert block_cut <= r*M
        assert block_cut >= phi*k*(r-1)*min(len(T),b-len(T))
        assert 2*cut*(r+phi*(r-1)) >= phi*k*r*(r-1)*len(S)
        assert 6*cut >= phi*r*(k-1)*len(S)
        assert 6*len(shadow_neighbors(G,S)) >= phi*len(S)
        checks += 1
    return H, phi, checks


def path_end_cycle(G):
    """Explicit simple cycle from the farthest neighbor of a maximal path."""
    path = [next(iter(G))]
    seen = set(path)
    while True:
        x = next((v for v in G[path[-1]] if v not in seen), None)
        if x is None:
            break
        path.append(x)
        seen.add(x)
    ix = {v:i for i,v in enumerate(path)}
    start = min(ix[v] for v in G[path[-1]])
    C = path[start:]
    es = cycle_edges(C)
    assert es <= {edge(a,b) for a,b in G.edges()}
    return C, es


def test_block_expansion():
    # Exhaust all regular uniform linear systems on five points with r >= 2.
    spaces = checks = 0
    for k in (2,3,4):
        candidates = [frozenset(C) for C in combinations(range(5), k)]
        for mask in range(1, 1 << len(candidates)):
            blocks = [B for i,B in enumerate(candidates) if mask >> i & 1]
            if any(len(A & B) > 1 for A,B in combinations(blocks,2)):
                continue
            incidence = [sum(x in B for B in blocks) for x in range(5)]
            if min(incidence) < 2 or len(set(incidence)) != 1:
                continue
            G,_ = hypergraph_graph(blocks,range(5))
            _,_,z = check_block_transfer(blocks,G,all_sets(G))
            checks += z
            spaces += 1
    assert spaces == 13 and checks == 13*(5+comb(5,2))

    # Exhaust the 3x3 Hamming system; sample the 5x5 one and verify a
    # literal blockwise matching deletion, including every block cut.
    small_results = []
    local = Random(184081)
    for k in (3,5):
        _,_,blocks = hamming(k,2)
        G,_ = hypergraph_graph(blocks,range(k*k))
        subsets = list(all_sets(G)) if k == 3 else [
            set(local.sample(list(G),local.randrange(1,len(G)+1)))
            for _ in range(3000)]
        _,phi,z = check_block_transfer(blocks,G,subsets)
        assert phi > 0
        small_results.append((k,phi,z))
        if k != 5:
            continue
        R = G.copy()
        for B in blocks:
            a = sorted(B)
            R.remove_edges_from(((a[0],a[1]),(a[2],a[3])))
        assert nx.is_connected(R)
        for B in blocks:
            for Z in all_sets(B):
                if len(Z) == k:
                    continue
                cut = sum(1 for x in Z for y in R[x] if y in B-Z)
                assert 2*cut >= len(Z)*(k-len(Z))
        for S in subsets:
            if not S or len(S) > len(G)//2:
                continue
            cut0 = sum(1 for x in S for y in G[x] if y not in S)
            cut1 = sum(1 for x in S for y in R[x] if y not in S)
            assert 2*cut1 >= cut0
            assert 12*len(shadow_neighbors(R,S)) >= phi*len(S)
        C,_ = path_end_cycle(R)
        assert len(C) > k
    print(f"block-expansion transfer: {spaces} exhaustive regular systems, "
          f"{checks} point sets; Hamming checks {small_results}; "
          "all 5-clique residual cuts verified")


def test_mixed_triangle_extension():
    # k=5, four original coordinate classes plus a fifth diagonal class.
    k, original_r = 5, 4
    V,ids,blocks = hamming(k,original_r)
    diag = []
    for suffix in product(range(k),repeat=original_r-2):
        for c in range(k):
            diag.append(frozenset(ids[(t,(t+c)%k,*suffix)] for t in range(k)))
    blocks += diag
    G,owner = hypergraph_graph(blocks,range(len(V)))
    r = 5
    assert all(d == r*(k-1) for _,d in G.degree())
    assert not is_berge_triangle_free(G,owner)
    mu = max(len((set(G[x]) & set(G[y])) - B)
             for B in blocks for x,y in combinations(B,2))
    assert mu == 2

    # Actual full partition: original Hamming switches plus new block cycles.
    pieces = product_partition(k,original_r)
    for B in diag:
        labels = sorted(B)
        for C in odd_complete_cycles(k):
            pcs = cycle_edges([labels[i] for i in C])
            check_simple_cycle(pcs)
            pieces.append(pcs)
    expected = {edge(a,b) for a,b in G.edges()}
    assert set().union(*pieces) == expected
    assert sum(map(len,pieces)) == len(expected) and len(pieces) < len(G)

    # Literal high-scale cycle peeling with (r+mu), not a fractional cover.
    R = G.copy(); n = len(R); peeled = 0; lens = []
    while 2*R.number_of_edges() >= 4*(k-1)*n:
        m = R.number_of_edges()
        h = (m+n-1)//n
        core = nx.k_core(R,k=h)
        assert core and min(dict(core.degree()).values()) >= h
        C,es = path_end_cycle(core)
        assert len(C) >= h+1 > k
        assert len(C)*40*(r+mu)*n*n >= 4*m*m
        R.remove_edges_from(es)
        peeled += 1
        lens.append(len(C))
    assert peeled*(k-1) <= 20*(r+mu)*n
    print(f"mixed-triangle Hamming extension: n={n}, r={r}, mu={mu}, "
          f"{len(pieces)} exact cycles; peeled {peeled} mixed cycles "
          f"of lengths {lens}")


def even_complete_factors(v):
    """Walecki Hamilton cycles and leftover perfect matching, v even."""
    assert v >= 4 and v % 2 == 0
    m, q, inf = v//2, v-1, v-1
    cycles = []
    for i in range(m-1):
        C = [inf,i]
        for h in range(1,m):
            C += [(i-h) % q,(i+h) % q]
        cycles.append(C)
    edges = set().union(*(cycle_edges(C) for C in cycles))
    assert sum(len(cycle_edges(C)) for C in cycles) == len(edges)
    matching = set(combinations(range(v),2))-edges
    assert len(matching) == v//2 and len(set().union(*map(set,matching))) == v
    return cycles,matching


def checked_complete_cover_partition(G,v,s):
    """Lift an explicit Walecki partition; check literal edge ownership."""
    assert set(G) == set(range(v*s))
    pair_edges = {}
    for a,b in G.edges():
        assert a//s != b//s
        pair_edges.setdefault(edge(a//s,b//s),[]).append((a,b))
    assert set(pair_edges) == set(combinations(range(v),2))
    for es in pair_edges.values():
        assert len(es) == s
        assert len(set().union(*map(set,es))) == 2*s
    if v % 2:
        factors,matching = odd_complete_cycles(v),set()
    else:
        factors,matching = even_complete_factors(v)
    pieces = []
    for C in factors:
        base_edges = cycle_edges(C)
        H = nx.Graph()
        H.add_nodes_from(G)
        H.add_edges_from((a,b) for a,b in G.edges()
                         if edge(a//s,b//s) in base_edges)
        assert all(d == 2 for _,d in H.degree())
        comps = list(nx.connected_components(H))
        assert len(comps) <= s
        for comp in comps:
            pcs = {edge(a,b) for a,b in H.subgraph(comp).edges()}
            check_simple_cycle(pcs)
            assert len(pcs) >= v and len(pcs) % v == 0
            pieces.append(pcs)
    for a,b in G.edges():
        if edge(a//s,b//s) in matching:
            pieces.append({edge(a,b)})
    expected = {edge(a,b) for a,b in G.edges()}
    assert set().union(*pieces) == expected
    assert sum(map(len,pieces)) == len(expected)
    if v % 2:
        assert len(pieces) <= s*(v-1)//2 and 2*len(pieces) < len(G)
    else:
        assert len(pieces) <= s*(v-2)//2+len(G)//2 < len(G)
    return len(pieces)


def test_arbitrary_complete_covers():
    local = Random(184082)
    count = 0
    for v in (3,4,5,6,7,8):
        for s in (1,2,3,5):
            G = nx.Graph(); G.add_nodes_from(range(v*s))
            for a,b in combinations(range(v),2):
                permutation = list(range(s)); local.shuffle(permutation)
                G.add_edges_from((a*s+i,b*s+permutation[i]) for i in range(s))
            assert all(d == v-1 for _,d in G.degree())
            checked_complete_cover_partition(G,v,s)
            count += 1
    print(f"complete-graph covers: {count} arbitrary matching systems, "
          "odd/even Walecki lifts checked edge by edge")


def test_fano_ramanujan_lifts():
    # Finite spectral examples, NOT a proof of the MSS infinite theorem.
    local = Random(184031)
    blocks = sorted({frozenset((a-1,b-1,(a ^ b)-1))
                     for a,b in combinations(range(1,8),2)},
                    key=lambda B:tuple(sorted(B)))
    results = []
    for level in (1,2,3):
        n_old = len(blocks)
        inc = [(x,i) for i,B in enumerate(blocks) for x in sorted(B)]
        for trial in range(1,501):
            signs = {(x,i):local.getrandbits(1) for x,i in inc}
            lifted = [frozenset(2*x+(a ^ signs[x,i]) for x in B)
                      for i,B in enumerate(blocks) for a in (0,1)]
            n = 2*n_old
            M = np.zeros((n,n))
            for j,B in enumerate(lifted):
                for x in B:
                    M[x,j] = 1
            singular = np.linalg.svd(M,compute_uv=False)
            if singular[1] <= 2*sqrt(2)+1e-9:
                break
        assert trial < 501
        blocks = lifted
        G,owner = hypergraph_graph(blocks,range(n))
        assert all(d == 6 for _,d in G.degree())
        H = block_intersection_graph(blocks)
        assert all(d == 6 for _,d in H.degree())
        assert nx.is_connected(G) and nx.is_connected(H)
        assert abs(singular[0]-3) < 1e-9
        assert np.linalg.eigvalsh(nx.to_numpy_array(G))[-2] <= 5+1e-8
        assert np.linalg.eigvalsh(nx.to_numpy_array(H))[-2] <= 5+1e-8
        s = 2**level
        assert n == 7*s
        pcs = checked_complete_cover_partition(G,7,s)
        sets = list(all_sets(G)) if n == 14 else [
            set(local.sample(list(G),local.randrange(1,n+1)))
            for _ in range(1500)]
        # For k=3 the spectral lower bound (8.10) is 1/12, not 1/3.
        _,phi,z = check_block_transfer(blocks,G,sets,
                                      None if n == 14 else Fraction(1,12))
        assert phi >= Fraction(1,12)
        for W in sets:
            w = len(W)
            ew = G.subgraph(W).number_of_edges()
            assert 2*ew*n <= 6*w*w+5*n*w
        results.append((n,trial,pcs,z))
    print(f"Fano-plane 2-lift certificates (n, trials, cycles, sets): {results}")


def test_gf8_projective_cover():
    # GF(8) = F_2[x]/(x^3+x+1); normalize projective vectors so their
    # first nonzero coordinate is 1.  This tests the actual k>=9 regime.
    q, modulus = 8, 0b1011
    def mul(a,b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return z
    points = ([(1,a,b) for a,b in product(range(q),repeat=2)]
              + [(0,1,b) for b in range(q)] + [(0,0,1)])
    blocks = [frozenset(i for i,p in enumerate(points)
                        if mul(l[0],p[0]) ^ mul(l[1],p[1]) ^ mul(l[2],p[2]) == 0)
              for l in points]
    v, k = len(points), q+1
    assert v == 73 and all(len(B) == k for B in blocks)
    M0 = np.zeros((v,v),dtype=np.int64)
    for j,B in enumerate(blocks):
        for x in B:
            M0[x,j] = 1
    assert np.array_equal(M0@M0.T,q*np.eye(v,dtype=np.int64)
                          +np.ones((v,v),dtype=np.int64))
    local = Random(184084)
    incidence = [(x,i) for i,B in enumerate(blocks) for x in sorted(B)]
    for trial in range(1,501):
        signs = {(x,i):local.getrandbits(1) for x,i in incidence}
        lifted = [frozenset(2*x+(a ^ signs[x,i]) for x in B)
                  for i,B in enumerate(blocks) for a in (0,1)]
        M = np.zeros((2*v,2*v))
        for j,B in enumerate(lifted):
            for x in B:
                M[x,j] = 1
        singular = np.linalg.svd(M,compute_uv=False)
        if singular[1] <= 2*sqrt(q)+1e-9:
            break
    assert trial < 501
    n, d = 2*v,k*(k-1)
    G,_ = hypergraph_graph(lifted,range(n))
    H = block_intersection_graph(lifted)
    assert all(deg == d for _,deg in G.degree())
    assert all(deg == d for _,deg in H.degree())
    assert nx.is_connected(G) and nx.is_connected(H)
    lam = singular[1]**2-k
    assert lam <= 3*k-4+1e-8 and 3*(d-(3*k-4)) >= 2*d
    pieces = checked_complete_cover_partition(G,v,2)
    C,_ = path_end_cycle(G)
    assert len(C) >= d+1 > k
    for _ in range(500):
        sz = local.randrange(1,n//2+1)
        S = set(local.sample(range(n),sz))
        for X in (G,H):
            cut = sum(1 for x in S for y in X[x] if y not in S)
            assert 3*cut >= d*sz
        ew = G.subgraph(S).number_of_edges()
        assert 2*ew*n <= d*sz*sz+(3*k-4)*n*sz
    print(f"GF(8) projective-plane 2-lift: k=r=9, n={n}, d={d}, "
          f"sigma2={singular[1]:.6f}, {pieces} exact cover cycles, "
          f"mixed cycle length {len(C)}, spectral trial {trial}")


def test_unequal_product_strictness():
    local = Random(184083)
    for k in (3,5,7):
        G = nx.cartesian_product(nx.complete_graph(k),nx.complete_graph(2*k))
        n = 2*k*k
        assert len(G) == n and all(d == 3*k-2 for _,d in G.degree())
        assert sum(nx.triangles(G).values())//3 == (
            2*k*comb(k,3)+k*comb(2*k,3))
        for a,b in G.edges():
            assert len(set(G[a]) & set(G[b])) <= 2*k-2
        for x in G:
            comps = sorted(len(C) for C in nx.connected_components(G.subgraph(G[x])))
            assert comps == [k-1,2*k-1]
        pieces = []
        for b in range(2*k):
            pieces += [cycle_edges([(a,b) for a in C])
                       for C in odd_complete_cycles(k)]
        for a in range(k):
            pieces += [cycle_edges([(a,b) for b in C])
                       for C in odd_complete_cycles(2*k-1)]
            pieces += [{edge((a,b),(a,2*k-1))} for b in range(2*k-1)]
        expected = {edge(a,b) for a,b in G.edges()}
        assert len(pieces) == 4*k*k-3*k < 2*n
        assert set().union(*pieces) == expected
        assert sum(map(len,pieces)) == len(expected)
        for C in pieces:
            if len(C) > 1:
                check_simple_cycle(C)
        # Exhaust all 0-, 1-, and 2-point deletions in the smallest case;
        # sample them for the larger cases.  The proof covers all fixed h.
        if k == 3:
            deletions = [S for h in range(3) for S in combinations(G,h)]
        else:
            deletions = [tuple(local.sample(list(G),local.randrange(3)))
                         for _ in range(400)]
        for S in deletions:
            R = G.copy(); R.remove_nodes_from(S)
            assert nx.is_connected(R)
        # After O(1) edge faults, all non-fault-endpoints remain mutually
        # at distance at most two.  Thus no two of them can lie in one
        # fiber of a cover of a simple graph.
        for _ in range(12):
            F = local.sample(list(G.edges()),2)
            D = set().union(*(set(e) for e in F))
            R = G.copy(); R.remove_edges_from(F)
            outside = set(G)-D
            assert n > 2*len(D)
            for x in outside:
                assert outside <= set(nx.single_source_shortest_path_length(
                    R,x,cutoff=2))
        print(f"strictness product K_{k} square K_{2*k}: n={n}, "
              f"{len(pieces)} verified pieces, {len(deletions)} vertex cuts, "
              "12 cover-fault tests")


def test_dfs_circumference_separator():
    # Exhaust connected five-vertex graphs with a cycle and check the
    # actual DFS-path separator, not just its asserted size.
    E = list(combinations(range(5),2)); tested = 0
    for mask in range(1,1 << len(E)):
        G = nx.Graph(); G.add_nodes_from(range(5))
        G.add_edges_from(E[i] for i in range(len(E)) if mask >> i & 1)
        if not nx.is_connected(G) or not nx.cycle_basis(G):
            continue
        c = max(map(len,nx.simple_cycles(G)))
        T = nx.dfs_tree(G,0)
        sizes = {x:1+len(nx.descendants(T,x)) for x in T}
        x = 0
        while True:
            large = [y for y in T.successors(x) if 2*sizes[y] > len(G)]
            if not large:
                break
            x = large[0]
        P = nx.shortest_path(T,0,x)[-c:]
        R = G.copy(); R.remove_nodes_from(P)
        assert len(P) <= c
        assert all(2*len(C) <= len(G) for C in nx.connected_components(R))
        tested += 1
    assert tested > 0
    # A low-circumference graph large enough for the nontrivial c < n/4 case.
    G = nx.Graph()
    for i in range(10):
        G.add_edges_from(((2*i,2*i+1),(2*i+1,2*i+2),(2*i+2,2*i)))
    assert len(G) == 21 and max(map(len,nx.simple_cycles(G))) == 3
    T = nx.dfs_tree(G,0); sizes = {x:1+len(nx.descendants(T,x)) for x in T}
    x = 0
    while True:
        large = [y for y in T.successors(x) if 2*sizes[y] > len(G)]
        if not large: break
        x = large[0]
    P = nx.shortest_path(T,0,x)[-3:]
    R = G.copy(); R.remove_nodes_from(P)
    assert all(2*len(C) <= len(G) for C in nx.connected_components(R))
    print(f"DFS circumference separator: {tested} exhaustive connected "
          "five-point graphs plus a 21-point low-circumference chain")

def main():
    test_all_small_partial_spaces()
    test_designs_and_hamming()
    test_high_girth_and_packing()
    test_arbitrary_residual_posa()
    test_actual_high_scale_peeling()
    test_product_and_multipartite()
    test_two_hub_repair()
    test_resolvable_line_obstruction()
    test_asymptotic_arithmetic()
    test_block_expansion()
    test_mixed_triangle_extension()
    test_arbitrary_complete_covers()
    test_fano_ramanujan_lifts()
    test_gf8_projective_cover()
    test_unequal_product_strictness()
    test_dfs_circumference_separator()
    print("all finite overlap-dense checks passed")


if __name__ == '__main__':
    main()
