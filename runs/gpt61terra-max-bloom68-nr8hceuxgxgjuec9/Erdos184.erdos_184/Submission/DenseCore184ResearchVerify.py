#!/usr/bin/env python3
"""Finite checks of DenseCore184Research.md; not a proof of the infinite results.

Uses Python standard library and NetworkX.  We test actual edge ownership,
including the pruning algorithm, the balanced-block packages, cycle lifting,
and the explicit cube/Hamming/laminar examples.  Fixed seeds make runs stable.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from math import ceil, log2, log
from random import Random
import networkx as nx

rng = Random(184014)


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def cyc_edges(vs):
    assert len(vs) >= 3 and len(set(vs)) == len(vs)
    result = {edge(vs[i], vs[(i + 1) % len(vs)]) for i in range(len(vs))}
    assert len(result) == len(vs)
    return result


def degree(v, es):
    return sum(v in e for e in es)


def is_simple_cycle(es):
    if not es:
        return False
    H = nx.Graph()
    H.add_edges_from(es)
    return len(es) >= 3 and nx.is_connected(H) and all(d == 2 for _, d in H.degree())


def reservoir_extract(n, A, B, E, theta):
    """The genuine two-sided reservoir extraction; all arithmetic is exact."""
    A, B = set(A), set(B)
    E = {edge(*e) for e in E}
    assert A.isdisjoint(B) and len(A | B) <= n
    assert all((x in A and y in B) or (y in A and x in B) for x, y in E)
    adj = {x: set() for x in A | B}
    for x, y in E:
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(adj[a]) >= theta * n for a in A)
    T = ceil(Fraction(2, 1) / theta) + 1
    eta, zeta = theta / (4 * T), theta / 16
    active_a, active_b = set(A), set(B)
    groups, reservoirs, pruned_rows = [], [], []
    while active_a:
        assert len(groups) < T
        assert all(len(adj[a] & active_b) >= theta*n - len(groups)*eta*n
                   for a in active_a)
        assert all(len(adj[a] & active_b) >= 3*theta*n/4 for a in active_a)
        k = len(active_a)
        a_live, b_live = set(active_a), set(active_b)
        lost_a = set()
        while True:
            bad_b = [b for b in b_live if len(adj[b] & a_live) < zeta*k]
            if bad_b:
                b_live.difference_update(bad_b)
                continue
            bad_a = [a for a in a_live if len(adj[a] & b_live) < theta*n/2]
            if bad_a:
                a_live.difference_update(bad_a)
                lost_a.update(bad_a)
                continue
            break
        assert len(lost_a) < Fraction(k, 4)
        assert a_live
        U = b_live
        assert len(U) >= theta*n/2
        assert all(len(adj[a] & U) >= theta*n/2 for a in a_live)
        assert all(len(adj[b] & a_live) >= zeta*k for b in U)
        group = {a for a in active_a if len(adj[a] & U) >= eta*n}
        assert a_live <= group
        assert all(len(adj[a] & U) >= eta*len(U) for a in group)
        assert all(len(adj[b] & group) >= zeta*len(group) for b in U)
        assert all(len(adj[a] & U) < eta*n for a in active_a - group)
        groups.append(group)
        reservoirs.append(U)
        pruned_rows.append(len(lost_a))
        active_a.difference_update(group)
        active_b.difference_update(U)
    assert set().union(*groups) == A
    assert sum(map(len, groups)) == len(A)
    assert sum(map(len, reservoirs)) == len(set().union(*reservoirs))
    return groups, reservoirs, eta, zeta, pruned_rows


def test_extraction_exhaustive():
    # All labeled 3-by-4 matrices with nonempty rows, plus all 4-by-4
    # matrices with nonempty rows.  For each, theta is its actual minimum
    # row degree divided by the full ambient order.
    tested = 0
    for a, b in [(3, 4), (4, 4)]:
        A, B = set(range(a)), set(range(a, a+b))
        for masks in product(range(1, 1 << b), repeat=a):
            E = {edge(i, a+j) for i, mask in enumerate(masks)
                 for j in range(b) if mask & (1 << j)}
            theta = Fraction(min(mask.bit_count() for mask in masks), a+b)
            reservoir_extract(a+b, A, B, E, theta)
            tested += 1
    assert tested == 15**3 + 15**4
    print(f"reservoir extraction: {tested} exhaustive nonempty-row matrices")


def test_extraction_nested():
    # A minority row is supported by a disjoint linear-sized leaf block.
    # It really is pruned in the first step and recovered in a later one.
    a, b = 200, 1000
    A, B = set(range(a)), set(range(a, a+b))
    B0, B1 = set(range(a, a+200)), set(range(a+200, a+400))
    E = {edge(x, y) for x in range(199) for y in B0}
    E |= {edge(199, y) for y in B1}
    E.add(edge(199, a))  # one edge into the first reservoir is not absorbed
    groups, us, eta, zeta, lost = reservoir_extract(a+b, A, B, E, Fraction(1, 10))
    assert len(groups) == 2 and [len(x) for x in groups] == [199, 1]
    assert lost[0] == 1 and B0 <= us[0] and B1 <= us[1]
    print("nested extraction: first prunes one high-degree row, second recovers it")


def random_split(H, A):
    """Assign each edge to the color of one of its cover endpoints."""
    color = {a: rng.randrange(2) for a in A}
    out = [set(), set()]
    for u, v in sorted(H):
        au, av = u in A, v in A
        assert au or av
        if au and av and color[u] != color[v]:
            idx = color[u] if rng.randrange(2) == 0 else color[v]
        elif au:
            idx = color[u]
        else:
            idx = color[v]
        out[idx].add((u, v))
    assert not (out[0] & out[1]) and out[0] | out[1] == H
    for i in (0, 1):
        cover = {a for a in A if color[a] == i}
        assert all(x in cover or y in cover for x, y in out[i])
    return color, out


def package_group(n, all_vertices, Ag, Ug, Eg, eta, zeta, theta):
    """Exactly partition the row-group graph into core/data packages."""
    k = len(Ag)
    assert k and Ug and Ag.isdisjoint(Ug)
    assert all(x in Ag or y in Ag for x, y in Eg)
    assert all(sum(edge(a,b) in Eg for b in Ug) >= eta*n for a in Ag)
    assert all(sum(edge(a,b) in Eg for a in Ag) >= zeta*k for b in Ug)
    R = sorted(set(all_vertices) - Ag - Ug)
    ulist = list(Ug)
    rng.shuffle(ulist)
    if k > len(Ug):
        core_blocks = [ulist]
    else:
        J = len(Ug)//k
        core_blocks = [ulist[j::J] for j in range(J)]
        assert all(k <= len(b) <= 2*k-1 for b in core_blocks)
    J = len(core_blocks)
    data_blocks = [R[j::J] for j in range(J)]
    edges_seen = set()
    total_support = 0
    bad = 0
    for j, (u, r) in enumerate(zip(core_blocks, data_blocks)):
        uj, rj = set(u), set(r)
        Vj, Wj = Ag | uj | rj, Ag | uj
        E_j = {e for e in Eg if (e[0] in Ag and e[1] in uj | rj) or
                                  (e[1] in Ag and e[0] in uj | rj)}
        if j == 0:
            E_j |= {e for e in Eg if e[0] in Ag and e[1] in Ag}
        assert not (E_j & edges_seen)
        edges_seen |= E_j
        total_support += len(Vj)
        assert all(x in Wj or y in Wj for x, y in E_j)
        K_j = {e for e in E_j if e[0] in Wj and e[1] in Wj}
        if k <= len(Ug):
            good = all(sum(edge(a,b) in K_j for b in uj) >= eta*len(uj)/2 for a in Ag)
            assert all(degree(v, K_j) >= zeta*k for v in uj)
            if good:
                assert min(degree(v, K_j) for v in Wj) >= min(eta/2, zeta)*k
                assert len(Wj) >= Fraction(2, 1)/(4 + 2/(theta/2))*len(Vj)
            else:
                bad += 1
        else:
            assert min(degree(v, K_j) for v in Wj) >= min(eta, zeta)*(theta/2)*n
    assert edges_seen == Eg
    assert total_support <= 2*n
    return J, bad, total_support


def test_split_and_packages():
    n, k = 90, 48
    A, B = set(range(k)), set(range(k, n))
    H = {edge(u,v) for u,v in combinations(sorted(A),2) if rng.random() < .6}
    H |= {edge(a,b) for a in A for b in B if rng.random() < .22}
    mindeg = min(degree(a,H) for a in A)
    alpha, theta = Fraction(mindeg, n), Fraction(mindeg, 8*n)
    chosen = None
    for _ in range(500):
        color, Hs = random_split(H,A)
        if all(sum((a in e and (e[0] not in A or e[1] not in A or
                                  color[e[0]] != color[e[1]])) for e in Hs[color[a]])
               >= theta*n for a in A):
            chosen = (color, Hs)
            break
    assert chosen is not None
    color, Hs = chosen
    group_count = packages = bad = 0
    for i in (0, 1):
        Ai = {a for a in A if color[a] == i}
        Bi = set(range(n)) - Ai
        E_cross = {e for e in Hs[i] if (e[0] in Ai) != (e[1] in Ai)}
        groups, reservoirs, eta, zeta, _ = reservoir_extract(n, Ai, Bi, E_cross, theta)
        owner = {v:j for j,g in enumerate(groups) for v in g}
        Eg = [set() for _ in groups]
        for e in Hs[i]:
            inds = [owner[v] for v in e if v in owner]
            assert inds
            Eg[min(inds)].add(e)
        assert set().union(*Eg) == Hs[i] and sum(map(len, Eg)) == len(Hs[i])
        for g, u, e in zip(groups, reservoirs, Eg):
            jj, bb, _ = package_group(n, set(range(n)), g, u, e, eta, zeta, theta)
            packages += jj
            bad += bb
        group_count += len(groups)
    print(f"cover split + packages: alpha={float(alpha):.3f}, groups={group_count}, "
          f"packages={packages}, bad={bad}; every edge owned exactly once")


def test_bad_and_unbalanced_packages():
    # Four disjoint row-neighborhoods; a random balanced block can miss a row.
    # A bad block's edges are still owned and are allowed to become singletons.
    A, U, n = set(range(4)), set(range(4,16)), 16
    E = {edge(a,4+3*a+j) for a in A for j in range(3)}
    observed = False
    for _ in range(20):
        _, bad, support = package_group(n,set(range(n)),A,U,E,
                                        Fraction(3,16),Fraction(1,4),Fraction(1,2))
        observed |= bad > 0
        assert support <= 2*n
    assert observed
    # Core side A larger than U, internal-A edges and arbitrary leaves included.
    A, U, n = set(range(6)), set(range(6,9)), 12
    E = {edge(a,u) for a in A for u in U}
    E |= {edge(0,1),edge(2,3),edge(4,9),edge(4,10),edge(5,11)}
    j,bad,support = package_group(n,set(range(n)),A,U,E,
                                  Fraction(1,4),Fraction(1,2),Fraction(1,2))
    assert j == 1 and bad == 0 and support == n
    print("packages: tested genuinely bad sampled blocks and the k > |U| case")


def test_deletion_robustness():
    n, k = 40, 20
    A = set(range(k))
    H = {edge(u,v) for u,v in combinations(range(n),2)
         if (u in A or v in A) and rng.random() < .55}
    alpha = Fraction(min(degree(a,H) for a in A),n)
    edges = list(H)
    branches = set()
    for f in (0,1,3,9,len(edges)//5,len(edges)//2,len(edges)):
        for _ in range(5):
            F = set(rng.sample(edges,f))
            Z = {a for a in A if degree(a,F) > alpha*n/4}
            assert len(Z) <= 8*f/(alpha*n)
            if len(Z) > alpha*n/4:
                branches.add('large')
                assert f > alpha**2*n*n/32
                assert len(H-F) <= n*n/2 < 16*f/alpha**2
            else:
                branches.add('small')
                incident = {e for e in H-F if e[0] in Z or e[1] in Z}
                rem = H-F-incident
                assert len(incident) <= n*len(Z) <= 8*f/alpha
                assert all(x in A-Z or y in A-Z for x,y in rem)
                assert all(degree(a,rem) >= alpha*n/2 for a in A-Z)
    assert branches == {'small','large'}
    print("deletion robustness: both f=0/small and large-damage cases verified")


def phi(n, m):
    return Fraction(0) if n == 0 else Fraction(n-1,2) + Fraction(m,n)


def test_potential():
    checks = 0
    for n in range(2, 21):
        for m in range(n*(n-1)//2 + 1):
            for d in range(min(n-1,m)+1):
                # The following real inequality actually needs no feasibility
                # of the displayed m-d as a graph.
                assert phi(n-1,m-d) <= phi(n,m)
                checks += 1
    lam = Fraction(1,4)
    histories = 0
    for n0 in range(4, 31):
        for _ in range(12):
            G = nx.gnp_random_graph(n0, rng.random(), seed=rng.randrange(1<<30))
            long_count = 0
            while G.number_of_nodes():
                n, m = len(G), G.number_of_edges()
                old = phi(n,m)
                C = next((c for c in nx.cycle_basis(G) if len(c) >= lam*n), None)
                if C is not None and rng.random() < .72:
                    es = cyc_edges(C)
                    G.remove_edges_from(es)
                    assert old - phi(n,m-len(es)) == Fraction(len(es),n) >= lam
                    long_count += 1
                elif rng.random() < .75 or not m:
                    v = rng.choice(list(G.nodes))
                    G.remove_node(v)
                    assert phi(len(G),G.number_of_edges()) <= old
                else:
                    e = rng.choice(list(G.edges))
                    G.remove_edge(*e)
                    assert phi(n,m-1) <= old
            assert long_count*lam <= n0-1
            histories += 1
    print(f"adaptive potential: {checks} numerical deletions, {histories} random histories")


def test_route_cycle_splitting():
    P = list(range(9))
    Q = [0,4,2,6,8]
    ep = {edge(P[i],P[i+1]) for i in range(len(P)-1)}
    eq = {edge(Q[i],Q[i+1]) for i in range(len(Q)-1)}
    assert not ep & eq
    H = nx.Graph()
    H.add_edges_from(ep | eq)
    assert nx.is_eulerian(H)
    # Any simple-cycle decomposition of this Eulerian union uses a distinct
    # Q edge per cycle, because P by itself is acyclic.
    pieces = []
    while H.number_of_edges():
        cycle = nx.find_cycle(H)
        es = {edge(u,v) for u,v in cycle}
        assert is_simple_cycle(es) and es & eq
        pieces.append(es)
        H.remove_edges_from(es)
        H.remove_nodes_from(list(nx.isolates(H)))
    assert len(pieces) <= len(eq) and set().union(*pieces) == ep | eq
    assert sum(map(len,pieces)) == len(ep | eq)
    print(f"intersecting closing path: {len(pieces)} simple cycles from {len(eq)} route edges")


def complete_odd_cycles(k):
    assert k >= 3 and k % 2 == 1
    m, q, inf = (k-1)//2, k-1, k-1
    ans = []
    for j in range(m):
        c = [inf,j]
        for h in range(1,m):
            c += [(j-h)%q,(j+h)%q]
        c.append((j-m)%q)
        ans.append(c)
    es = [cyc_edges(c) for c in ans]
    assert sum(map(len,es)) == len(set().union(*es)) == k*(k-1)//2
    return ans


def torus_cycles(k):
    H = {edge((x,y),((x+1)%k,y)) for x in range(k) for y in range(k)}
    V = {edge((x,y),(x,(y+1)%k)) for x in range(k) for y in range(k)}
    assert not H & V
    orig = H | V
    for i in range(k-1):
        hh = {edge((i,i),(i+1,i)), edge((i,i+1),(i+1,i+1))}
        vv = {edge((i,i),(i,i+1)), edge((i+1,i),(i+1,i+1))}
        assert hh <= H and vv <= V
        H = (H-hh) | vv
        V = (V-vv) | hh
    assert H | V == orig and not H & V
    assert len(H) == len(V) == k*k and is_simple_cycle(H) and is_simple_cycle(V)
    return H,V


def hamming_graph(k,r):
    V = list(product(range(k), repeat=r))
    E = set()
    for v in V:
        for j in range(r):
            for c in range(v[j]+1,k):
                w = list(v)
                w[j] = c
                E.add(edge(v,tuple(w)))
    return V,E


def hamming_partition(k):
    r = k-1
    V,E = hamming_graph(k,r)
    W = complete_odd_cycles(k)
    tor = torus_cycles(k)
    pieces = []
    for j in range(0,r,2):
        others = [t for t in range(r) if t not in (j,j+1)]
        for const in product(range(k), repeat=len(others)):
            base = [0]*r
            for i,val in zip(others,const):
                base[i] = val
            for C in W:
                for E2 in tor:
                    lifted = set()
                    for (a,b),(c,d) in E2:
                        v,w = base.copy(),base.copy()
                        v[j],v[j+1] = C[a],C[b]
                        w[j],w[j+1] = C[c],C[d]
                        lifted.add(edge(tuple(v),tuple(w)))
                    assert is_simple_cycle(lifted) and len(lifted) == k*k
                    pieces.append(lifted)
    all_edges = set().union(*pieces)
    assert all_edges == E and sum(map(len,pieces)) == len(E)
    expected = len(V)*(k-1)**2//(2*k*k)
    assert len(pieces) == expected < len(V)/2
    return len(V),len(E),len(pieces)


def hamming_hamilton(k,r):
    if r == 1:
        return cyc_edges([(i,) for i in range(k)])
    previous = hamming_hamilton(k,r-1)
    e0,e1 = sorted(previous)[:2]
    H = {edge((i,)+u,(i,)+v) for i in range(k) for u,v in previous}
    for i in range(k-1):
        u,v = (e0,e1)[i % 2]
        left = edge((i,)+u,(i,)+v)
        right = edge((i+1,)+u,(i+1,)+v)
        assert left in H and right in H
        H.remove(left); H.remove(right)
        H.add(edge((i,)+u,(i+1,)+u))
        H.add(edge((i,)+v,(i+1,)+v))
    assert len(H) == k**r and is_simple_cycle(H)
    return H


def test_hamming():
    for k in (3,5):
        n,m,c = hamming_partition(k)
        ham = hamming_hamilton(k,k-1)
        _,all_edges = hamming_graph(k,k-1)
        assert ham <= all_edges and len(ham) == n
        print(f"Hamming k={k}: n={n}, m={m}, exact {c}-cycle partition and Hamilton cycle")
    # Exhaustively verify the coordinate-line boundary implication on K3^2.
    V,E = hamming_graph(3,2)
    adj = {v:set() for v in V}
    for x,y in E:
        adj[x].add(y); adj[y].add(x)
    count = 0
    for mask in range(1,1<<len(V)):
        S = {V[i] for i in range(len(V)) if mask>>i & 1}
        eS = sum(len(adj[v] & S) for v in S)//2
        assert eS <= (3-1)*len(S)*log(len(S),3)/2 + 1e-9
        N = set().union(*(adj[v] for v in S)) - S
        if len(N) <= 2*len(S):
            assert any(sum(v in S for v in V if v[1-j] == val) > Fraction(2,4)
                       for j in (0,1) for val in range(3))
            count += 1
    print(f"Pósa boundary / occupied-line check: {count} small sets checked")


def test_two_hub_overlap():
    # Three copies of K_3 square K_3 share two nonadjacent vertices.
    # This finite case checks block edge ownership, 2-connectivity, and the
    # cycle construction; the asymptotic obstruction is proved in the note.
    k,r,copies = 3,2,3
    V0,E0 = hamming_graph(k,r)
    x,y = (0,0),(1,1)
    assert edge(x,y) not in E0
    maps = []
    nxt = 2
    for _ in range(copies):
        d = {x:0,y:1}
        for v in V0:
            if v not in d:
                d[v] = nxt
                nxt += 1
        maps.append(d)
    blocks = [{edge(m[u],m[v]) for u,v in E0} for m in maps]
    assert sum(map(len,blocks)) == len(set().union(*blocks))
    G = nx.Graph()
    G.add_nodes_from(range(nxt)); G.add_edges_from(set().union(*blocks))
    assert nx.is_biconnected(G) and G.degree[0] == G.degree[1] == copies*4
    comps = list(nx.connected_components(G.subgraph(set(G)-{0,1})))
    assert len(comps) == copies and all(len(c)==len(V0)-2 for c in comps)
    cs = []
    for m in maps:
        for E2 in torus_cycles(k):
            cs.append({edge(m[u],m[v]) for u,v in E2})
    assert all(is_simple_cycle(c) for c in cs)
    assert sum(map(len,cs)) == len(set().union(*cs)) == G.number_of_edges()
    print(f"two-hub overlap: {len(G)} vertices, biconnected, {len(cs)} exact cycles")


def even_complete_cycles(n):
    assert n >= 4 and n % 2 == 0
    m,q,inf = n//2,n-1,n-1
    cs = []
    for j in range(m-1):
        c = [inf,j]
        for h in range(1,m):
            c += [(j-h)%q,(j+h)%q]
        cs.append(cyc_edges(c))
    E = {edge(u,v) for u,v in combinations(range(n),2)}
    used = set().union(*cs)
    assert sum(map(len,cs)) == len(used)
    M = E-used
    assert len(M) == m and all(degree(v,M) == 1 for v in range(n))
    return cs,M


def biclique_cycles(a, L, R):
    assert a >= 2 and a % 2 == 0 and len(L) == len(R) == a
    matchings = [{edge(L[x],R[(x+j)%a]) for x in range(a)} for j in range(a)]
    cs = [matchings[j] | matchings[j+1] for j in range(0,a,2)]
    assert all(is_simple_cycle(e) and len(e)==2*a for e in cs)
    target = {edge(x,y) for x in L for y in R}
    assert set().union(*cs) == target and sum(map(len,cs)) == len(target)
    return cs


def test_biclique_and_hierarchy():
    for s in (2,4,8,12):
        L = list(range(s))
        B1,B2 = list(range(s,2*s)),list(range(2*s,3*s))
        cs = biclique_cycles(s,L,B1) + biclique_cycles(s,L,B2)
        assert len(cs) == s and sum(map(len,cs)) == 2*s*s
    for n in (8,16,32):
        h = int(log2(n))
        layers, support, local_pieces = [],0,0
        for level in range(1,h+1):
            sz = 1 << level
            for start in range(0,n,sz):
                left = list(range(start,start+sz//2))
                right = list(range(start+sz//2,start+sz))
                e = {edge(x,y) for x in left for y in right}
                layers.append(e); support += sz
                if sz == 2:
                    local_pieces += 1
                else:
                    cs = biclique_cycles(sz//2,left,right)
                    assert len(cs) == sz//4
                    local_pieces += len(cs)
        E = {edge(u,v) for u,v in combinations(range(n),2)}
        assert set().union(*layers) == E and sum(map(len,layers)) == len(E)
        assert support == n*h and local_pieces == n*(h+1)//4
        global_cs,matching = even_complete_cycles(n)
        assert len(global_cs)+len(matching) == n-1
        assert local_pieces >= n*h/4
        print(f"dyadic clique hierarchy n={n}: support={support}, "
              f"separate={local_pieces}, global={n-1}")


def test_hypercube():
    for d in (4,5):
        n=1<<d
        adj = [sum(1<<(v^(1<<j)) for j in range(d)) for v in range(n)]
        assert max((adj[x] & adj[y]).bit_count() for x,y in combinations(range(n),2)) == 2
        masks = range(1,1<<n) if d==4 else [rng.randrange(1,1<<n) for _ in range(4000)]
        count=0
        for mask in masks:
            t=mask.bit_count()
            e=sum((adj[v] & mask).bit_count() for v in range(n) if mask>>v & 1)//2
            assert e*e <= t*t*t
            count+=1
        print(f"hypercube Q_{d}: max codegree 2; local-sparsity checked on {count} sets")


def main():
    test_extraction_exhaustive()
    test_extraction_nested()
    test_split_and_packages()
    test_bad_and_unbalanced_packages()
    test_deletion_robustness()
    test_potential()
    test_route_cycle_splitting()
    test_biclique_and_hierarchy()
    test_hypercube()
    test_hamming()
    test_two_hub_overlap()
    print("All checks passed; they do not prove Erdős–Gallai or the CFS inputs.")

if __name__ == '__main__':
    main()
