#!/usr/bin/env python3
"""Finite independent checks for HeavyBlowup184Research.md (not a proof)."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
import networkx as nx
from ortools.sat.python import cp_model


def undirected(a, b):
    return (a, b) if a < b else (b, a)


def role_data(H):
    assert nx.is_connected(H) and H.number_of_edges()
    H = nx.convert_node_labels_to_integers(H, ordering='sorted')
    M = nx.MultiGraph()
    M.add_nodes_from(H)
    for a, b in H.edges:
        M.add_edge(a, b)
        M.add_edge(a, b)
    circuit = list(nx.eulerian_circuit(M, source=0, keys=True))
    assert len(circuit) == 2 * H.number_of_edges()
    assert all(circuit[i][1] == circuit[(i + 1) % len(circuit)][0]
               for i in range(len(circuit)))
    occ = Counter()
    roles = []
    for v, _, _ in circuit:
        roles.append((v, occ[v]))
        occ[v] += 1
    assert all(occ[v] == H.degree(v) for v in H)
    coloring0 = nx.coloring.greedy_color(H, strategy='largest_first')
    vals = sorted(set(coloring0.values()))
    cmap = {c:i for i,c in enumerate(vals)}
    coloring = {v:cmap[c] for v,c in coloring0.items()}
    d = max(dict(H.degree()).values())
    q = len(vals)
    assert 2 <= q <= d + 1
    assert all(coloring[a] != coloring[b] for a,b in H.edges)
    return H, roles, coloring, d, q


def template(roles, coloring, d, shifts):
    slots = [(v, (r + shifts[coloring[v]]) % d) for v,r in roles]
    assert len(set(slots)) == len(slots)
    edges = Counter(undirected(a,b) for a,b in zip(slots, slots[1:] + slots[:1]))
    deg = Counter()
    F = nx.Graph()
    for (a,b), mult in edges.items():
        assert a[0] != b[0]
        deg[a] += mult
        deg[b] += mult
        F.add_edge(a,b)
    assert set(deg) == set(slots)
    assert all(v == 2 for v in deg.values())
    assert nx.is_connected(F)
    return edges, slots


def check_patterns(H):
    H, roles, coloring, d, q = role_data(H)
    K = d ** q
    aggregate = Counter()
    for shifts in product(range(d), repeat=q):
        E, slots = template(roles, coloring, d, shifts)
        assert len(slots) == 2 * H.number_of_edges()
        assert all(sum(v == a for v,_ in slots) == H.degree(a) for a in H)
        aggregate.update(E)
    for a,b in H.edges:
        for i in range(d):
            for j in range(d):
                assert aggregate[undirected((a,i),(b,j))] * d*d == 2*K
    assert sum(aggregate.values()) == K*2*H.number_of_edges()
    return K


def fractional_orbit_check(H, N):
    H, roles, coloring, d, q = role_data(H)
    s = N // d
    assert s >= 1 and len(roles)*s >= 4
    # Repeat the actual doubled-base Euler tour, assigning distinct clones.
    base = roles*s
    used = Counter()
    proto=[]
    for v,_ in base:
        proto.append((v,used[v]))
        used[v]+=1
    assert all(used[v] == s*H.degree(v) <= N for v in H)
    assert len(set(proto)) == len(proto)
    mass = sum((Fraction(1,N*H.degree(v)) for v,_ in proto), Fraction())
    assert mass == Fraction(len(H)*s,N) >= 1
    perms = list(permutations(range(N)))
    loads=Counter(); num=0
    for maps in product(perms, repeat=len(H)):
        cyc=[(v,maps[v][i]) for v,i in proto]
        assert len(set(cyc)) == len(cyc)
        for a,b in zip(cyc,cyc[1:]+cyc[:1]):
            assert H.has_edge(a[0],b[0])
            loads[undirected(a,b)] += 1
        num+=1
    assert num == len(perms)**len(H)
    expected = Fraction(2*s*num,N*N)
    assert expected.denominator == 1
    for a,b in H.edges:
        for i in range(N):
            for j in range(N):
                assert loads[undirected((a,i),(b,j))] == expected
    assert len(loads) == H.number_of_edges()*N*N
    return num


def exact_detachment_example(H, seconds=20, three_color=False, t_override=None, original_N=None, field3=False):
    H, roles, coloring, d, q = role_data(H)
    if field3:
        assert d==3 and q<=4 and t_override is None
        t=2
        shifts_list=[(x,y,(x+y)%3,(x+2*y)%3)[:q]
                     for x,y in product(range(3),repeat=2)]
        full=True
    elif three_color:
        assert q <= 3
        t=2 if t_override is None else t_override
        shifts_list=[]
        for x,y in product(range(d),repeat=2):
            shifts_list.append((x,y,(x+y)%d)[:q])
        repeats=t//2
        assert repeats >= 1
        shifts_list=[z for z in shifts_list for _ in range(repeats)]
        full = (t % 2 == 0)
    else:
        assert t_override is None
        t=2*d**(q-2)
        shifts_list=list(product(range(d), repeat=q))
        full=True
    N=d*t
    if original_N is None:
        original_N=N
    assert original_N >= N and Fraction(len(H)*t,original_N) >= 1
    templates=[template(roles,coloring,d,z) for z in shifts_list]
    model=cp_model.CpModel()
    edge_vars=defaultdict(list)
    vars_by_color=[]
    for j,(EE,slots) in enumerate(templates):
        active=[(v,a,i) for v,a in slots for i in range(t)]
        idx={u:k for k,u in enumerate(active)}
        arcs=[]; records=[]
        for (sa,sb), mult in EE.items():
            quota=[]
            for i in range(t):
                for k in range(t):
                    a=(*sa,i); b=(*sb,k)
                    for x,y in ((a,b),(b,a)):
                        z=model.new_bool_var(f'c{j}_{idx[x]}_{idx[y]}')
                        arcs.append((idx[x],idx[y],z))
                        records.append((x,y,z))
                        quota.append(z)
                        edge_vars[undirected(x,y)].append(z)
            model.add(sum(quota) == t*mult)
        model.add_circuit(arcs)
        vars_by_color.append((active,records))
    expected_edges=set()
    for a,b in H.edges:
        for i in range(d):
            for j in range(d):
                for k in range(t):
                    for ell in range(t):
                        expected_edges.add(undirected((a,i,k),(b,j,ell)))
    assert set(edge_vars)==expected_edges
    for e in expected_edges:
        if full:
            model.add(sum(edge_vars[e])==1)
        else:
            model.add(sum(edge_vars[e])<=1)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=8
    status=solver.solve(model)
    assert status in (cp_model.OPTIMAL,cp_model.FEASIBLE), solver.status_name(status)
    actual_all=Counter()
    for active,records in vars_by_color:
        nexts={x:y for x,y,z in records if solver.value(z)}
        assert set(nexts)==set(active) and len(set(nexts.values()))==len(active)
        cyc=[]; v=active[0]
        while v not in cyc:
            cyc.append(v); v=nexts[v]
        assert v==cyc[0] and len(cyc)==len(active)==2*H.number_of_edges()*t
        mass=sum((Fraction(1,original_N*H.degree(v)) for v,_,_ in cyc),Fraction())
        assert mass==Fraction(len(H)*t,original_N) >= 1
        for a,b in zip(cyc,cyc[1:]+cyc[:1]):
            actual_all[undirected(a,b)] += 1
    assert set(actual_all).issubset(expected_edges) and set(actual_all.values())=={1}
    if full:
        assert set(actual_all)==expected_edges and len(vars_by_color)==d*N//2
    else:
        assert len(actual_all)==len(vars_by_color)*2*H.number_of_edges()*t
        assert len(expected_edges)-len(actual_all)==d*d*H.number_of_edges()*t
    covered_degrees=Counter()
    for a,b in actual_all:
        covered_degrees[(a[0],a[1]*t+a[2])]+=1
        covered_degrees[(b[0],b[1]*t+b[2])]+=1
    if original_N%2==0:
        assert all((original_N*H.degree(v)-covered_degrees[(v,i)])%2==0
                   for v in H for i in range(original_N))
    remainder=H.number_of_edges()*original_N**2-len(actual_all)
    return len(H)*original_N,len(actual_all),remainder,len(vars_by_color),original_N


def finite_field_four_check():
    # F_4 = F_2[X]/(X^2+X+1); slot addition below can be any permutation.
    H,roles,coloring,d,q=role_data(nx.complete_graph(5))
    assert d==4 and q==5
    def mult(a,b):
        x=0
        for i in range(2):
            if (b>>i)&1: x ^= a<<i
        for j in (3,2):
            if (x>>j)&1: x ^= 0b111 << (j-2)
        return x
    assert all(mult(a,1)==a for a in range(4))
    assert all(len({mult(a,x) for x in range(4)})==4 for a in range(1,4))
    agg=Counter()
    for x,y in product(range(4),repeat=2):
        shifts=tuple(mult(a,x)^y for a in range(4))+(x,)
        E,_=template(roles,coloring,d,shifts)
        agg.update(E)
    for a,b in H.edges:
        for i in range(d):
            for j in range(d):
                assert agg[undirected((a,i),(b,j))]==2
    return len(agg)


def check_block_charges():
    count=0
    for G in nx.graph_atlas_g():
        if not len(G): continue
        comps=list(nx.connected_components(G))
        rank=len(G)-len(comps)
        blocks=list(nx.biconnected_component_edges(G))
        assert sum(len({v for e in E for v in e})-1 for E in blocks)==rank
        charge=Fraction()
        for edges in blocks:
            F=nx.Graph(); F.add_edges_from(edges)
            delta=min(dict(F.degree()).values())
            Delta=max(dict(F.degree()).values())
            p={v:1-Fraction(F.degree(v),G.degree(v)) for v in F}
            subtotal=sum((F.degree(v)*p[v] for v in F),Fraction())
            charge+=subtotal
            threshold=Fraction(3,4)
            chosen=[]; used=set()
            for C in nx.cycle_basis(F):
                E={undirected(x,y) for x,y in zip(C,C[1:]+C[:1])}
                if E.isdisjoint(used):
                    chosen.append(C); used |= E
            discarded=[]
            for C in chosen:
                local=sum((Fraction(1,F.degree(v)) for v in C),Fraction())
                original=sum((Fraction(1,G.degree(v)) for v in C),Fraction())
                if local>=1 and original<threshold: discarded.append(C)
            loss=sum(len(C) for C in discarded)
            assert loss <= Fraction(Delta,delta)*subtotal/(2*(1-threshold))
        assert charge<=2*rank
        count+=1
    return count


def shared_petal_trap(k, c):
    d=k+2; N=2*d
    H=nx.Graph([(0,1),(1,2),(0,2)])
    for v in range(3):
        for j in range(k): H.add_edge(v,3+v*k+j)
    h=len(H); n=h*N
    assert h==3*(k+1) and H.number_of_edges()==h
    assert Fraction(3,d)<c and N%2==0
    core={undirected((v,i),(w,j)) for v,w in ((0,1),(1,2),(0,2))
          for i in range(N) for j in range(N)}
    bad=Counter()
    for v in range(3):
        for j in range(k):
            leaf=3+v*k+j
            for r in range(N//2):
                C=[]
                for i in range(N):
                    C.extend([(v,(-i)%N),(leaf,(-i+2*r)%N)])
                assert len(set(C))==2*N
                mass=sum((Fraction(1,N*H.degree(x)) for x,_ in C),Fraction())
                assert mass==1+Fraction(1,d)>=1
                for x,y in zip(C,C[1:]+C[:1]): bad[undirected(x,y)]+=1
    assert len(bad)==3*k*N*N and set(bad.values())=={1}
    assert not (set(bad)&core) and len(core)==3*N*N
    # Pairwise-independent shifts give an exact *aggregate* detachment
    # certificate. Connectivity of the detached colors is the cited theorem.
    H,roles,coloring,dd,q=role_data(H)
    assert dd==d and q<=3
    agg=Counter()
    for x,y in product(range(d),repeat=2):
        E,_=template(roles,coloring,d,(x,y,(x+y)%d)[:q])
        agg.update(E)
    for a,b in H.edges:
        for i in range(d):
            for j in range(d):
                assert agg[undirected((a,i),(b,j))]==2
    cycles=d*N//2; length=2*H.number_of_edges()*N//d
    assert cycles*length==H.number_of_edges()*N*N
    assert Fraction(h,d)>1
    return n,len(bad),len(core),cycles,length,Fraction(h,d)


def main():
    seeds=[nx.path_graph(2), nx.path_graph(4), nx.star_graph(3),
           nx.cycle_graph(5), nx.complete_graph(4)]
    mixed=nx.Graph([(0,1),(1,2),(2,0),(0,3)])
    seeds.append(mixed)
    for H in seeds:
        print('role patterns',len(H),H.number_of_edges(),check_patterns(H))
    atlas=[H for H in nx.graph_atlas_g() if 2<=len(H)<=6 and nx.is_connected(H)]
    total=0
    for H in atlas:
        _,_,_,d,q=role_data(H)
        if d**q <= 4000:
            check_patterns(H); total+=1
    print('connected atlas role tests',total)
    print('all-atlas block charge/transfer checks',check_block_charges())
    print('F_4 five-color slot marginals',finite_field_four_check())
    print('literal fractional orbit counts',
          fractional_orbit_check(nx.path_graph(3),4),
          fractional_orbit_check(nx.cycle_graph(3),4),
          fractional_orbit_check(nx.path_graph(2),2))
    print('literal CP-SAT full detachment P4',exact_detachment_example(nx.path_graph(4)))
    print('literal CP-SAT full detachment K1,3',exact_detachment_example(nx.star_graph(3)))
    print('literal CP-SAT triangle plus bridge, 3-color switch',exact_detachment_example(mixed,three_color=True))
    print('literal CP-SAT triangle, 3-color switch',exact_detachment_example(nx.cycle_graph(3),three_color=True))
    print('literal CP-SAT K4, prime-field four-color switch',exact_detachment_example(nx.complete_graph(4),field3=True))
    print('literal CP-SAT rounded odd-template multiplicity',exact_detachment_example(nx.cycle_graph(3),three_color=True,t_override=3))
    print('literal CP-SAT deleted clones, original-degree mass=1',exact_detachment_example(mixed,three_color=True,original_N=8))
    print('quadratic shared-petal trap and exact aggregate',shared_petal_trap(11,Fraction(1,4)))
    print('all finite blow-up checks passed')

if __name__=='__main__':
    main()
