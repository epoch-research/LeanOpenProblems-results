#!/usr/bin/env python3
"""Exact cycles for the balanced arbitrary-core join theorem.

No optimizer is imported. This checks all small cores and selected overlapping
cell examples with original graph degrees and exact rational edge loads.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random

import networkx as nx
from HeavyResolution184ResearchExtensionVerify import complete_matchings


def edge(u,v):
    assert u != v
    return (u,v) if u < v else (v,u)


def ce(c):
    assert len(c)>=3 and len(c)==len(set(c))
    return [edge(c[i],c[(i+1)%len(c)]) for i in range(len(c))]


def filler(k,a,t,total):
    """Uniform edge marginals on t-by-t bipartite cycles."""
    assert 2<=t<=min(k,a) and total>=0
    result=[]
    if not total:
        return result
    for x in range(k):
        for y in range(a):
            c=[]
            for i in range(t):
                c.extend(((x+i)%k, k+(y+i)%a))
            result.append((c,F(total,k*a)))
    return result


def half_selections(items):
    u=len(items)
    assert u%2==0
    if not u:
        return [()]
    return [tuple(items[(j+i)%u] for i in range(u//2)) for j in range(u)]


def small_join(k,a,core):
    assert (k==2 and a>=2) or (k==3 and a in (2,3))
    degrees=[sum(v in e for e in core) for v in range(k)]
    cycles=[]
    for u,v in sorted(core):
        for i in range(a):
            cycles.append(([u,k+i,v],F(1,a)))
    if k==2:
        residual=F(a-degrees[0],a)
        assert degrees[0]==degrees[1] and residual>=0
        total=residual*F(k*a,4)
        cycles+=filler(k,a,2,total)
    else:
        lam=[F(a-d,2) for d in degrees]
        assert all(x>=0 for x in lam)
        for u,v in combinations(range(3),2):
            w=3-u-v
            coeff=(lam[u]+lam[v]-lam[w])/2
            assert coeff>=0
            if not coeff:
                continue
            for i in range(a):
                cycles.append(([u,k+i,v,k+(i+1)%a],coeff/a))
    return cycles


def join_partition(k,a,core):
    """Exact 1/2-heavy fractional partition, a>=k-1 except K2,I1."""
    assert k>=2 and a>=k-1
    core={edge(*e) for e in core}
    assert all(0<=u<v<k for u,v in core)
    degree=[sum(v in e for e in core) for v in range(k)]
    if k==2 and a==1:
        assert core=={edge(0,1)}
        result=[([0,k,1],F(1))]
    elif k==2 or (k==3 and a<=3):
        result=small_join(k,a,core)
    else:
        one_factors=complete_matchings(k)
        if k%2==0:
            assert not one_factors[-1]
            one_factors=one_factors[:-1]
            t=k//2; cross_per_core=k-1; mode='even'
        elif k>=5 and a<=k+1:
            t=(k-1)//2; cross_per_core=k-1; mode='odd-floor'
        else:
            t=(k+1)//2; cross_per_core=k+1; mode='odd-ceil'
        assert 2<=t<=a and a>=cross_per_core
        result=[]
        for j,factor in enumerate(one_factors):
            matching=factor & core
            matched={v for e in matching for v in e}
            singles=[v for v in range(k) if v not in matched]
            chosen_prefix=[]
            if k%2:
                orig_unmatched=set(range(k))-{v for e in factor for v in e}
                assert orig_unmatched=={j}
                designated=j
                assert designated in singles
                singles.remove(designated)
                if mode=='odd-ceil':
                    chosen_prefix=[designated]
            subsets=half_selections(singles)
            for chosen in subsets:
                blocks=[list(e) for e in sorted(matching)]
                blocks.extend([[v] for v in chosen_prefix+list(chosen)])
                assert len(blocks)==t
                for shift in range(a):
                    c=[]
                    for i,block in enumerate(blocks):
                        c.append(k+(i+shift)%a)
                        c.extend(block)
                    result.append((c,F(1,len(subsets)*a)))
        residual=F(a-cross_per_core,a)
        total=residual*F(k*a,2*t)
        result+=filler(k,a,t,total)
    expected=core|{edge(v,k+i) for v in range(k) for i in range(a)}
    loads=Counter()
    for c,w in result:
        assert w>0
        es=ce(c)
        assert set(es)<=expected
        for e in es:loads[e]+=w
        W=sum(F(1,a+degree[v]) if v<k else F(1,k) for v in c)
        assert W>=F(1,2)
    assert loads=={e:F(1) for e in expected}
    return result


def exhaustive_cores():
    count=0
    for k in range(2,6):
        E=list(combinations(range(k),2))
        for mask in range(1<<len(E)):
            core={e for j,e in enumerate(E) if mask>>j&1}
            for a in range(k-1,k+3):
                if k==2 and a==1 and not core:
                    continue
                join_partition(k,a,core)
                count+=1
    rng=Random(184_847)
    for k in (6,7,8,9):
        E=list(combinations(range(k),2))
        for j in range(12):
            core={e for e in E if rng.randrange(3)!=0}
            for a in (k-1,k,k+1,k+3):
                join_partition(k,a,core)
                count+=1
    print(f'Balanced joins: {count} exact actual cycle partitions, including '
          'all cores on k=2..5 and both odd/even transitions; each original '
          'weight >=1/2 and every rational load 1.')


def overlapping_cells():
    # Shared K_k generator edges partitioned into perfect matchings. Each
    # cell has a=k-1 private independent vertices, below the old 3k bound.
    for k in (4,6,8):
        factors=complete_matchings(k)[:-1]
        a=k-1
        graph=nx.Graph();graph.add_nodes_from(range(k+len(factors)*a))
        loads=Counter(); all_cycles=[]
        for i,matching in enumerate(factors):
            side=list(range(k+i*a,k+(i+1)*a))
            cross={edge(v,u) for v in range(k) for u in side}
            graph.add_edges_from(matching|cross)
            for c,w in join_partition(k,a,matching):
                actual=[v if v<k else side[v-k] for v in c]
                assert sum(v>=k for v in actual)>=k//2
                for e in ce(actual):loads[e]+=w
                all_cycles.append(actual)
        expected={edge(u,v) for u,v in graph.edges()}
        assert all(d%2==0 for _,d in graph.degree())
        assert loads=={e:F(1) for e in expected}
        assert nx.node_connectivity(graph)==k
        assert all(graph.degree(v)==k for v in range(k,len(graph)))
        assert all(sum(F(1,graph.degree(v)) for v in c)>=F(1,2)
                   for c in all_cycles)
        print(f'Overlapping balanced cells: k={k}, n={len(graph)}, '
              f'edges={len(expected)}, {len(all_cycles)} cycle occurrences; '
              'even, k-connected, original half-heavy and exact load 1.')


def split_base(k,a,t):
    """One simple cycle with all k clique vertices and t independent vertices."""
    assert k>=2 and a>=1 and 1<=t<=min(k,a)
    cy=[]
    for i in range(k):
        cy.append(i)
        if i<t-1:cy.append(k+i)
    cy.append(k+t-1)
    return cy


def split_orbit(k,a,t,total):
    """Literal exact core-permutation/side-shift orbit, with coefficient total."""
    assert total>=0
    if not total:return []
    base=split_base(k,a,t)
    perms=list(permutations(range(k)))
    w=F(total,len(perms)*a)
    return [([p[v] if v<k else k+(v-k+j)%a for v in base],w)
            for p in perms for j in range(a)]


def split_near_one(k,a):
    D=a+k-1; target=F(a*k,D); low=target.numerator//target.denominator
    frac=target-low; total=F(D,2)
    assert 1<=low<=min(k,a)
    cycles=split_orbit(k,a,low,total*(1-frac))
    if frac:
        cycles+=split_orbit(k,a,low+1,total*frac)
    return cycles


def split_one_packing(k,a):
    assert k>=2 and a>=2
    D=a+k-1;t=(k*(a-1)+D-1)//D
    assert 1<=t<=min(k,a)
    lam=F(a*k,2*t)
    if k>t:lam=min(lam,F(k*(k-1),2*(k-t)))
    return split_orbit(k,a,t,lam)


def split_expected(k,a):
    core={edge(u,v) for u,v in combinations(range(k),2)}
    cross={edge(u,k+j) for u in range(k) for j in range(a)}
    return core|cross


def verify_split_near_one():
    frac=0; occurrences=0; one=0; arith=0
    for k in range(2,7):
        for a in range(1,10):
            expected=split_expected(k,a);D=a+k-1;loads=Counter()
            for cy,w in split_near_one(k,a):
                for e in ce(cy):loads[e]+=w
                W=sum(F(1,D) if v<k else F(1,k) for v in cy)
                assert W>=1+F(1,D)-F(1,k)
                assert len(cy)<=2*k and len(cy)<=2*D
                occurrences+=1
            assert loads=={e:F(1) for e in expected}
            frac+=1
            if a>=2:
                loads=Counter()
                for cy,w in split_one_packing(k,a):
                    for e in ce(cy):loads[e]+=w
                    W=sum(F(1,D) if v<k else F(1,k) for v in cy)
                    assert W>=1
                assert set(loads)<=expected and all(v<=1 for v in loads.values())
                residual=sum(F(1)-loads[e] for e in expected)
                assert residual<=D
                one+=1
    for k in range(2,401):
        for a in range(2,401):
            D=a+k-1;t=(k*(a-1)+D-1)//D
            delta=a*k-t*D
            assert 1<=t<=min(k,a)
            if delta>=0:
                assert t<k
                R=F(k*delta,k-t)
                assert D*(k-t)-k*delta==(k-1)*(t*D-k*(a-1))
                assert R<=D
            else:
                R=F(k*(-delta),2*t)
                assert -delta<a-1
                assert R<=F(D,2)
            arith+=1
    print(f'Complete split graphs: {frac} actual exact near-one partitions '
          f'({occurrences} cycle occurrences), {one} literal 1-heavy '
          f'packings with residual <=n-1, and {arith} exact arithmetic cases.')


def verify_original_block_transfer():
    # Two even split blocks sharing exactly one vertex.  The shared vertex
    # is a low-degree side vertex in block 0 and a high-degree core vertex
    # in block 1; many actual block-0 cycles become light in the original host.
    k0,a0=6,17;k1,a1=4,31;c=F(4,5)
    V0=list(range(k0+a0));root=k0
    new=list(range(k0+a0,k0+a0+k1+a1-1))
    V1=[root]+new
    blocks=[(k0,a0,V0),(k1,a1,V1)]
    G=nx.Graph()
    for k,a,V in blocks:
        G.add_nodes_from(V)
        G.add_edges_from((V[u],V[v]) for u,v in split_expected(k,a))
    assert nx.is_connected(G) and all(d%2==0 for _,d in G.degree())
    k,a,V=blocks[0];D=a+k-1; s=F(31,33)-c
    kept=Counter();dropped=F(0);num=0;total_w=Counter()
    for cy,w in split_near_one(k,a):
        actual=[V[v] for v in cy]
        W=sum(F(1,G.degree(v)) for v in actual)
        local=sum(F(1,D) if v<k else F(1,k) for v in cy)
        assert local>=F(31,33)
        for e in ce(actual):total_w[e]+=w
        if W>=c:
            for e in ce(actual):kept[e]+=w
        else:
            dropped+=w*len(actual);num+=1
    assert num>0 and dropped>0
    assert total_w=={edge(V[u],V[v]):F(1) for u,v in split_expected(k,a)}
    P=sum(F((D if i<k else k)*(G.degree(v)-(D if i<k else k)),
            G.degree(v)) for i,v in enumerate(V))
    assert dropped<=P/s
    print(f'Original-degree transfer: even two-block host with n={len(G)}, '
          f'{num} discarded actual cycle occurrences, lost edge mass {dropped}, '
          'and the claimed block-charge bound holds.')


def main():
    exhaustive_cores()
    overlapping_cells()
    verify_split_near_one()
    verify_original_block_transfer()
    print('All balanced join checks passed; no universal small-c theorem '
          'is asserted.')


if __name__=='__main__':
    main()
