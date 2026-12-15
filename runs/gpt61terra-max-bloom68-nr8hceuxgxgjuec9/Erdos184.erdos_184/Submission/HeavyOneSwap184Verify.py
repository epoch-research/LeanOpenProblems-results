#!/usr/bin/env python3
"""Literal finite check of HeavyOneSwap184Research.md; no asymptotic inference."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import networkx as nx
from WeightedPotential184Verify import hamilton_factors


def e(a,b):
    return tuple(sorted((a,b)))


def cyc_edges(C):
    assert len(C)>=3 and len(set(C))==len(C)
    return {e(x,y) for x,y in zip(C,C[1:]+C[:1])}


def walecki_even_minus_matching(n):
    assert n%2==0
    k=n//2; modulus=n-1; inf=n-1
    factors=[]
    for j in range(k-1):
        C=[inf,j]
        for z in range(1,k):
            C.extend([(j-z)%modulus,(j+z)%modulus])
        assert len(C)==n and len(set(C))==n
        factors.append(C)
    E={e(a,b) for a,b in combinations(range(n),2)}
    seen=Counter(x for C in factors for x in cyc_edges(C))
    assert max(seen.values())==1
    matching=E-set(seen)
    assert len(matching)==n//2
    assert all(sum(v in x for x in matching)==1 for v in range(n))
    return factors,sorted(matching)


def check(a,b,c):
    assert a%2==b%2==0 and b&(b-1)==0
    n=a+b; D=b//4; d=D-a
    assert d>0 and d%2==0 and d<b//2
    assert Fraction(2*a,n-2)<c<=Fraction(1,4)
    M_A={e(i,i+1) for i in range(0,a,2)}
    M_B={e(a+i,a+(i+b//2)%b) for i in range(b)}
    G={e(i,j) for i,j in combinations(range(n),2)}-M_A-M_B
    H={e(i,j) for i,j in combinations(range(a),2)}-M_A
    R={e(a+i,a+(i+s)%b) for s in range(1,d,2) for i in range(b)}
    EB={e(i,j) for i,j in combinations(range(b),2)}
    MB={e(i,(i+b//2)%b) for i in range(b)}
    RB={e(i,(i+s)%b) for s in range(1,d,2) for i in range(b)}
    Rp=EB-MB-RB
    degree=b-2-d
    assert degree%2==0 and degree>=b//2
    Qb=hamilton_factors(b,Rp,degree,seconds=30)
    Q=[[a+x for x in cycle] for cycle in Qb]
    p=[]
    for j in range(d//2):
        p.extend([2*j,d-1-2*j])
    p.append(d)
    assert sorted(p)==list(range(d+1))
    P=[]; longpaths=[]
    for j in range(b//2):
        C=[]
        for i in range(a): C += [i,a+(2*j+i)%b]
        Bpath=[a+(2*j+a-1+x)%b for x in p]
        C.extend(Bpath[1:]); P.append(C)
        longpaths.append({e(x,y) for x,y in zip(Bpath,Bpath[1:])})
        assert len(C)==a+D and Fraction(len(C),n-2)>=c
    cycles=P+Q
    loads=Counter(edge for C in cycles for edge in cyc_edges(C))
    assert all(x==1 for x in loads.values())
    assert set(loads)==G-H
    assert all(Fraction(len(C),n-2)>=c for C in Q)
    count=0
    for C,L in zip(P,longpaths):
        J=nx.Graph(); J.add_edges_from(H|cyc_edges(C))
        assert len(L)==d
        for cycle in nx.simple_cycles(J):
            assert len(cycle)<=len(C)
            if Fraction(len(cycle),n-2)>=c:
                assert L<=cyc_edges(cycle)
            count+=1
    # H and every released Q lie on disjoint vertex sets.  All H cycles are light.
    assert Fraction(a,n-2)<c
    # Relabel Walecki's matching to the actual one.  All Hamilton cycles are 1-heavy.
    good,missing=walecki_even_minus_matching(n)
    target=sorted(M_A|M_B)
    perm={}
    for (u,v),(x,y) in zip(missing,target): perm[u]=x; perm[v]=y
    good=[[perm[v] for v in C] for C in good]
    final=Counter(edge for C in good for edge in cyc_edges(C))
    assert set(final)==G and all(z==1 for z in final.values())
    assert all(Fraction(len(C),n-2)>=1 for C in good)
    print(f'c={c} n={n} m={len(G)} residual={len(H)} bad_cycles={len(cycles)} '
          f'one-deletion cycles audited={count} full_hamilton_cycles={len(good)}')


if __name__=='__main__':
    check(4,32,Fraction(1,4))
    print('all finite one-deletion and unrestricted repair checks passed')
