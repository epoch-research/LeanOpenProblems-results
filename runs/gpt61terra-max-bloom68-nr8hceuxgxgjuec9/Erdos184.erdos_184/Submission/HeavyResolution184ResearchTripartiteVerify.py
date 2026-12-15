#!/usr/bin/env python3
"""Exact tests of complete-three-cut comparison and detachment templates.

No optimization package is used.  Fractional cycles and the two small
integral examples are literal simple cycles.  The finite template checks do
not implement or replace the general detachment theorem cited in the note.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

import networkx as nx
from HeavyResolution184ResearchJoinVerify import join_partition


def edge(u,v):
    assert u != v
    return (u,v) if u<v else (v,u)


def ce(c):
    assert len(c)>=3 and len(c)==len(set(c))
    return [edge(c[i],c[(i+1)%len(c)]) for i in range(len(c))]


def cross_edges(a,b,c):
    groups=[range(0,a),range(a,a+b),range(a+b,a+b+c)]
    return {edge(u,v) for i,j in combinations(range(3),2)
            for u in groups[i] for v in groups[j]}


def robust_partition(a,b,c):
    """Cycles partition the complete three-cut even in the host K_n."""
    assert a>=b>=c>=1 and a<=b+c
    n=a+b+c
    A=list(range(a)); B=list(range(a,a+b)); C=list(range(a+b,n))
    if b==1:
        assert (a,b,c) in ((1,1,1),(2,1,1))
        if a==1:
            return [(A+B+C,F(1))]
        return [([A[0],B[0],C[0]],F(1,2)),
                ([A[1],B[0],C[0]],F(1,2)),
                ([A[0],B[0],A[1],C[0]],F(1,2))]
    t=max(2,(n+2)//4)
    r=min(c,t); s=t-r
    assert 2<=t<=b<=a and 1<=r<=c
    budget=F(c*s*(a+b),r*a*b)
    assert budget<=1
    cycles=[]
    for x,y,z in product(range(a),range(b),range(c)):
        # Each A-core vertex alternates with a selected C or B vertex.
        other=[C[(i+z)%c] for i in range(r)]
        other += [B[(i+y)%b] for i in range(s)]
        ca=[]
        for i,v in enumerate(other):ca += [A[(i+x)%a],v]
        cycles.append((ca,F(1,2*r*b)))
        # The second pattern swaps the roles of A and B.
        other=[C[(i+z)%c] for i in range(r)]
        other += [A[(i+x)%a] for i in range(s)]
        cb=[]
        for i,v in enumerate(other):cb += [B[(i+y)%b],v]
        cycles.append((cb,F(1,2*r*a)))
    if budget<1:
        for x,y in product(range(a),range(b)):
            cf=[]
            for i in range(t):cf += [A[(i+x)%a],B[(i+y)%b]]
            cycles.append((cf,(1-budget)/(2*t)))
    return cycles


def verify_robust():
    graphs=0; occurrences=0
    for a in range(1,9):
        for b in range(1,a+1):
            for c in range(1,b+1):
                if a>b+c:continue
                n=a+b+c; expected=cross_edges(a,b,c)
                loads=Counter()
                for cy,w in robust_partition(a,b,c):
                    assert w>0
                    es=ce(cy)
                    assert set(es)<=expected
                    for e in es:loads[e]+=w
                    # K_n is the worst possible n-vertex host for original
                    # reciprocal weights; this also checks arbitrary interiors.
                    assert F(len(cy),n-1)>=F(1,2)
                    occurrences+=1
                assert loads=={e:F(1) for e in expected}
                graphs+=1
    print(f'Robust three-cut: {graphs} balanced triples and {occurrences} '
          'literal rational cycle occurrences; every cross edge has load 1 '
          'and every cycle is half-heavy even in the complete host.')


def verify_all_tripartite():
    count=0
    for a in range(1,10):
        for b in range(1,a+1):
            for c in range(1,b+1):
                if a<=b+c:
                    # These are independently materialized through a<=8 above;
                    # one extra set of edge/weight tests covers a=9.
                    cycles=robust_partition(a,b,c)
                    loads=Counter(); n=a+b+c
                    for cy,w in cycles:
                        for e in ce(cy):loads[e]+=w
                        assert F(len(cy),n-1)>=F(1,2)
                        W=sum(F(1,n-a) if v<a else
                              F(1,n-b) if v<a+b else F(1,n-c)
                              for v in cy)
                        assert W>=F(1,2)
                    assert loads=={e:F(1) for e in cross_edges(a,b,c)}
                else:
                    # Independent side size a, arbitrary core K_{b,c}.
                    core={edge(u,v) for u in range(b) for v in range(b,b+c)}
                    join_partition(b+c,a,core)
                count+=1
    print(f'All complete tripartite graphs with largest part <=9: '
          f'{count} actual exact half-heavy partitions, including unbalanced '
          'joins and both overlap-boundary cases.')


def near_one_tripartite(a,b,c):
    """Exact orbit partition, all small-part vertices used; no optimizer."""
    assert a>=b>=c>=1
    X=F(a*(b+c),a+b);Y=F(b*(a+c),a+b)
    u=X.numerator//X.denominator;v=Y.numerator//Y.denominator
    rx=X-u;ry=Y-v
    points=sorted({F(0),rx,ry,F(1)})
    cycles=[];mass=F(0);ex=F(0);ey=F(0)
    for l,r in zip(points,points[1:]):
        if l==r:continue
        mid=(l+r)/2
        x=u+int(mid<rx);y=v+int(mid<ry)
        assert a>=x>=y>=1 and x>=c and x<=y+c
        h=y+c-x
        assert 0<=h<=min(y,c)
        # Each of x slots following an A vertex is B, C, or B-C.
        slots=[[a+i,a+b+i] for i in range(h)]
        slots += [[a+i] for i in range(h,y)]
        slots += [[a+b+i] for i in range(h,c)]
        assert len(slots)==x
        base=[]
        for i,slot in enumerate(slots):base += [i]+slot
        assert len(base)==x+y+c and len(set(base))==len(base)
        prob=r-l;mass+=prob;ex+=prob*x;ey+=prob*y
        w=F(a+b,2)*prob/(a*b*c)
        for da,db,dc in product(range(a),range(b),range(c)):
            cy=[(z+da)%a if z<a else
                a+(z-a+db)%b if z<a+b else
                a+b+(z-a-b+dc)%c for z in base]
            cycles.append((cy,w))
    assert mass==1 and ex==X and ey==Y
    return cycles


def heavy_big_cut(a,b,c):
    """An exact 1-heavy partition of all AB and AC edges, a>=2."""
    assert a>=b>=c>=1 and a>=2
    k=b+c;t=min(a,k);assert t>=2
    cycles=[]
    for x,y in product(range(a),range(k)):
        cy=[]
        for i in range(t):cy += [(i+x)%a,a+(i+y)%k]
        cycles.append((cy,F(1,2*t)))
    return cycles


def verify_tripartite_near_one():
    instances=0;occurrences=0;exact_one=0;cut_fallback=0
    for a in range(1,10):
        for b in range(1,a+1):
            for c in range(1,b+1):
                expected=cross_edges(a,b,c);loads=Counter();n=a+b+c
                lower=1+F(c,a+b)-F(1,b+c)-F(1,a+c)
                cyc=near_one_tripartite(a,b,c)
                for C,w in cyc:
                    for e in ce(C):loads[e]+=w
                    W=sum(F(1,n-a) if v<a else F(1,n-b) if v<a+b
                          else F(1,n-c) for v in C)
                    assert W>=lower and W>1-F(2,b+c)
                    assert len(C)<=2*(b+c)
                    if c*(b+c)>=2*(a+b):assert W>=1
                    occurrences+=1
                assert loads=={e:F(1) for e in expected}
                if c*(b+c)>=2*(a+b):
                    exact_one+=1
                elif a>=2:
                    loads=Counter()
                    for C,w in heavy_big_cut(a,b,c):
                        for e in ce(C):loads[e]+=w
                        W=sum(F(1,n-a) if v<a else F(1,n-b) if v<a+b
                              else F(1,n-c) for v in C)
                        assert W>=1
                    cross={e for e in expected if e[0]<a}
                    assert loads=={e:F(1) for e in cross}
                    assert len(expected-cross)==b*c<2*(a+b)
                    cut_fallback+=1
                else:
                    assert (a,b,c)==(1,1,1)
                    assert len(cyc)==1 and F(3,2)>1
                instances+=1
    arithmetic=0
    for a in range(1,101):
        for b in range(1,a+1):
            for c in range(1,b+1):
                X=F(a*(b+c),a+b);Y=F(b*(a+c),a+b)
                u=X.numerator//X.denominator;v=Y.numerator//Y.denominator
                rx=X-u;ry=Y-v;ps=sorted({F(0),rx,ry,F(1)})
                for l,r in zip(ps,ps[1:]):
                    mid=(l+r)/2;x=u+int(mid<rx);y=v+int(mid<ry)
                    assert a>=x>=y>=1 and x>=c and x<=y+c
                arithmetic+=1
    a=5;g=nx.Graph();g.add_edges_from(cross_edges(a,1,1))
    assert all(d%2==0 for _,d in g.degree())
    bc=edge(a,a+1);heavy_bc=0;bc_cycles=0
    for C in nx.simple_cycles(g.to_directed()):
        if len(C)<3:continue
        es=ce(C)
        if bc in es:
            bc_cycles+=1
            W=sum(F(1,g.degree(v)) for v in C)
            heavy_bc+=int(W>=1)
            assert len(C)==3 and W==F(5,6)
    assert bc_cycles>0 and heavy_bc==0
    print(f'Near-one tripartite comparison: {instances} exact cycle-orbit '
          f'partitions ({occurrences} occurrences), {exact_one} directly '
          f'1-heavy, {cut_fallback} 1-heavy full-cut fallback cases; '
          f'{arithmetic} exact rounding parameter triples; exhaustive '
          'K_{5,1,1} gives fractional deficit exactly 1.')


def verify_parameter_arithmetic():
    count=0
    for a in range(1,151):
        for b in range(1,a+1):
            for c in range(max(1,a-b),b+1):
                if a>b+c:continue
                if b==1:continue
                n=a+b+c; t=max(2,(n+2)//4);r=min(c,t);s=t-r
                assert 2<=t<=b and 4*t>=n-1
                assert F(c*s*(a+b),r*a*b)<=1
                if c<=t and t>2:
                    assert 4*a*b >= (a+b)*(a+b-3*c+2)
                count+=1
    print(f'Three-cut arithmetic: {count} balanced triples through a=150; '
          'the cross-credit budget is nonnegative in every case.')


def pair(x,y):
    return tuple(sorted((x,y)))


def patterns(q,r):
    P=[f'P{i}' for i in range(2)]; Q=[f'Q{i}' for i in range(2)]
    R=[f'R{i}' for i in range(2)]
    sizes={**{p:q for p in P+Q},**{z:r for z in R}}
    caps={pair(p,z):sizes[p]*sizes[z]
          for X,Y in ((P,Q),(P,R),(Q,R)) for p in X for z in Y}
    out=[]
    for i,j,l in product(range(2),repeat=3):
        h={pair(P[i],Q[j]):2*q-r,pair(P[i],R[l]):r,
           pair(Q[j],R[l]):r}
        out.append(('I',h,F(r,2)))
    for i,j in product(range(2),repeat=2):
        h={pair(P[i],Q[j]):2*(q-r)}
        for z in R:
            h[pair(P[i],z)]=r;h[pair(Q[j],z)]=r
        out.append(('II',h,F(q-r,2)))
    return sizes,caps,out


def verify_templates():
    count=0; exact=0
    for q in range(1,101):
        for r in range(1,q+1):
            sizes,caps,ps=patterns(q,r)
            fractional=Counter();integral=Counter()
            for ty,h,coef in ps:
                assert all(0<=v<=caps[e] for e,v in h.items())
                graph=nx.Graph();graph.add_edges_from(e for e,v in h.items() if v)
                assert nx.is_connected(graph)
                for v in sizes:
                    degree=sum(val for e,val in h.items() if v in e)
                    assert degree in (0,2*sizes[v])
                L=sum(h.values())
                assert L==(2*q+r if ty=='I' else 2*q+2*r)
                assert F(L,4*q+2*r-1)>=F(1,2)
                for e,val in h.items():
                    fractional[e]+=coef*val
                    integral[e]+=(coef.numerator//coef.denominator)*val
            assert fractional=={e:F(v) for e,v in caps.items()}
            assert all(integral[e]<=v for e,v in caps.items())
            deficit=sum(v-integral[e] for e,v in caps.items())
            assert deficit<=4*(4*q+2*r)
            ideal=(F(r,2)%1)*8*(2*q+r)+(F(q-r,2)%1)*4*(2*q+2*r)
            assert deficit==ideal
            if q%2==0 and r%2==0:
                assert deficit==0;exact+=1
            count+=1
    print(f'Detachment templates: {count} (q,r) cases through q=100; '
          f'exact aggregate loads, connected even-degree colors, and <=4n '
          f'floor loss; {exact} cases have zero residual.')


def literal_type_I():
    # q=r=2. Each color is a triangle of matchings on six actual vertices;
    # matching parities give a single six-cycle and complementary edge loads.
    q=r=2; a=b=c=4
    def A(i,h):return 2*i+h
    def B(j,h):return 4+2*j+h
    def C(l,h):return 8+2*l+h
    loads=Counter(); cycles=[]
    for i,j,l in product(range(2),repeat=3):
        H=nx.Graph()
        for h in range(2):
            H.add_edge(A(i,h),B(j,h^((l+i+j)%2)))
            H.add_edge(A(i,h),C(l,h^((j+l)%2)))
            H.add_edge(B(j,h),C(l,h^((i+1)%2)))
        assert len(H)==6 and H.number_of_edges()==6
        assert nx.is_connected(H) and all(d==2 for _,d in H.degree())
        start=min(H); cy=[start];prev=None;cur=start
        while True:
            w=next(v for v in H[cur] if v!=prev)
            if w==start:break
            cy.append(w);prev,cur=cur,w
        for e in ce(cy):loads[e]+=1
        assert F(len(cy),a+b+c-1)>=F(1,2)
        cycles.append(cy)
    assert loads=={e:1 for e in cross_edges(a,b,c)}
    print('Literal Type I: eight disjoint six-cycles exactly cover '
          'K_{4,4,4}, with original complete-host weight 6/11.')


def literal_type_II():
    # q=3,r=1: only the four Type-II colors survive floor rounding.
    q=3;r=1;a=b=6;c=2
    def A(i,h):return 3*i+h
    def B(j,h):return 6+3*j+h
    def C(l):return 12+l
    loads=Counter()
    for i,j in product(range(2),repeat=2):
        cy=[C(0),A(i,j),B(j,2),A(i,2),B(j,1-i),
            C(1),A(i,1-j),B(j,i)]
        for e in ce(cy):loads[e]+=1
        assert F(len(cy),a+b+c-1)>=F(1,2)
    assert max(loads.values())==1
    expected=cross_edges(a,b,c)
    assert set(loads)<=expected and len(expected)-sum(loads.values())==28
    print('Literal Type II: four disjoint eight-cycles in K_{6,6,2} '
          'leave exactly 28 edges, matching the floor-template calculation.')


def translated_symmetric_cycles(a,c):
    """Literal cyclic refactorization; weights still use the original host.

    For even a+c it partitions K_{a,a,c}; for odd a+c and c>=2 it
    leaves one perfect AB matching.  The c=1 odd case is treated separately.
    """
    assert a>=c>=1 and ((a+c)%2==0 or c>=2)
    t=(a+c)//2
    def A(i):return i
    def B(j):return a+j
    def C(k):return 2*a+k
    path=[]
    for i in range(t):path += [A(i),B(t-1-i)]
    base=[]
    for i,v in enumerate(path):
        base.append(v)
        if i<c-1:base.append(C(i))
    base.append(C(c-1))
    assert len(base)==len(set(base))==2*t+c
    out=[]
    for shift in range(a):
        cy=[]
        for v in base:
            if v<a:cy.append((v+shift)%a)
            elif v<2*a:cy.append(a+(v-a+shift)%a)
            else:cy.append(v)
        out.append(cy)
    return out


def fractional_symmetric_cycles(a,c):
    """An exact orbit partition at threshold 1, even when a+c is odd."""
    assert a>=c>=1
    if (a+c)%2==0:
        base=translated_symmetric_cycles(a,c)[0]
    else:
        # A path with one extra A vertex, with C_{c-1} closing its ends.
        t=(a+c-1)//2
        path=[]
        for i in range(t):path += [i,a+i]
        path.append(t)
        base=[]
        for i,v in enumerate(path):
            base.append(v)
            if i<c-1:base.append(2*a+i)
        base.append(2*a+c-1)
    assert len(base)==len(set(base))==a+2*c
    out=[]
    for swap,da,db,dc in product(range(2),range(a),range(a),range(c)):
        cy=[]
        for v in base:
            if v<a:
                cy.append((a if swap else 0)+(v+(db if swap else da))%a)
            elif v<2*a:
                cy.append((0 if swap else a)+(v-a+(da if swap else db))%a)
            else:
                cy.append(2*a+(v-2*a+dc)%c)
        out.append((cy,F(1,2*a*c)))
    return out


def verify_symmetric_one_heavy():
    frac=0; occurrences=0
    for a in range(1,11):
        for c in range(1,a+1):
            loads=Counter();expected=cross_edges(a,a,c)
            for cy,w in fractional_symmetric_cycles(a,c):
                for e in ce(cy):loads[e]+=w
                W=sum(F(1,a+c) if v<2*a else F(1,2*a) for v in cy)
                assert W==1+F(c,2*a) and len(cy)==a+2*c
                occurrences+=1
            assert loads=={e:F(1) for e in expected}
            frac+=1
    exact=0;odd_exact=0;special=0
    for a in range(1,41):
        for c in range(1,a+1):
            expected=cross_edges(a,a,c);loads=Counter()
            if (a+c)%2==0 or c>=2:
                cycles=translated_symmetric_cycles(a,c)
                for cy in cycles:
                    for e in ce(cy):loads[e]+=1
                    W=sum(F(1,a+c) if v<2*a else F(1,2*a) for v in cy)
                    assert W>=1
                assert max(loads.values())==1 and set(loads)<=expected
                residual=expected-set(loads)
                if (a+c)%2==0:
                    assert not residual and all(len(cy)==a+2*c for cy in cycles)
                    exact+=1
                else:
                    assert len(residual)==a
                    assert all(u<a and a<=v<2*a for u,v in residual)
                    assert len({u for u,v in residual})==a
                    assert len({v for u,v in residual})==a
                    odd_exact+=1
            else:
                # Here a=2q and c=1. Pair opposite translates of the
                # graceful AB path with one previously-unused matching edge.
                assert a%2==0 and c==1
                q=a//2
                for j in range(q):
                    cy=[2*a]
                    for shift in (j,j+q):
                        for i in range(q):
                            cy += [(i+shift)%a,a+(q-1-i+shift)%a]
                    for e in ce(cy):loads[e]+=1
                    assert len(cy)==2*a+1
                    assert F(2*a,a+1)+F(1,2*a)>1
                assert max(loads.values())==1 and set(loads)<=expected
                residual=expected-set(loads)
                assert len(residual)==3*q
                assert sum(2*a in e for e in residual)==a
                assert sum(v<2*a for u,v in residual)==q
                special+=1
    print(f'Symmetric one-heavy orbits: {frac} exact fractional partitions, '
          f'{occurrences} actual rational cycle occurrences; every load is 1.')
    print(f'Explicit one-heavy cyclic refactorization: {exact} even hosts fully '
          f'partitioned; {odd_exact} odd hosts with exact matching deficit a; '
          f'{special} odd c=1 hosts with residual 3a/2.')


def verify_original_odd_sizes():
    count=0
    for a in range(2,201):
        for c in range(1,a+1):
            aa=a-a%2;cc=c-c%2
            if cc:
                # Type I is the lighter pattern in original K_{a,a,c}.
                W=F(aa,a+c)+F(cc,4*a)
                assert W>=F(1,2)
            else:
                assert c==1 and aa>=2
                assert F(2*aa,a+1)>=F(1,2)
            count+=1
    print(f'Original-degree odd/even deletions: {count} parameter pairs; '
          'every retained template cycle is half-heavy before deletion.')


def main():
    verify_robust()
    verify_all_tripartite()
    verify_tripartite_near_one()
    verify_parameter_arithmetic()
    verify_templates()
    literal_type_I()
    literal_type_II()
    verify_symmetric_one_heavy()
    verify_original_odd_sizes()
    print('All three-cut and global-template checks passed; the general '
          'small-c fractional and rounding questions remain open.')


if __name__=='__main__':main()
