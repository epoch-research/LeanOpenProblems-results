#!/usr/bin/env python3
"""Exact finite certificates for lexicographic Hamilton switches.

The proofs for all orders use the cited four-regular abelian Cayley and
Baranyai--Szasz theorems; this script checks the switched circulants, literal
Hamilton cycles, original-degree masses, and rational edge loads, including
static odd-base/even-fiber certificates. No optimizer is used. Exhaustive
finite tests do not resolve the universal graph question.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd

import Amplification184Verify as av
import Nonabelian184ResearchVerify as nh
from HeavyResolution184ResearchHamiltonVerify import prime_hamilton
from HeavyResolution184ResearchExtensionVerify import ternary4_template


# Static Hamilton factorizations for odd base/even fiber, encoding (i,z)
# by q*i+z.  The proof for all orders uses Baranyai--Szasz; the verifier
# checks these finite certificates edge by edge and imports no optimizer.
ODD_EVEN_CROSS = {
 (3,2): [[0,4,3,1,2,5],[0,2,4,1,5,3]],
 (3,4): [[0,8,1,4,11,3,7,2,6,10,5,9],
         [0,11,2,5,8,4,9,3,10,7,1,6],
         [0,7,8,2,10,4,3,6,9,1,11,5],
         [0,10,1,5,3,8,6,11,7,9,2,4]],
 (5,4): [[0,16,3,19,14,8,12,11,7,10,6,1,18,15,17,13,9,5,2,4],
         [0,6,11,4,3,18,13,10,14,16,12,19,2,17,1,7,9,15,8,5],
         [0,19,1,16,15,11,13,8,4,9,6,2,18,14,17,12,10,5,3,7],
         [0,17,3,6,8,7,2,16,13,19,15,10,4,1,5,11,14,9,12,18]],
}
ODD_EVEN_AUG = {
 (3,4): [[0,4,2,5,11,3,8,9,7,1,10,6],
         [0,7,2,10,9,3,5,1,6,8,4,11],
         [0,5,6,2,8,11,7,10,3,4,1,9],
         [0,10,4,9,5,8,7,6,3,2,11,1],
         [0,8,1,2,9,6,11,10,5,4,7,3]],
 (5,4): [[0,1,18,2,7,11,6,10,4,5,8,15,14,9,13,16,12,17,3,19],
         [0,18,3,4,8,14,11,5,9,15,10,7,6,2,16,1,19,12,13,17],
         [0,7,1,17,2,19,13,8,12,18,14,10,5,3,16,15,11,4,9,6],
         [0,5,2,4,1,6,3,7,8,9,12,11,10,13,18,15,17,14,19,16],
         [0,3,2,1,5,6,8,11,13,14,16,17,18,19,15,12,10,9,7,4]],
}


def edge(a,b):
    return av.edge(a,b)


def ce(c):
    return av.cycle_edges(c)


def circulant_factors(q,N,k):
    """Two actual Hamilton cycles for +/-1 and +/-kN on Z_(qN).

    The finite checks switch adjacent fibers.  q may be composite, and k
    need not be a unit; no involution k=q/2 is allowed.
    """
    assert q >= 2 and N >= 3 and 1 <= k < q and (2*k)%q != 0
    g=gcd(k,q); p=q//g; d=N*g; k=k//g
    k=min(k%p,(-k)%p)
    assert p>=3 and gcd(k,p)==1 and 0<k<p/2
    n=N*q
    A={edge(i,(i+1)%n) for i in range(n)}
    B={edge(i,(i+k*d)%n) for i in range(n)}
    expected=A|B
    assert len(A)==len(B)==n and not A&B
    def v(i,j): return i+(j%p)*d
    for i in range(d-1):
        j=(i%2)*k
        horizontal={edge(v(i,j),v(i+1,j)),edge(v(i,j+k),v(i+1,j+k))}
        vertical={edge(v(i,j),v(i,j+k)),edge(v(i+1,j),v(i+1,j+k))}
        assert horizontal<=A and vertical<=B
        A=(A-horizontal)|vertical
        B=(B-vertical)|horizontal
        assert len(nh.trace_two_regular(A))==1
        assert len(nh.trace_two_regular(B))==d-i-1
    a,b=nh.trace_two_regular(A),nh.trace_two_regular(B)
    assert len(a)==len(b)==1 and len(a[0])==len(b[0])==n
    assert A|B==expected and not A&B
    return a[0],b[0]


def base_info(cycles):
    vertices=set(cycles[0][0]); N=len(vertices)
    assert N>=3
    loads=Counter()
    for c,w in cycles:
        assert len(c)==N and set(c)==vertices and w>0
        for e in ce(c): loads[e]+=w
    assert set(loads.values())=={1}
    degree={v:sum(v in e for e in loads) for v in vertices}
    assert len(set(degree.values()))==1
    d=next(iter(degree.values()))
    assert sum(w for _,w in cycles)==Fraction(d,2)
    return vertices,set(loads),d


def bundle(base,q):
    N=len(base)
    if q%2==0 and N%2==1:
        patterns=ODD_EVEN_CROSS[N,q]
        out=[[(base[t//q],t%q) for t in c] for c in patterns]
        expected={edge((base[i],z),(base[(i+1)%N],w))
                  for i in range(N) for z in range(q) for w in range(q)}
        assert all(len(c)==len(set(c))==N*q for c in out)
        assert Counter(e for c in out for e in ce(c))=={e:1 for e in expected}
        return out
    if N%2==0:
        alpha=[x for _ in range(N//2) for x in (1,-1)]
    else:
        alpha=[1,1,-2]+[x for _ in range((N-3)//2) for x in (1,-1)]
    beta=[1]+[0]*(N-1)
    assert len(alpha)==len(beta)==N
    assert all(gcd(a,q)==1 for a in alpha)
    assert sum(alpha)%q==0 and sum(beta)%q==1
    out=[]
    for color in range(q):
        c=[];z=0
        for period in range(q):
            for i,v in enumerate(base):
                c.append((v,z))
                z=(z+alpha[i]*color+beta[i])%q
        assert z==0 and len(c)==len(set(c))==N*q
        assert all(c[(i+N)%(N*q)]==(c[i][0],(c[i][1]+1)%q)
                   for i in range(N*q))
        out.append(c)
    expected={edge((base[i],z),(base[(i+1)%N],w))
              for i in range(N) for z in range(q) for w in range(q)}
    assert Counter(e for c in out for e in ce(c))=={e:1 for e in expected}
    return out


def augmented(base,q,steps):
    N=len(base); b=bundle(base,q); s=len(steps)
    assert len(set(steps))==s and 2*s<=q-1
    if q%2==0 and N%2==1:
        if not steps:
            return b
        assert steps==[1]
        out=[[(base[t//q],t%q) for t in c] for c in ODD_EVEN_AUG[N,q]]
        internal={edge((v,z),(v,(z+1)%q)) for v in base for z in range(q)}
        cross={edge((base[i],z),(base[(i+1)%N],w))
               for i in range(N) for z in range(q) for w in range(q)}
        assert all(len(c)==len(set(c))==N*q for c in out)
        assert Counter(e for c in out for e in ce(c))=={e:1 for e in cross|internal}
        return out
    out=[]
    for i,c in enumerate(b):
        if i<s:
            k=steps[i]
            assert all(c[(j+k*N)%(q*N)]==(c[j][0],(c[j][1]+k)%q)
                       for j in range(q*N))
            a1,a2=circulant_factors(q,N,k)
            out.extend([[c[j] for j in a1],[c[j] for j in a2]])
        else:
            out.append(c)
    internal={edge((v,z),(v,(z+k)%q)) for v in base for z in range(q) for k in steps}
    cross={edge((base[i],z),(base[(i+1)%N],w))
           for i in range(N) for z in range(q) for w in range(q)}
    assert len(out)==q+s
    assert all(len(c)==q*N and len(set(c))==q*N for c in out)
    assert Counter(e for c in out for e in ce(c))=={e:1 for e in cross|internal}
    return out


def lex_edges(vertices,edges,q,steps):
    cross={edge((u,z),(v,w)) for u,v in edges for z in range(q) for w in range(q)}
    inner={edge((v,z),(v,(z+k)%q)) for v in vertices for z in range(q) for k in steps}
    assert not cross&inner
    return cross|inner


def verify_lex(cycles,q,steps,do_integral=False,name=''):
    vertices,edges,d=base_info(cycles)
    N=len(vertices); total=Fraction(d,2)
    assert q>=2 and (q%2==1 or N%2==0)
    assert all(1<=k<(q+1)//2 for k in steps)
    assert len(set(steps))==len(steps)
    expected=lex_edges(vertices,edges,q,steps)
    D=q*d+2*len(steps)
    assert Fraction(q*N,D)>1  # original graph degree
    loads=Counter(); ncycles=0
    for base,w in cycles:
        B=bundle(list(base),q)
        A=augmented(list(base),q,steps)
        for c in B:
            if total>1:
                for e in ce(c): loads[e]+=w*(1-Fraction(1,total))
                ncycles+=1
        for c in A:
            for e in ce(c): loads[e]+=w/total
            ncycles+=1
    assert loads=={e:Fraction(1) for e in expected}
    if do_integral:
        assert all(w==1 for _,w in cycles)
        integer_cycles=[]
        for i,(base,_) in enumerate(cycles):
            integer_cycles.extend(augmented(list(base),q,steps) if i==0
                                  else bundle(list(base),q))
        assert Counter(e for c in integer_cycles for e in ce(c))=={e:1 for e in expected}
        assert len(integer_cycles)==q*(d//2)+len(steps)
    print(f'{name}: base N={N}, degree={d}; q={q}, steps={steps}; '
          f'expanded n={N*q}, degree={D}, {ncycles} fractional occurrences; '
          f'exact edge loads 1, original W={Fraction(N*q,D)}'
          + ('; integral partition checked.' if do_integral else '.'))


def verify_general_lex(base_cycles,inner_cycles,do_integral=False,name=''):
    """Fiber may be arbitrary: time-share its fractional Hamilton factors."""
    V,E,d=base_info(base_cycles)
    U,F,f=base_info(inner_cycles)
    N,q=len(V),len(U)
    assert q>=3 and f<=d
    T=Fraction(d,2); R=Fraction(f,2)
    expected=({edge((a,x),(b,y)) for a,b in E for x in U for y in U} |
              {edge((a,x),(a,y)) for a in V for x,y in F})
    D=q*d+f
    assert Fraction(N*q,D)>1
    def relabel(c,Dcycle): return [(v,Dcycle[z]) for v,z in c]
    loads=Counter(); ncycles=0
    for C,x in base_cycles:
        if T>R:
            for c in bundle(list(C),q):
                for e in ce(relabel(c,inner_cycles[0][0])):
                    loads[e]+=x*(1-R/T)
                ncycles+=1
        for J,z in inner_cycles:
            for c in augmented(list(C),q,[1]):
                for e in ce(relabel(c,J)):
                    loads[e]+=x*z/T
                ncycles+=1
    assert loads=={e:Fraction(1) for e in expected}
    if do_integral:
        assert all(x==1 for _,x in base_cycles+inner_cycles)
        assert len(base_cycles)>=len(inner_cycles)
        result=[]
        for i,(C,_) in enumerate(base_cycles):
            if i<len(inner_cycles):
                J=inner_cycles[i][0]
                result.extend(relabel(c,J) for c in augmented(list(C),q,[1]))
            else:
                J=inner_cycles[0][0]
                result.extend(relabel(c,J) for c in bundle(list(C),q))
        assert Counter(e for c in result for e in ce(c))=={e:1 for e in expected}
        assert len(result)==q*(d//2)+f//2
    print(f'{name}: arbitrary inner graph, N={N}, q={q}, degrees {d},{f}; '
          f'{ncycles} Hamilton occurrences, exact edge loads, '
          f'original W={Fraction(N*q,D)}'
          + ('; integral partition checked.' if do_integral else '.'))


def petersen_line_base():
    subs=list(combinations(range(5),2))
    pe=sorted({edge(a,b) for a,b in combinations(subs,2) if not (set(a)&set(b))})
    assert len(pe)==15
    line_edges={edge(i,j) for i,j in combinations(range(15),2)
                if set(pe[i]) & set(pe[j])}
    assert len(line_edges)==30
    seed=[0,1,2,5,3,13,10,9,12,6,8,7,4,14,11]
    assert set(ce(seed))<=line_edges
    cycles=[]
    for perm in permutations(range(5)):
        def move(v):
            a,b=pe[v]
            aa=tuple(sorted(perm[j] for j in a))
            bb=tuple(sorted(perm[j] for j in b))
            return pe.index(edge(aa,bb))
        cycles.append((tuple(move(v) for v in seed),Fraction(1,60)))
    assert base_info(cycles)[1]==line_edges
    # This is an explicit finite proof that an exact fractional Hamilton
    # partition can exist without an integral Hamilton decomposition.
    all_ham=list(av.hamilton_cycles(range(15),line_edges))
    assert len(all_ham)==160
    es=[set(ce(c)) for c in all_ham]
    assert all(es[i]&es[j] for i in range(len(es)) for j in range(i+1,len(es)))
    print('Line graph of Petersen: 160 Hamilton cycles exhaustively checked; '
          'no edge-disjoint pair, but the 120 automorphism translates '
          'give exact fractional load 1.')
    return cycles


def verify_switch_shapes():
    count=0
    for q in range(3,16):
        for N in range(3,9):
            for k in range(1,(q-1)//2+1):
                circulant_factors(q,N,k)
                count+=1
    print(f'4-regular circulant switches: {count} actual factorizations, '
          'including composite fiber orders and nonunit steps.')


def verify_extraspecial(p,d,qgens,steps,axis4=False):
    """Check group edges equal the full-fiber lex graph, then its cycles."""
    qgens=tuple(qgens)
    Q=set(product(range(p),repeat=2*d))
    plus=lambda x,y:tuple((a+b)%p for a,b in zip(x,y))
    quotient_edges={edge(v,plus(v,g)) for v in Q for g in qgens}
    expected=lex_edges(Q,quotient_edges,p,steps)
    group_vertices=list(product(range(p),repeat=2*d+1))
    gens=[tuple(g)+(z,) for g in qgens for z in range(p)]
    gens += [(0,)*(2*d)+(k,) for k in steps]
    def as_lex(v): return (v[:-1],v[-1])
    group_edges={edge(as_lex(v),as_lex(nh.extra_mul(v,g,p,d)))
                 for v in group_vertices for g in gens}
    assert group_edges==expected
    if axis4:
        assert p==3 and d==2
        local=[(tuple(av.base_digits(x,p,4) for x in c),Fraction(1))
               for c in ternary4_template()]
    else:
        local=prime_hamilton(p,qgens)
    span,span_edges,_=base_info(local)
    unseen=set(Q); components=0
    while unseen:
        rep=min(unseen)
        coset={plus(rep,x) for x in span}
        assert len(coset)==len(span) and coset<=unseen
        unseen-=coset
        translated=[(tuple(plus(rep,x) for x in c),w) for c,w in local]
        _,translated_edges,_=base_info(translated)
        assert translated_edges=={e for e in quotient_edges if e[0] in coset}
        components+=1
        verify_lex(translated,p,steps,axis4,
                   f'extraspecial H_{{{p},{d}}} component {components}')
    assert components*len(span)==len(Q)
    print(f'extraspecial graph identity: p={p}, d={d}, {len(Q)*p} group '
          f'vertices, {len(group_edges)} actual group edges, '
          f'{components} components; exact lexicographic equality.')


def main():
    verify_switch_shapes()
    one=Fraction(1)
    c3=[((0,1,2),one)]
    c4=[((0,1,2,3),one)]
    c5=[((0,1,2,3,4),one)]
    k4=[((0,1,2,3),Fraction(1,2)),((0,1,3,2),Fraction(1,2)),
        ((0,2,1,3),Fraction(1,2))]
    k5=[((0,1,2,3,4),one),((0,2,4,1,3),one)]
    k6m=[((5,0,4,1,3,2),one),((5,1,0,2,4,3),one)]
    asymmetric=[(tuple(range(7)),one),((0,2,5,1,3,6,4),one)]
    v,e,d=base_info(asymmetric)
    triangles=Counter()
    for x,y,z in combinations(v,3):
        if {edge(x,y),edge(y,z),edge(x,z)}<=e:
            triangles.update([x,y,z])
    assert len(set(triangles.values()))>1  # not vertex-transitive
    for cs,q,steps,integral,name in [
       (c3,3,[1],True,'C3[K3]'),
       (c4,2,[],True,'C4[I2]'),
       (c4,4,[1],True,'C4[C4]'),
       (c5,9,[1,3,4],True,'C5[circulant9]'),
       (c3,5,[1,2],True,'C3[K5], fiber degree exceeds base'),
       (k4,3,[1],False,'K4[K3]'),
       (k4,5,[1,2],False,'K4[K5], fiber degree exceeds base'),
       (k4,9,[1,3,4],False,'K4[circulant9]'),
       (k5,5,[1,2],True,'K5[K5]'),
       (k6m,9,[3],True,'(K6-M)[3C3]'),
       (asymmetric,5,[1,2],True,'non-vertex-transitive base')]:
        verify_lex(cs,q,steps,integral,name)
    lp=petersen_line_base()
    verify_lex(lp,3,[1],False,'L(Petersen)[K3]')
    verify_general_lex(k4,k4,False,'K4[K4], including internal involution')
    verify_general_lex(k6m,k4,False,'(K6-M)[K4]')
    verify_general_lex(c5,c3,True,'C5[C3]')
    verify_general_lex(c3,c4,True,'C3[C4], odd base/even fiber')
    verify_general_lex(c5,c4,True,'C5[C4], odd base/even fiber')
    verify_general_lex(asymmetric,asymmetric,True,'two non-circulant factors')
    verify_general_lex(lp,asymmetric,False,'L(Petersen)[non-circulant]')
    verify_general_lex(asymmetric,lp,False,'non-circulant[L(Petersen)]')
    verify_extraspecial(3,1,[(1,0),(0,1),(1,1)],[1])
    verify_extraspecial(5,1,[(1,0),(0,1),(1,1)],[1,2])
    verify_extraspecial(3,2,[(1,0,0,0),(0,1,0,0),(1,1,0,0)],[1])
    verify_extraspecial(3,2,[(1,0,0,0),(0,1,0,0),
                             (0,0,1,0),(0,0,0,1)],[1],axis4=True)
    print('All lexicographic finite certificates passed; no universal '
          'small-c theorem is claimed.')


if __name__=='__main__':
    main()
