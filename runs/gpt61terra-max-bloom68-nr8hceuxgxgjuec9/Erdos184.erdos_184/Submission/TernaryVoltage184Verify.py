#!/usr/bin/env python3
"""Finite edge-exact certificates for the F_3-voltage factorization argument.

Tests all three holonomy cases of a triangle-base 3^4-lift: outside
monodromy, zero monodromy, and the two forms of nonzero inside monodromy.
Each example is a genuine partition into five spanning 2-factors.  The large
certificates were found once by a bounded CP-SAT run and are checked here
without any optimizer.  Finite checks are not proofs of the infinite result.
"""
from collections import Counter
from itertools import product
from Amplification184Verify import ODD_TORUS_HAMILTON

K9 = [
 [0,1,7,6,3,4,5,2,8],
 [0,3,2,1,4,7,8,5,6],
]
C9C3 = [
 [0,3,4,5,8,6,7,10,9,11,14,12,13,16,15,17,20,19,18,21,23,22,25,1,2,26,24],
 [0,1,4,7,8,11,10,13,14,17,16,19,22,21,24,25,26,23,20,18,15,12,9,6,3,5,2],
]
C9C3C3 = [
 [0,3,12,9,10,11,14,13,16,15,24,21,18,19,20,23,22,25,26,17,8,2,5,4,1,7,6,78,80,77,74,73,79,76,67,64,63,65,56,47,38,44,35,34,31,30,33,27,36,37,28,29,32,41,40,49,46,52,43,42,39,48,57,58,61,55,54,45,51,53,50,59,62,60,69,70,71,68,66,75,72],
 [0,6,15,9,11,2,74,65,64,55,56,54,57,60,61,62,53,52,51,42,44,43,37,40,39,41,38,36,45,46,47,50,48,49,58,59,68,67,70,79,78,75,77,76,73,72,63,66,69,71,80,8,5,3,4,7,16,17,14,23,26,35,33,24,18,20,29,27,28,34,25,19,22,31,32,30,21,12,13,10,1],
 [0,2,1,73,64,70,61,52,49,50,41,44,53,47,45,48,51,60,54,63,69,78,72,74,80,79,7,8,6,3,75,76,4,13,22,21,23,32,35,29,38,37,46,55,58,67,66,57,59,56,62,71,65,68,77,5,14,12,15,17,11,20,26,24,25,16,10,19,28,31,40,43,34,33,42,36,39,30,27,18,9],
]


def edge(a,b):
    assert a != b
    return tuple(sorted((a,b)))


def add(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
def sub(a,b): return tuple((x-y)%3 for x,y in zip(a,b))


def pieces_edges(cycles):
    count = Counter()
    for c in cycles:
        assert len(c)>=3 and len(c)==len(set(c))
        count.update(edge(a,b) for a,b in zip(c,c[1:]+c[:1]))
    return count


def verify_local_certificates():
    expected = {edge(x,(x+k)%9) for x in range(9) for k in (1,3)}
    assert pieces_edges(K9)=={e:1 for e in expected}
    expected = {edge(3*a+b,3*((a+1)%9)+b) for a in range(9) for b in range(3)}
    expected |= {edge(3*a+b,3*a+(b+1)%3) for a in range(9) for b in range(3)}
    assert pieces_edges(C9C3)=={e:1 for e in expected}
    def num(a,b,c): return 9*a+3*b+c
    expected = {edge(num(a,b,c),num((a+1)%9,b,c))
                for a,b,c in product(range(9),range(3),range(3))}
    expected |= {edge(num(a,b,c),num(a,(b+1)%3,c))
                 for a,b,c in product(range(9),range(3),range(3))}
    expected |= {edge(num(a,b,c),num(a,b,(c+1)%3))
                 for a,b,c in product(range(9),range(3),range(3))}
    assert pieces_edges(C9C3C3)=={e:1 for e in expected}
    for t in (2,3):
        cycles=ODD_TORUS_HAMILTON[(3,t)]
        expected=set()
        for x in product(range(3), repeat=t):
            a=sum(x[i]*3**i for i in range(t))
            for j in range(t):
                y=list(x); y[j]=(y[j]+1)%3
                b=sum(y[i]*3**i for i in range(t))
                expected.add(edge(a,b))
        assert pieces_edges(cycles)=={e:1 for e in expected}


def decode3(y,t):
    return tuple((y//3**i)%3 for i in range(t))


def equal_cycle_product_hamiltons(n):
    """Two Hamilton cycles of C_n square C_n via n-1 diagonal switches."""
    def num(i,j): return n*(i%n)+(j%n)
    red = {edge(num(i,j),num(i+1,j)) for i,j in product(range(n),repeat=2)}
    blue = {edge(num(i,j),num(i,j+1)) for i,j in product(range(n),repeat=2)}
    for t in range(n-1):
        re = {edge(num(t,t),num(t+1,t)), edge(num(t,t+1),num(t+1,t+1))}
        be = {edge(num(t,t),num(t,t+1)), edge(num(t+1,t),num(t+1,t+1))}
        assert re <= red and be <= blue
        red.difference_update(re); red.update(be)
        blue.difference_update(be); blue.update(re)
    def cycle(es):
        adj = {v:[] for v in range(n*n)}
        for u,v in es: adj[u].append(v); adj[v].append(u)
        assert all(len(z)==2 for z in adj.values())
        c=[0]; previous=None; u=0
        while True:
            nxt=next(v for v in sorted(adj[u]) if v!=previous)
            if nxt==0: break
            assert nxt not in c
            c.append(nxt); previous,u=u,nxt
        assert len(c)==n*n
        return tuple(c)
    return cycle(red),cycle(blue)


def torus4_hamiltons():
    """Four Hamilton cycles of C3^4, from two C9 square C9 partitions."""
    result=[]
    grid=equal_cycle_product_hamiltons(9)
    for base in ODD_TORUS_HAMILTON[(3,2)]:
        for c in grid:
            result.append(tuple(base[a//9] + 9*base[a%9] for a in c))
    expected=set()
    for x in product(range(3),repeat=4):
        a=sum(x[i]*3**i for i in range(4))
        for i in range(4):
            y=list(x); y[i]=(y[i]+1)%3
            b=sum(y[i]*3**i for i in range(4))
            expected.add(edge(a,b))
    assert all(len(c)==81 for c in result)
    assert pieces_edges(result)=={e:1 for e in expected}
    return result


def check_two_base_factors():
    """Bow-tie base: 2 active colors at center, 1 inactive color at leaves."""
    n,r=5,6
    base_cycles=((0,1,2),(0,3,4))
    blocks=((0,1),(2,3))
    cycles=[]
    def image_fiber(v,coords,fixed,y):
        x=list(fixed)
        for k,a in zip(coords,decode3(y,len(coords))): x[k]=a
        return (v,tuple(x))
    for j,(bc,coords) in enumerate(zip(base_cycles,blocks)):
        outside=tuple(i for i in range(r) if i not in coords)
        for fixed_vals in product(range(3),repeat=len(outside)):
            fixed=[0]*r
            for i,a in zip(outside,fixed_vals): fixed[i]=a
            def image(y):
                i,a,b=decode3(y,3)
                x=fixed.copy(); x[coords[0]]=a; x[coords[1]]=b
                return bc[i],tuple(x)
            for k,c in enumerate(ODD_TORUS_HAMILTON[(3,3)]):
                cycles.append(([image(y) for y in c],3*j+k))
    torus4=torus4_hamiltons()
    for v in range(n):
        if v==0: coords=(4,5); slots=(6,7); templates=ODD_TORUS_HAMILTON[(3,2)]
        elif v in (1,2): coords=(2,3,4,5); slots=(3,4,5,6); templates=torus4
        else: coords=(0,1,4,5); slots=(0,1,2,6); templates=torus4
        outside=tuple(i for i in range(r) if i not in coords)
        for fixed_vals in product(range(3),repeat=len(outside)):
            fixed=[0]*r
            for i,a in zip(outside,fixed_vals): fixed[i]=a
            for k,c in enumerate(templates):
                cycles.append(([image_fiber(v,coords,fixed,y) for y in c],slots[k]))
    expected=set()
    for v in range(n):
        for x in product(range(3),repeat=r):
            for i in range(r):
                y=list(x); y[i]=(y[i]+1)%3
                expected.add(edge((v,x),(v,tuple(y))))
    for bc in base_cycles:
        for u,v in zip(bc,bc[1:]+bc[:1]):
            for x in product(range(3),repeat=r): expected.add(edge((u,x),(v,x)))
    counts=Counter(); fd=Counter()
    for c,col in cycles:
        assert len(c)>=9 and len(c)==len(set(c)) and 0<=col<8
        for u,v in zip(c,c[1:]+c[:1]):
            counts[edge(u,v)] += 1
            fd[col,u] += 1; fd[col,v] += 1
    assert counts=={e:1 for e in expected} and len(expected)==26244
    assert all(d==2 for d in fd.values())
    for v in range(n):
        for x in product(range(3),repeat=r):
            assert sum((col,(v,x)) in fd for col in range(8)) == (8 if v==0 else 7)
    assert len(cycles)==792
    print('Two base factors and inactive blocks: N=3645, edges=26244, '
          '792 cycles in an 8-slot minimum-palette partition')


def check_holonomy(kind):
    # First two base edges have nonzero gauges.  The final edge is selected
    # so the total voltage on 0->1->2->0 is precisely h.
    h={
       'zero': (0,0,0,0),
       'outside': (1,0,1,0),
       'inside_rank1': (1,0,0,0),
       'inside_rank2': (1,1,0,0),
      }[kind]
    A=(1,2,0,1); B=(2,1,1,0)
    C=sub(sub(h,A),B)
    gauges=[(0,0,0,0),A,add(A,B)]
    base=[(0,1,A),(1,2,B),(2,0,C)]
    def vertex(i,x): return (i,add(tuple(x),gauges[i]))
    cycles=[] # each pair is a simple-cycle list and a factor label 0..4
    if kind=='zero':
        for z2,z3 in product(range(3),repeat=2):
            def image(y):
                i,x0,x1=decode3(y,3)
                return vertex(i,(x0,x1,z2,z3))
            for j,c in enumerate(ODD_TORUS_HAMILTON[(3,3)]):
                cycles.append(([image(y) for y in c],j))
        deferred=(2,3); first_residual_slot=3
    elif kind=='outside':
        # h shifts both x0 and x2 by 1.  The quotient base-outside cycle has
        # length 9; x0-x2 is the untwisted first internal coordinate.
        for z3 in range(3):
            def image(y):
                a=y//9; b=(y//3)%3; c=y%3
                i=a%3; x2=a//3
                return vertex(i,((b+x2)%3,c,x2,z3))
            for j,c in enumerate(C9C3C3):
                cycles.append(([image(y) for y in c],j))
        deferred=(2,3); first_residual_slot=3
    elif kind=='inside_rank1':
        # Delete direction 1; each fixed x1,x2,x3 leaves K9=Cay(Z9,{1,3}).
        for x1,x2,x3 in product(range(3),repeat=3):
            def image(y):
                i=y%3; x0=y//3
                return vertex(i,(x0,x1,x2,x3))
            for j,c in enumerate(K9):
                cycles.append(([image(y) for y in c],j))
        deferred=(1,2,3); first_residual_slot=2
    else:
        # h=e0+e1; after deleting direction 1, K=<g,e0> is C9 x C3.
        for x2,x3 in product(range(3),repeat=2):
            def image(y):
                a=y//3; z=y%3; i=a%3; w=a//3
                return vertex(i,((w+z)%3,w,x2,x3))
            for j,c in enumerate(C9C3):
                cycles.append(([image(y) for y in c],j))
        deferred=(1,2,3); first_residual_slot=2

    fixed_coords=tuple(i for i in range(4) if i not in deferred)
    for i in range(3):
        for fixed_vals in product(range(3),repeat=len(fixed_coords)):
            def image(y):
                x=[0]*4
                for k,a in zip(fixed_coords,fixed_vals): x[k]=a
                for k,a in zip(deferred,decode3(y,len(deferred))): x[k]=a
                return vertex(i,x)
            for j,c in enumerate(ODD_TORUS_HAMILTON[(3,len(deferred))]):
                cycles.append(([image(y) for y in c],first_residual_slot+j))

    expected=set()
    for i in range(3):
        for x in product(range(3),repeat=4):
            for j in range(4):
                y=list(x); y[j]=(y[j]+1)%3
                expected.add(edge((i,x),(i,tuple(y))))
    for u,v,vol in base:
        for x in product(range(3),repeat=4):
            expected.add(edge((u,x),(v,add(x,vol))))
    assert len(expected)==1215
    counts=Counter(); fd=Counter()
    for c,col in cycles:
        assert len(c)>=3 and len(c)==len(set(c)) and 0<=col<5
        for a,b in zip(c,c[1:]+c[:1]):
            counts[edge(a,b)] +=1
            fd[(col,a)] +=1; fd[(col,b)] +=1
    assert counts=={e:1 for e in expected}
    assert len(fd)==5*243 and all(deg==2 for deg in fd.values())
    assert min(map(lambda z:len(z[0]),cycles))>=9
    expected_counts={'zero':81,'outside':63,'inside_rank1':81,'inside_rank2':45}
    assert len(cycles)==expected_counts[kind]
    print(f'{kind:12s}: N=243, edges=1215, cycles={len(cycles)},'
          ' 5 spanning 2-factors edge-checked')


if __name__=='__main__':
    verify_local_certificates()
    for kind in ('zero','outside','inside_rank1','inside_rank2'):
        check_holonomy(kind)
    check_two_base_factors()
    print('All finite ternary-voltage certificates passed; no solver is used.')
