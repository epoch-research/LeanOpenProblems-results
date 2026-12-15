#!/usr/bin/env python3
"""Independent exhaustive check of the four-prime finite step list.

Generates the sparse set by direct squarefree decomposition, enumerates
factor splits in the reverse order, and computes the eight bounds via masks.
"""
from collections import Counter
from math import gcd, isqrt, prod
from sys import argv
from Erdos672CollisionSplitsCheck import squarefree_core
K=109; M=K*K
B=set()
for b in range(1,M+1):
    a=squarefree_core(b)
    r=isqrt(b//a)
    assert a*r*r==b
    if a*r<=K: B.add(b)
assert len(B)==395
score={c:[0]*(M+1) for c in (1,2)}
for v in range(1,M+1):
    pop=Counter(x%v for x in B if gcd(x,v)==1)
    peak=max(pop.values())
    for c in (1,2):
        score[c][v]=peak*(1+(2*K-2)//(v//gcd(v,c)))
# Trial divide each possible small factor, independently of the first scan's sieve.
def components(n):
    out=[]; p=2
    while p*p<=n:
        if n%p==0:
            x=1
            while n%p==0: x*=p; n//=p
            out.append(x)
        p+=1
    if n>1: out.append(n)
    return tuple(out)
C=[components(n) for n in range(M+1)]
Vs=[v for v in range(K+1,M+1) if len(C[v])<=3 and score[2][v]>=3]
byomega={r:[v for v in Vs if len(C[v])==r] for r in (1,2,3)}
cs={tuple(sorted(C[n])) for n in range(2,M+1) if len(C[n])==4}
for u in range(2,max(Vs)+1):
    omega_u=len(C[u])
    if not 1<=omega_u<=3: continue
    for v in byomega[4-omega_u]:
        if v<u or u*v<=M or gcd(u,v)!=1: continue
        cs.add(tuple(sorted(C[u]+C[v])))
assert len(cs)==201792
wanted=set()
for factors in cs:
    D=prod(factors)
    V=[]
    # Half the subsets, chosen by excluding the fourth factor, represent
    # all eight complementary unordered unitary splits.
    for mask in range(8):
        u=prod(factors[i] for i in range(3) if mask & (1<<i))
        assert D%u==0
        V.append(max(u,D//u))
    sums={c:sum(score[c][v] if v<=M else 1 for v in V) for c in (1,2)}
    for g in (1,2,4):
        d=g*D
        if gcd(d,4)==g and sums[1 if g==2 else 2]>=16:
            wanted.add(d)
path=argv[1] if len(argv)>1 else '/tmp/e672_four_steps.txt'
with open(path) as f: actual=[int(line) for line in f]
assert len(actual)==len(set(actual))==29147
assert set(actual)==wanted
print('independent sparse B direct factorizations:',M)
print('independent candidate D:',len(cs),'step list exactly matches:',len(wanted))
print('four-prime split enumeration audit: PASS')
