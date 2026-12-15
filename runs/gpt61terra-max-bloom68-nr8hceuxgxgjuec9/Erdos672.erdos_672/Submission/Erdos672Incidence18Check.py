#!/usr/bin/env python3
"""Exact small checks for the length-110 >=18 collision argument."""
from math import comb
from Erdos672CollisionSplitsCheck import PRIMES

K=109
big=[p for p in PRIMES if p>7]
U=lambda p: 2*((((K+1)+p-1)//p)//2)
assert sum(map(U,big))==78
small=[a for a in range(1,211) if 210%a==0]
assert len(small)==16 and 70 in small and 105 in small and 210 in small
# Pair starts with gaps 105 and 70: congruence mod 35 forces an overlap.
for i in range(5):
    for j in range(40):
        if (j-i)%35==0:
            assert {i,i+105} & {j,j+70}
# Independent dynamic program: with >=32 small-core occurrences, m_210<=1,
# and not both m_70,m_105>=2, minimize their contribution to P.
dp={(0,0):0}
for a in small:
    nd={}
    for (used,flags),val in dp.items():
        for m in range(0,(1 if a==210 else 32-used)+1):
            if used+m>32: continue
            f=flags
            if a==70 and m>=2: f|=1
            if a==105 and m>=2: f|=2
            if f==3: continue
            key=(used+m,f); v=val+comb(m,2)
            nd[key]=min(nd.get(key,10**9),v)
    dp=nd
best=min(v for (used,flags),v in dp.items() if used==32)
assert best==18
print('large-prime incidence budget:',sum(map(U,big)))
print('small squarefree cores:',len(small),'minimum collisions at 32 occurrences:',best)
print('210 cap and 70/105 overlap checks: PASS')
