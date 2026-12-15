#!/usr/bin/env python3
"""Exhaust all necessary four-prime split signatures at k=110.

Writes the finite list of steps for Erdos672CollisionFiniteCheck.cpp.
All arithmetic is exact and no external libraries are used.
"""
import sys
from Erdos672CollisionSplitsCheck import squarefree
from collections import Counter
from math import gcd,isqrt
K=109; M=K*K
B={a*r*r for a in range(1,K+1) if squarefree(a) for r in range(1,K//a+1)}
score={c:[0]*(M+1) for c in (1,2)}
for v in range(1,M+1):
 m=max(Counter(b%v for b in B if gcd(b,v)==1).values())
 for c in (1,2):score[c][v]=m*(1+(2*K-2)//(v//gcd(v,c)))
spf=list(range(M+1))
for p in range(2,isqrt(M)+1):
 if spf[p]==p:
  for j in range(p*p,M+1,p):
   if spf[j]==j:spf[j]=p
comps=[[] for _ in range(M+1)]
for n in range(2,M+1):
 x=n
 while x>1:
  p=spf[x];pp=1
  while x%p==0:pp*=p;x//=p
  comps[n].append(pp)
Vs=[v for v in range(K+1,M+1) if len(comps[v])<=3 and score[2][v]>=3]
print('V',len(Vs),'maxV',max(Vs),'sumV',sum(Vs),flush=True)
assert len(Vs)==1033 and max(Vs)==5673 and sum(Vs)==895033
Ds={n for n in range(2,M+1) if len(comps[n])==4}
for v in Vs:
 for u in range(2,v+1):
  if u*v<=M or len(comps[u])+len(comps[v])!=4 or gcd(u,v)!=1:continue
  Ds.add(u*v)
print('candidate D',len(Ds),'max',max(Ds),flush=True)
assert len(Ds)==201792 and max(Ds)==32160237
cnt=Counter();mx=Counter();passed=[]
for D in Ds:
 # D<=M can directly factor; otherwise find prime-power components by trial
 x=D; pp=[]; p=2
 while p*p<=x:
  if x%p==0:
   a=1
   while x%p==0:a*=p;x//=p
   pp.append(a)
  p+=1
 if x>1:pp.append(x)
 assert len(pp)==4
 div=[1]
 for q in pp:div += [q*u for u in div]
 V=[D//u for u in div if u<=D//u]
 assert len(V)==8
 for g in (1,2,4):
  if gcd(g*D,4)!=g:continue
  c=1 if g==2 else 2
  s=sum(score[c][v] if v<=M else 1 for v in V)
  if s>=16:cnt[g]+=1;mx[g]=max(mx[g],D);passed.append((g*D,D,g,s))
print('passing',dict(cnt),'maxD',dict(mx),'maxd',max(x[0] for x in passed),flush=True)
assert dict(cnt)=={4:18421,1:5363,2:5363}
assert dict(mx)=={4:619333,1:619333,2:619333}
assert len(passed)==29147 and max(x[0] for x in passed)==2477332
assert len({x[0] for x in passed})==len(passed)
path=sys.argv[1] if len(sys.argv)>1 else '/tmp/e672_four_steps.txt'
with open(path,'w') as f:
 for d,D,g,s in sorted(passed):print(d,file=f)
print('four-prime sparse split certificate: PASS, steps written to',path)
