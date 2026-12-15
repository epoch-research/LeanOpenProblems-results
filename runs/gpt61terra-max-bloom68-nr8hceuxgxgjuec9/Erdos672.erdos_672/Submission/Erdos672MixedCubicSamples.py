#!/usr/bin/env python3
"""Independent direct residue test vs ternary-CNF assumptions across k=51..70."""
from math import isqrt
from random import Random
from pathlib import Path
from pysat.formula import CNF
from pysat.solvers import Solver
from sympy import primitive_root
import json,subprocess
R=Random(672512070); passed=total=0
for K in range(51,71):
 P=[p for p in range(2,K) if all(p%d for d in range(2,isqrt(p)+1))]
 def vp(n,p):
  n=abs(n);assert n;e=0
  while n%p==0:n//=p;e+=1
  return e
 def row(p,j):
  if j<0:return (0,)*K
  r=[vp(i-j,p)%3 if i!=j else 0 for i in range(K)];r[j]=-sum(r)%3;return tuple(r)
 log={}
 for q in (7,13,19):
  g=int(primitive_root(q));d={};x=1
  for t in range(q-1):d[x]=t%3;x=x*g%q
  log[q]=d
 def direct(rr,q):
  logs=log[q];h=[sum(logs[p%q]*rr[p][i] for p in P if p!=q)%3 for i in range(K)];r=rr[q]
  if not any(r) and len(set(h))==1:return True
  for z in range(q):
   if not any(r):
    if sum(i%q==z for i in range(K))>1:continue
   elif any(e and i%q!=z for i,e in enumerate(r)):continue
   cs={(h[i]-logs[(i-z)%q])%3 for i in range(K) if (i-z)%q}
   if len(cs)<=1:return True
  return False
 path=f'/tmp/e672_mixed_audit_{K}.cnf'
 subprocess.run(['python3','Submission/Erdos672MixedCubicCNF.py','--k',str(K),'--qs','7,13,19','--no-mixed','--out',path],check=True,stdout=subprocess.DEVNULL)
 meta=json.load(open(path+'.json')); opts={int(p):v for p,v in meta['selectors'].items()}
 selectors={p:{row(p,j):var for j,var in opts[p]} for p in P}
 sol=Solver(name='cadical195',bootstrap_with=CNF(from_file=path))
 tests=[]
 for j in (-1,0,1,K//2,K-2,K-1):tests.append({p:row(p,j) for p in P})
 for n in range(180):
  j=R.randrange(-1,K);rr={p:row(p,j) for p in P}
  for p in R.sample(P,R.randrange(1,5)):rr[p]=row(p,R.randrange(-1,K))
  tests.append(rr)
 for n in range(20):tests.append({p:row(p,R.randrange(-1,K)) for p in P})
 count=0
 for rr in tests:
  target=all(direct(rr,q) for q in (7,13,19))
  actual=sol.solve(assumptions=[selectors[p][rr[p]] for p in P])
  assert actual==target,(K,rr,actual,target)
  count+=actual
 sol.delete();Path(path).unlink();Path(path+'.json').unlink()
 passed+=count;total+=len(tests)
 print('k',K,'profiles',len(tests),'pass',count,flush=True)
print('SUCCESS',total,'assumption/predicate comparisons;',passed,'satisfying')
