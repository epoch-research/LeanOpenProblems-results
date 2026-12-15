#!/usr/bin/env python3
"""DIMACS finite row/character relaxation for odd prime exponent.
All clauses are ordinary CNF. UNSAT refutes mixed locally soluble profiles
only after the mathematical implication encoded here has been checked.
"""
import argparse,json
from math import isqrt

def isprime(q):return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
def primitive_root(q):
 factors=[r for r in range(2,q) if (q-1)%r==0 and isprime(r)]
 return next(a for a in range(2,q) if all(pow(a,(q-1)//r,q)!=1 for r in factors))
def vp(n,p):
 n=abs(n);assert n;e=0
 while n%p==0:e+=1;n//=p
 return e

ap=argparse.ArgumentParser();ap.add_argument('--k',type=int,default=51);ap.add_argument('--ell',type=int,default=3);ap.add_argument('--qs',default='7,13,19,31,37,43,61,67');ap.add_argument('--ram',action='store_true');ap.add_argument('--no-mixed',action='store_true');ap.add_argument('--fix',type=int,default=-2);ap.add_argument('--out',default='/tmp/cnfodd.cnf');args=ap.parse_args()
K,L=args.k,args.ell;assert L==3
P=[p for p in range(2,K) if isprime(p)];Q=[int(x) for x in args.qs.split(',') if x]
def row(p,j):
 v=[vp(i-j,p)%L if i!=j else 0 for i in range(K)];v[j]=-sum(v)%L;return tuple(v)
rows={};labels={}
for p in P:
 d={(0,)*K:-1}
 for j in range(K):d.setdefault(row(p,j),j)
 rows[p]=list(d);labels[p]=list(d.values())
class B:
 def __init__(self):self.n=0;self.cl=[]
 def var(self):self.n+=1;return self.n
 def clause(self,*x):self.cl.append(x)
 def three(self):
  v=[self.var() for _ in range(3)];self.clause(*v)
  for i in range(3):
   for j in range(i+1,3):self.clause(-v[i],-v[j])
  return v
 def onehot(self,v):
  self.clause(*v)
  # linear Sinz at-most-one encoding, 3n-4 clauses
  if len(v)<2:return
  prev=self.var();self.clause(-v[0],prev)
  for x in v[1:-1]:
   nex=self.var();self.clause(-x,nex);self.clause(-prev,nex);self.clause(-x,-prev);prev=nex
  self.clause(-v[-1],-prev)
b=B();picks={}
for p in P:
 picks[p]=[b.var() for _ in rows[p]];b.onehot(picks[p])
if args.fix>=-1:
 for p in P:
  rr=(0,)*K if args.fix==-1 else row(p,args.fix)
  b.clause(picks[p][rows[p].index(rr)])
if not args.no_mixed:
 for j in range(K):
  b.clause(*[picks[p][h] for p in P for h,r in enumerate(rows[p]) if any(r) and r!=row(p,j)])

def compatible(p,z):
 if z is None:return [0]
 cnt=sum(i%p==z%p for i in range(K))
 return [h for h,r in enumerate(rows[p]) if ((not any(r) and cnt<=1) or (any(r) and all(e==0 or i%p==z%p for i,e in enumerate(r))))]
zero=b.three();b.clause(zero[0]); Hdict={}
def charsum(name,vals,exclude):
 H=[]
 for i in range(K):
  acc=zero
  for p in P:
   if p==exclude or vals[p]==0:continue
   cv=[(vals[p]*r[i])%3 for r in rows[p]]
   if not any(cv):continue
   ci=b.three()
   for j,v in enumerate(cv):b.clause(-picks[p][j],ci[v])
   if acc is zero:acc=ci;continue
   out=b.three()
   for v in range(3):
    for w in range(3):b.clause(-acc[v],-ci[w],out[(v+w)%3])
   acc=out
  H.append(acc)
 Hdict[name]=H;return H

def patterns(q,vals,H):
 sels=[]
 for z in [None]+list(range(q)):
  comp=compatible(q,z) if q in rows else None
  if comp is not None and not comp:continue
  for c in range(3):
   v=b.var();sels.append(v)
   if comp is not None:b.clause(-v,*[picks[q][j] for j in comp])
   for i in range(K):
    if z is not None and (i-z)%q==0:continue
    target=c if z is None else (c+vals[(i-z)%q])%3
    b.clause(-v,H[i][target])
 b.clause(*sels)
 print('q',q,'patterns',len(sels))
for q in Q:
 assert isprime(q) and q!=L and (q-1)%3==0
 g=int(primitive_root(q));logs={};v=1
 for j in range(q-1):logs[v]=j%3;v=v*g%q
 assert len(logs)==q-1
 weights={p:logs[p%q] for p in P if p!=q};H=charsum(str(q),weights,q);patterns(q,logs,H)
if args.ram:
 q=L;qq=q*q
 def fq(x):
  x%=qq;assert x%q
  return ((pow(x,q-1,qq)-1)//q)%q
 weights={p:fq(p) for p in P if p!=q};H=charsum('ram',weights,q);sels=[]
 for z in range(qq):
  comp=compatible(q,z%q) if q in rows else None
  if comp is not None and not comp:continue
  for c in range(q):
   v=b.var();sels.append(v)
   if comp is not None:b.clause(-v,*[picks[q][j] for j in comp])
   for i in range(K):
    if (i-z)%q:b.clause(-v,H[i][(c+fq(i-z))%q])
 for u in range(q):
  for c in range(q):
   v=b.var();sels.append(v)
   if q in rows:b.clause(-v,picks[q][0])
   for i in range(K):b.clause(-v,H[i][(c-u*i)%q])
 b.clause(*sels);print('ram',q,'patterns',len(sels))
with open(args.out,'w') as f:
 f.write(f'c necessary mixed row/character relaxation k={K} ell={L}\n')
 f.write(f'p cnf {b.n} {len(b.cl)}\n')
 for c in b.cl:f.write(' '.join(map(str,c))+' 0\n')
with open(args.out+'.json','w') as f:json.dump({'k':K,'ell':L,'qs':Q,'ram':args.ram,'mixed':not args.no_mixed,'fix':args.fix,'selectors':{str(p):list(zip(labels[p],picks[p])) for p in P}},f,indent=2)
print('wrote',args.out,'variables',b.n,'clauses',len(b.cl))
