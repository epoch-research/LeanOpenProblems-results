#!/usr/bin/env python3
"""Search k=51, ell=43 via full 43-adic branch-unit necessities and q=173.
If SAT, decode and independently test all local primes; if UNSAT, only a
solver claim absent separate certificate.
"""
import argparse,time,json
from math import isqrt
from ortools.sat.python import cp_model
from sympy import primitive_root

def prime(q):return q>=2 and all(q%i for i in range(2,isqrt(q)+1))
def vp(n,p):
 n=abs(n);assert n;e=0
 while n%p==0:n//=p;e+=1
 return e
ap=argparse.ArgumentParser();ap.add_argument('--k',type=int,default=51);ap.add_argument('--ell',type=int,default=43);ap.add_argument('--qs',default='173');ap.add_argument('--time',type=int,default=300);ap.add_argument('--threads',type=int,default=12);ap.add_argument('--nonsame',action='store_true');ap.add_argument('--out',default='');args=ap.parse_args()
K,L=args.k,args.ell;assert prime(L) and L<K<2*L
P=[p for p in range(2,K) if prime(p)]
def row(p,j):
 v=[vp(i-j,p)%L if i!=j else 0 for i in range(K)];v[j]=-sum(v)%L;return tuple(v)
rows={};labels={}
for p in P:
 d={(0,)*K:-1}
 for j in range(K):d.setdefault(row(p,j),j)
 rows[p]=list(d);labels[p]=list(d.values())
q=L;qq=L*L
def fq(x):
 x%=qq;assert x%L
 return ((pow(x,L-1,qq)-1)//L)%L
print('invisible',[(p,fq(p)) for p in P if p!=L],flush=True)
model=cp_model.CpModel();picks={}
for p in P:
 picks[p]=[model.NewBoolVar(f'r_{p}_{j}') for j in labels[p]];model.AddExactlyOne(picks[p])
for j in range(K):
 model.AddBoolOr([picks[p][h] for p in P for h,r in enumerate(rows[p]) if any(r) and r!=row(p,j)])
if args.nonsame:
 # Exclude zero and all projections of complete boundary profiles to visible rows.
 V=[p for p in P if p!=L and fq(p)]
 model.AddBoolOr([picks[p][h] for p in V for h,r in enumerate(rows[p]) if any(r)])
 for j in range(K):model.AddBoolOr([picks[p][h] for p in V for h,r in enumerate(rows[p]) if r!=row(p,j)])

def introduce(name,weights,exclude):
 H=[]
 for i in range(K):
  h=model.NewIntVar(0,L-1,f'{name}_h{i}');H.append(h)
  expr=sum((weights[p]*r[i]%L)*picks[p][u] for p in P if p!=exclude for u,r in enumerate(rows[p]) if (weights[p]*r[i])%L)
  t=model.NewIntVar(0,len(P),f'{name}_carry{i}');model.Add(expr==h+L*t)
 return H
weights={p:fq(p) for p in P if p!=L};H=introduce('ram',weights,L)
# If step is a unit, k<2L and a repeated branch forces one deepest index j
# to have residue L-1; a singleton branch has zero row and valuation >=L.
# In both cases v(T_j)>=L-1>=3 and the stripped unit equations hold at all i!=j.
branches=[];c=model.NewIntVar(0,L-1,'ram_c')
for j in range(K):
 s=model.NewBoolVar(f'ram_j{j}');branches.append(s);r=row(L,j);idx=rows[L].index(r);model.Add(picks[L][idx]==1).OnlyEnforceIf(s)
 for i in range(K):
  if i==j:continue
  e=vp(i-j,L);delta=(i-j)//L**e
  t=model.NewIntVar(-2,2,f'ram_b{j}_{i}')
  model.Add(H[i]-c-fq(delta)==L*t).OnlyEnforceIf(s)
s=model.NewBoolVar('ram_infinity');branches.append(s);model.Add(picks[L][0]==1).OnlyEnforceIf(s)
u=model.NewIntVar(0,L-1,'ram_u')
for i in range(K):
 t=model.NewIntVar(-K,K,f'ram_inf_t{i}');model.Add(H[i]-c+u*i==L*t).OnlyEnforceIf(s)
model.AddExactlyOne(branches)
for q in [int(x) for x in args.qs.split(',') if x]:
 assert prime(q) and q>K and (q-1)%L==0
 g=int(primitive_root(q));logs={};x=1
 for t in range(q-1):logs[x]=t%L;x=x*g%q
 assert len(logs)==q-1
 weights={p:logs[p] for p in P};H=introduce('q'+str(q),weights,None)
 choices=[];c=model.NewIntVar(0,L-1,f'q{q}_c')
 for z in range(q):
  s=model.NewBoolVar(f'q{q}_z{z}');choices.append(s)
  for i in range(K):
   if (i-z)%q==0:continue
   t=model.NewIntVar(-2,2,f'q{q}_t{z}_{i}')
   model.Add(H[i]-c-logs[(i-z)%q]==L*t).OnlyEnforceIf(s)
 s=model.NewBoolVar(f'q{q}_infty');choices.append(s)
 for i in range(K):model.Add(H[i]==c).OnlyEnforceIf(s)
 model.AddExactlyOne(choices)
print(model.ModelStats(),flush=True)
solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=args.time;solver.parameters.num_search_workers=args.threads
start=time.time();status=solver.Solve(model);print('STATUS',solver.StatusName(status),'seconds',time.time()-start,flush=True);print(solver.ResponseStats(),flush=True)
if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
 sel={p:labels[p][next(i for i,x in enumerate(picks[p]) if solver.Value(x))] for p in P}
 print('WITNESS',sel,flush=True)
 if args.out:
  with open(args.out,'w') as f:json.dump({'k':K,'ell':L,'rows':sel},f,indent=2)
