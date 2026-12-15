from ortools.sat.python import cp_model
from sympy import primitive_root
from collections import Counter
import time,sys

def solve(p,optim='min',dup=True,seconds=30):
 q=p-1;m=q//2;g=int(primitive_root(p));logs={pow(g,i,p):i for i in range(q)}
 model=cp_model.CpModel()
 u=[None]+[model.NewIntVar(0,m-1,f'u{i}') for i in range(1,m+1)]
 v=[None]+[model.NewIntVar(0,q-1,f'v{i}') for i in range(1,q+1)]
 model.AddAllDifferent(u[1:]);model.Add(u[1]==0)
 for i in range(1,m+1):
  eps=logs[i]%2
  model.AddAllowedAssignments([u[i],v[i],v[q+1-i]], [(t,(2*t+eps*m)%q,(2*t+eps*m+m)%q) for t in range(m)])
 model.Add(v[2]==logs[2])
 for h in range(1,q-1):
  ds=[]
  for i in range(1,q-h+1):
   d=model.NewIntVar(0,q-1,f'd{h}_{i}')
   model.AddModuloEquality(d,v[i+h]-v[i]+q,q)
   ds.append(d)
  model.AddAllDifferent(ds)
 s=[model.NewIntVar(0,q-1,f's{i}') for i in range(q+1)];model.Add(s[0]==0)
 for i in range(1,q+1): model.AddModuloEquality(s[i],s[i-1]+v[i],q)
 for h in range(2,m):
  eq=[]
  for i in range(1,q-h+1):
   b=model.NewBoolVar(f'eq{h}_{i}');model.Add(s[i]==s[i+h]).OnlyEnforceIf(b);model.Add(s[i]!=s[i+h]).OnlyEnforceIf(b.Not());eq.append(b)
  model.Add(sum(eq)<=h)
 if dup:
  fm=1
  for i in range(1,m+1):fm=fm*i%p
  for i in range(1,m):
   rem=model.NewIntVar(0,q-1,f'r{i}')
   model.AddModuloEquality(rem,s[i]+s[m+i]-s[2*i]+q,q)
   model.Add(rem==(logs[fm]-i*logs[4])%q)
 hits=[]
 for a in range(q):
  bs=[]
  for i in range(1,q+1):
   b=model.NewBoolVar(f'x{i}_{a}');model.Add(s[i]==a).OnlyEnforceIf(b);model.Add(s[i]!=a).OnlyEnforceIf(b.Not());bs.append(b)
  hit=model.NewBoolVar(f'h{a}');model.AddMaxEquality(hit,bs);hits.append(hit)
 total=sum(hits)
 if optim=='min':model.Minimize(total)
 if optim=='max':model.Maximize(total)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=seconds;solver.parameters.num_search_workers=8
 res=solver.Solve(model)
 print('p',p,'optim',optim,'dup',dup,'status',solver.StatusName(res),'objective',solver.ObjectiveValue() if res in (cp_model.FEASIBLE,cp_model.OPTIMAL) else None,'bound',solver.BestObjectiveBound(),'time',solver.WallTime(),flush=True)
 if res in (cp_model.FEASIBLE,cp_model.OPTIMAL):
  vv=[solver.Value(v[i]) for i in range(1,q+1)];ss=[solver.Value(s[i]) for i in range(q+1)]
  print('v',vv,'s',ss,flush=True)
  ww=[pow(g,k,p) for k in vv];print('w',ww,flush=True)
  assert sorted(ww)==list(range(1,p)) and ww[0]==1 and ww[1]==2
  assert all((ww[q-i]+ww[i-1])%p==0 for i in range(1,q+1))
  for h in range(1,q):
   differences=[ww[i+h]*pow(ww[i],-1,p)%p for i in range(q-h)]
   assert len(set(differences))==q-h
  xx=[1]
  for w in ww:xx.append(xx[-1]*w%p)
  for i in range(q+1):
   assert xx[i]*xx[q-i]%p==(p-1 if i%2==0 else 1)
  for d in range(1,q):
   assert sum(xx[i]==xx[i+d] for i in range(1,q-d+1))<=d
  ff=1;actual=[]
  for i in range(1,p):ff=ff*i%p;actual.append(ff)
  assert all(pow(xx[i],m,p)==pow(actual[i-1],m,p) for i in range(1,q+1))
  assert xx[m]==actual[m-1]
  if dup:
   for i in range(m+1):
    assert xx[i]*xx[m+i]%p == xx[m]*pow(4,-i,p)*xx[2*i]%p
  assert len(set(xx[1:]))==solver.ObjectiveValue()
  print('actual',len(set(actual)), 'word',len(set(ss[1:])), 'independently verified',flush=True)
  return ww
if __name__=='__main__':
 p=int(sys.argv[1]) if len(sys.argv)>1 else 23
 for optim in ['min','max']:
  solve(p,optim,dup=True,seconds=30)
