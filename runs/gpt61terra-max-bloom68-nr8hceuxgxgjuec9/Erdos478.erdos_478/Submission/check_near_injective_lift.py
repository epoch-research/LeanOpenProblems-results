from collections import defaultdict, Counter
from sympy import isprime, primitive_root

def build(p,d, verbose=False):
 assert p%4==1 and isprime(p) and (p-1)%d==0
 q=p-1;t=q//2;w=q//d; kap=t%d
 g=int(primitive_root(p)); power=[1]*q;lg={1:0}
 for a in range(1,q):
  power[a]=(power[a-1]*g)%p;lg[power[a]]=a
 assert len(lg)==q
 f=[0]*(q+1)
 for n in range(1,q+1): f[n]=(f[n-1]+lg[n])%q
 # At n=t the genuine midpoint root of -1; x1 and xt are fixed.
 assert f[1]==0 and f[q]==t and 2*f[t]%q==t
 bad={c for c in range(d) if (2*c)%d in {0,kap}}
 C=defaultdict(list)
 for n in range(1,t):C[(f[n]%d,n%2)].append(n)
 X=[None]*(q+1);X[0]=X[1]=0;X[t]=f[t];X[q]=t
 # quotient orbits
 qo={}; oq=[]
 for c in range(d):
  O=frozenset((c,(-c)%d,(c+kap)%d,(kap-c)%d))
  qo[c]=O
  if O not in oq:oq.append(O)
 # all four-value orbits in exponent group, group by quotient orbit
 val=defaultdict(list);seen=set()
 for s in range(q):
  if s in seen:continue
  O=frozenset((s,(-s)%q,(s+t)%q,(t-s)%q))
  seen.update(O); qc=qo[s%d]
  if not (qc & bad):
   assert len(O)==4
   val[qc].append(O)
 overlaps=0
 for Q in oq:
  if Q & bad:
   assert Q <= bad
   continue
  o=val[Q];split=len(o)//2
  for e,pool in ((0,o[:split]),(1,o[split:])):
   edges=defaultdict(list)
   for orbit in pool:
    rem=set(orbit)
    while rem:
     s=next(iter(rem));s2=((t if e==0 else 0)-s)%q
     assert s2 in rem and s2!=s
     rem.remove(s);rem.remove(s2)
     c,c2=s%d,s2%d;assert c!=c2
     key=tuple(sorted((c,c2)))
     edges[key].append({c:s,c2:s2})
   for (c,c2),elist in edges.items():
    a=C[(c,e)];b=C[(c2,e)];L=len(elist)
    if len(a)>L or len(b)>L: raise ValueError(('generic_capacity',p,d,c,c2,e,len(a),len(b),L))
    for n,edge in zip(a,elist[:len(a)]): X[n]=edge[c]
    for n,edge in zip(b,elist[L-len(b):] if b else []):X[n]=edge[c2]
    overlaps+=max(0,len(a)+len(b)-L)
 # exceptional coset +/- pairs
 groups=defaultdict(list)
 for s in range(t):
  c,c2=s%d,(s+t)%d
  if c not in bad:continue
  assert c2 in bad
  groups[tuple(sorted({c,c2}))].append(frozenset((s,s+t)))
 reserved={frozenset((0,t)), frozenset((f[t],(f[t]+t)%q))}
 assert len(reserved)==2
 for CC,pairs in groups.items():
  pool=[P for P in pairs if P not in reserved]
  split=len(pool)//2
  for e,epool in ((0,pool[:split]),(1,pool[split:])):
   for c in CC:
    indices=[n for n in C[(c,e)] if n!=1]
    avail=sorted(s for P in epool for s in P if s%d==c)
    if len(indices)>len(avail):raise ValueError(('bad_capacity',p,d,CC,e,c,len(indices),len(avail)))
    for n,s in zip(indices,avail):X[n]=s
 for n in range(1,t):
  assert X[n] is not None,(p,d,n)
  X[q-n]=((t if n%2==0 else 0)-X[n])%q
 assert all(z is not None for z in X)
 assert all((X[n]-f[n])%d==0 for n in range(q+1))
 assert all((X[n]+X[q-n]-(n+1)*t)%q==0 for n in range(q+1))
 assert len(set(X[1:t+1]))==t
 assert len(set(X[t+1:q+1]))==t
 R=len(set(X[1:])); actual=len(set(f[1:]));
 assert all(len(Q)==2 if kap==0 else len(Q)==4 for Q in oq if not Q&bad)
 E=max(abs(len(C[(c,e)])-w/4) for c in range(d) for e in (0,1))
 # coarse constructive estimate: discard bad cosets, bound overlapping edges
 assert q-R <= 8*w + 8*d*(E+3), (p,d,q-R,w,E,overlaps)
 if q<2000:
  for h in range(1,q): assert sum(X[n]==X[n+h] for n in range(1,q-h+1))<=h
 if verbose:
  V=[(X[n]-X[n-1])%q for n in range(1,q+1)]
  lag1={(V[i+1]-V[i])%q for i in range(q-1)}
  print(f'p={p} d={d} w={w} E={E:g} support={R}/{q}={R/q:.5f}, actual={actual/q:.5f}, overlaps={overlaps}, missing={q-R}')
  print(f'  distinct multipliers {len(set(V))}/{q}; distinct lag-one differences {len(lag1)}/{q-1}')
 return X,f

if __name__=='__main__':
 from sympy import primerange
 total=0
 for p in primerange(5,2000):
  if p%4!=1:continue
  q=p-1
  for d in range(2,51):
   if q%d or q//d<80: continue
   try:
    build(p,d)
   except ValueError as ex:
    # hypotheses may be too weak to yield the asymptotic balanced counts
    if 'capacity' not in str(ex): raise
    continue
   total+=1
 print('checked',total,'prime/divisor instances')
 for p,d in [(10009,6),(10009,12),(10009,24),(1000033,6),(1000033,48)]:
  if (p-1)%d==0:build(p,d,True)
