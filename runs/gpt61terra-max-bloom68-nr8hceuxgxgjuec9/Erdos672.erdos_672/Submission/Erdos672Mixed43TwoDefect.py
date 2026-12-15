#!/usr/bin/env python3
# Exhaust 0/1/2 visible-row defects against each complete/zero baseline,
# with arbitrary 19-row, for the ramified-43 exact transfer condition.
# Then test all projective q=173 character parameters at all indices.
from sympy import primerange,primitive_root
K=51; L=43; Q=173
P=[int(p) for p in primerange(2,K)]
def vp(n,p):
 n=abs(n);assert n;e=0
 while n%p==0:e+=1;n//=p
 return e
def row(p,j):
 if j<0:return (0,)*K
 r=[vp(i-j,p)%L if i!=j else 0 for i in range(K)];r[j]=-sum(r)%L;return tuple(r)
O={}
for p in P:
 d={(0,)*K:-1}
 for j in range(K):d.setdefault(row(p,j),j)
 O[p]=list(d.items())
g=primitive_root(Q);x=1;dl={}
for t in range(Q-1):dl[x]=t%L;x=x*g%Q
F={p:((pow(p,L-1,L*L)-1)//L)%L for p in P if p!=L}; G={p:int(dl[p]) for p in P}
assert F[19]==0 and all(F[p] for p in P if p not in (19,L))
target=[]
for z in range(Q):target.append([None if (i-z)%Q==0 else int(dl[(i-z)%Q]) for i in range(K)])
def passes(h):
 if len(set(h))==1:return 'infinity'
 for z,t in enumerate(target):
  c=None
  for i in range(K):
   if t[i] is None:continue
   x=(h[i]-t[i])%L
   if c is None:c=x
   elif x!=c:break
  else:return z
 return None

def mixed(rs):
 return not any(all(r==(0,)*K or r==row(p,j) for p,r in rs.items()) for j in range(K))
V=[p for p in P if p not in (19,L)]
npair=nhit=ntested=0
for j in range(-1,K):
 base={p:row(p,j) for p in P}; hash={}; cands=[()]
 for p in V:
  for r,s in O[p]:
   if r==base[p]:continue
   sig=bytes((F[p]*(a-b))%L for a,b in zip(r,base[p]))
   neg=bytes((-x)%L for x in sig)
   for pp,ss,rr in hash.get(neg,[]):
    if pp!=p:cands.append(((pp,ss,rr),(p,s,r)))
   hash.setdefault(sig,[]).append((p,s,r))
 for cand in cands:
  if cand:npair+=1
  rs=dict(base)
  for p,s,r in cand:rs[p]=r
  for r19,s19 in O[19]:
   rs[19]=r19
   if not mixed(rs):continue
   ntested+=1
   h=[sum(G[p]*rs[p][i] for p in P)%L for i in range(K)]
   z=passes(h)
   if z is not None:
    nhit+=1
    print('HIT baseline',j,'visible defects',[(p,s) for p,s,r in cand],'19-row',s19,'q173 z',z,flush=True)
 print('j',j,'nullpairs',len(cands)-1,'total nullpairs',npair,'tested',ntested,'q173 hits',nhit,flush=True)
print('RESULT',npair,ntested,nhit)
