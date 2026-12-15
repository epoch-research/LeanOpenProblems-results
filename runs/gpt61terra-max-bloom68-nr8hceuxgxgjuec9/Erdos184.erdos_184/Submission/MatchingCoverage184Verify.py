import random,time,sys,itertools, functools
n=int(sys.argv[1]) if len(sys.argv)>1 else 8
samp=int(sys.argv[2]) if len(sys.argv)>2 else 10000
edges=list(itertools.combinations(range(n),2)); eid={e:i for i,e in enumerate(edges)}
bit=lambda a,b: 1<<eid[tuple(sorted((a,b)))]
F=sum(bit(i,i+1) for i in range(0,n,2)); others=list(itertools.combinations(range(n-1),2));
nonstar_forced=F & ((1<<len(edges))-1)
C=[]
for l in range(3,n+1):
 for verts in itertools.combinations(range(n),l):
  a=verts[0]
  for tail in itertools.permutations(verts[1:]):
   if tail[0]>tail[-1]: continue
   cyc=(a,)+tail
   cm=0
   for i in range(l): cm|=bit(cyc[i],cyc[(i+1)%l])
   C.append(cm)
print('n',n,'cycles',len(C),'cycles meeting matching',sum(bool(c&F) for c in C),flush=True)
Cf=[c for c in C if c&F]
def biconn(g):
 adj=[[] for _ in range(n)]
 for i,(u,v) in enumerate(edges):
  if g>>i&1: adj[u].append(v);adj[v].append(u)
 for delv in range(-1,n):
  seen=0; stk=[(delv+1)%n]
  while stk:
   v=stk.pop()
   if seen>>v&1: continue
   seen|=1<<v
   stk.extend(x for x in adj[v] if x!=delv and not (seen>>x&1))
  if seen.bit_count()!=n-(delv>=0):return False
 return True
def solve(g):
 by=[[] for _ in edges]
 for cm in Cf:
  if cm&g==cm:
   v=cm
   while v:
    z=v&-v;i=z.bit_length()-1;by[i].append(cm);v-=z
 nodes=0
 @functools.lru_cache(None)
 def rec(rem):
  nonlocal nodes
  nodes+=1
  if not rem:return ()
  if not rem&F:return None
  r=rem; opts=None
  while r:
   z=r&-r;i=z.bit_length()-1;r-=z
   c=[cm for cm in by[i] if cm&rem==cm]
   if not c:return None
   if opts is None or len(c)<len(opts): opts=c
   if len(opts)==1:break
  opts.sort(key=lambda c:-c.bit_count())
  for cm in opts:
   ans=rec(rem^cm)
   if ans is not None:return (cm,)+ans
  return None
 ans=rec(g)
 return ans,nodes
random.seed(184)
t0=time.time(); tried=valid=totalnodes=0
if samp==0:
 # enumerate all non-star choices, forced M edges among these
 if len(others)>22:print('too many',flush=True); sys.exit()
 subsets=range(1<<len(others))
else:subsets=(random.getrandbits(len(others)) for _ in range(samp))
for seed in subsets:
 tried+=1;g=0;par=0
 for i,(u,v) in enumerate(others):
  if seed>>i&1:
   g|=bit(u,v);par ^= (1<<u)|(1<<v)
 for v in range(n-1):
  if par>>v&1:g|=bit(v,n-1)
 if g&F!=F or not biconn(g):continue
 valid+=1;ans,nodes=solve(g);totalnodes+=nodes
 if ans is None:
  print('UNROUTABLE',n,'G',g,'edges',[e for i,e in enumerate(edges) if g>>i&1],'F',[e for i,e in enumerate(edges) if F>>i&1],'nodes',nodes,'tried',tried,'valid',valid,'seconds',time.time()-t0,flush=True);break
 if valid%1000==0:print('progress',valid,'tried',tried,'nodes',totalnodes,'time',round(time.time()-t0,1),flush=True)
else:print('NO OBSTRUCTION','tried',tried,'valid',valid,'nodes',totalnodes,'seconds',time.time()-t0,flush=True)
