from collections import Counter
from math import gcd
import sympy as sp

def prod(a,p):
 r=1
 for x in a:r=r*x%p
 return r

def main():
 tests=0; cs=0
 for p in list(sp.primerange(5,80)):
  q=p-1; f=[1]
  for n in range(1,p):f.append(f[-1]*n%p)
  for d in range(1,q):
   N=q-d
   for t in range(min(3,N)):
    for s in range(t+1,min(4,N+1)):
     for n in range(1,N-s+1):
      lhs=f[n+s+d]*pow(f[n+s],-1,p)*f[n+t]*pow(f[n+t+d],-1,p)%p
      num=prod((n+d+j for j in range(t+1,s+1)),p)
      den=prod((n+j for j in range(t+1,s+1)),p)
      assert lhs==num*pow(den,-1,p)%p
      tests+=1
  values={}
  for u in range(1,p):
   counter=Counter(pow(u,n,p)*f[n]%p for n in range(1,p))
   values[u]=sum(v*(v-1)//2 for v in counter.values())
  g=int(sp.primitive_root(p));log={pow(g,k,p):k for k in range(q)}
  for s in sp.divisors(q):
   for b_exp in range(s):
    group=[pow(g,b_exp+s*k,p) for k in range(q//s)]
    lhs=sum(values[u] for u in group)
    rhs=0
    for d in range(1,q):
     e=gcd(d*s,q)
     for n in range(1,q-d+1):
      ratio=f[n+d]*pow(f[n],-1,p)%p
      # (g^b v^s)^d ratio=1 iff d*s*k = -d*b-log(ratio) mod q
      C=(-d*b_exp-log[ratio])%q
      rhs+=e//s if C%e==0 else 0
    assert lhs==rhs,(p,s,b_exp,lhs,rhs)
    cs+=1
 print('Exact ratio identities:',tests,'; exact full coset twist/collision counts:',cs)
 print('PASS; these finite diagnostics do not prove asymptotics')
main()
