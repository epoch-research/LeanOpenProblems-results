#!/usr/bin/env python3
from math import pi, sqrt
from itertools import product
import numpy as np
from sympy import primitive_root

def check(p,d,a):
 q=p-1
 logs=np.zeros(p,dtype=int); z=1
 for k in range(q):
  logs[z]=k; z=z*int(primitive_root(p))%p
 chi=np.exp(2j*pi*np.outer(np.arange(q),logs)/q); chi[:,0]=0
 e=np.exp(2j*pi*np.arange(p)/p)
 G=np.empty((q,p),dtype=complex)
 for u in range(p): G[:,u]=chi @ e[(u*np.arange(p))%p]
 main=0j; deg=0j; nondeg=0j; degabs=0.
 for ts in product(range(p),repeat=d-1):
  us=[-ts[0]%p]+[(ts[j-1]-ts[j])%p for j in range(1,d-1)]+[ts[-1]]
  assert sum(us)%p==0
  K=np.sum(np.conj(chi[:,a])*np.prod(G[:,us],axis=1))/q
  s=sum(u==0 for u in us)
  phase=e[(-sum(ts))%p]
  if s:
   pred=q**(s-1)*(-1)**(d-s)
   assert abs(K-pred)<1e-7*(1+abs(pred)),(p,d,a,us,K,pred)
   if s==d: main+=phase*K
   else: deg+=phase*K;degabs+=abs(K)
  else:
   assert abs(K)<=d*p**((d-1)/2)+1e-7
   nondeg+=phase*K
 direct=sum(int(np.prod([(x+j)%p for j in range(1,d+1)],dtype=np.int64)%p==a) for x in range(p))
 val=(main+deg+nondeg)/p**(d-1)
 assert abs(val-direct)<1e-7*(1+direct),(p,d,a,val,direct)
 assert abs(main/p**(d-1)-(q/p)**(d-1))<1e-8
 assert degabs/p**(d-1)<=2**d/p+1e-8
 if d==2:
  leg=pow((1+4*a)%p,q//2,p)
  leg=-1 if leg==p-1 else leg
  assert direct==1+leg
  klo=lambda b:sum(e[(x+b*pow(x,-1,p))%p] for x in range(1,p))
  s=sum(e[-t%p]*klo(-a*t*t%p) for t in range(1,p))
  assert abs(s-(1+p*leg))<1e-7
 print('hyper-Kloosterman exact identity:',p,d,a,'root count',direct,'degenerate normalized l1',round(degabs/p**(d-1),6))
for p in [5,7,11]:
 for d in range(2,min(5,p-1)):
  for a in [1,2]:check(p,d,a)
print('All finite hyper-Kloosterman tests passed (not an asymptotic proof).')
