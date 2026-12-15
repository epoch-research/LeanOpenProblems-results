import numpy as np
p=7
q=p**3
# x=a+b*t+c*t^2 with t^3=2 over F_7. x^3-2 has no root.
def coeff(x): return (x%7, (x//7)%7, x//49)
def enc(a): return int(a[0]+7*a[1]+49*a[2])
def mul(x,y):
 a,b,c=coeff(x); d,e,f=coeff(y)
 return enc(((a*d+2*(b*f+c*e))%7,(a*e+b*d+2*c*f)%7,(a*f+b*e+c*d)%7))
def add(x,y):
 a,b,c=coeff(x); d,e,f=coeff(y)
 return enc(((a+d)%7,(b+e)%7,(c+f)%7))
def neg(x):return enc(tuple((-v)%7 for v in coeff(x)))
def powf(a,n):
 x=1
 while n:
  if n&1:x=mul(x,a)
  a=mul(a,a);n//=2
 return x
chi=[0]*q
for a in range(1,q):chi[a]=1 if powf(a,(q-1)//2)==1 else -1
g=[1,-1,-1,1,-1,1,1]
C=[sum(g[a]*g[(h-a)%p] for a in range(p)) for h in range(p)]
print('g=',g,'C=',C)
beta=None
for b in range(p,q):
 if [chi[add(1,mul(a,b))] for a in range(7)]==g:
  beta=b;break
print('beta=',beta, 'coeff=',coeff(beta))
assert beta is not None and chi[neg(1)] == -1
# Points for E=F_7 beta; color a; k=1 and no tail.
A=[]
for a in range(7):
 t=mul(a,beta);den=add(1,t);inv=powf(den,q-2)
 for x in range(q):
  y=add(neg(t),mul(mul(x,x),inv))
  A.append((*coeff(x),*coeff(y),a))
A=np.array(A,dtype=np.int16)
assert len(A)==2401 and len(set(map(tuple,A)))==len(A)
# Direct O(|A|^2) ordered group convolution. Count all 7^7 targets.
weights=(7**np.arange(7,dtype=np.int64))
counts=np.zeros(7**7,dtype=np.int32)
for a in A:
 ids=(((A+a)%7)*weights).sum(axis=1)
 np.add.at(counts,ids,1)
print('group_size=',len(counts),'A_size=',len(A),'mean=',float(counts.mean()),'min,max=',int(counts.min()),int(counts.max()),'hist=',[(i,int(np.sum(counts==i))) for i in range(13)])
assert counts.min()>=2 and counts.max()<=12
# Independently check exact expression for all targets using vectorized field ops.
M_add=np.empty((q,q),dtype=np.int16)
M_mul=np.empty((q,q),dtype=np.int16)
for x in range(q):
 for y in range(q):M_add[x,y]=add(x,y);M_mul[x,y]=mul(x,y)
chi=np.array(chi,dtype=np.int8)
arr=np.arange(q)
u2=M_mul[arr,arr]
for a in range(7):
 h=mul(a,beta)
 vv=M_add[arr,h]
 val=M_add[M_mul[add(2,h),vv][None,:],np.array([neg(int(z)) for z in u2])[:,None]]
 expect=7+C[a]*chi[val]
 # compressed (u,v,color) integer id = u + q*v + q^2*a
 actual=counts[a*q*q:(a+1)*q*q].reshape((q,q)).T
 assert np.array_equal(actual,expect)
print('all 823543 targets: exact colored-graph formula verified')
# Check Jacobi's r4 identity on selected small values by independent square enumeration.
from math import isqrt, log, pi

def divisor_sigma(n):
    return sum(d + (n//d if d*d != n else 0) for d in range(1,isqrt(n)+1) if n%d==0)

def jacobi(n):
    return 8*(divisor_sigma(n)-(4*divisor_sigma(n//4) if n%4==0 else 0))

def r2_sieve(X):
    r=[0]*(X+1)
    for x in range(-isqrt(X),isqrt(X)+1):
        for y in range(-isqrt(X-x*x),isqrt(X-x*x)+1):
            r[x*x+y*y]+=1
    return r

r2=r2_sieve(1000)
for n in range(1,1001):
    assert sum(r2[t]*r2[n-t] for t in range(n+1))==jacobi(n)
for k in range(1,5):
    n=65**k
    signs_count=0
    for x in range(-isqrt(n),isqrt(n)+1):
        t=n-x*x;y=isqrt(t)
        if y*y==t:signs_count+=1 if y==0 else 2
    assert signs_count==4*(k+1)**2
    print('65^%d two-square signed=%d, log n=%.4f'%(k,signs_count,log(n)))
for n in (1000003,111546435,3234846615):
    H=int(log(n))
    avg=sum(jacobi(t)/t for t in range(n,n+H))/H
    print('n=%d H=%d normalized r4(start)=%.6f window=%.6f pi^2=%.6f'%(n,H,jacobi(n)/n,avg,pi*pi))
