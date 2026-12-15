import math
def primerange(a,b):
    for p in range(max(2,a),b):
        if all(p%d for d in range(2,math.isqrt(p)+1)):
            yield p

def approx(a,p):
    if a==0:return (0,1)
    if a==1:return (1,1)
    L=math.isqrt(p)
    if L*L<p:L+=1
    z=sorted(((a*i)%p,i) for i in range(L+1))
    _,j=min((z[i+1][0]-z[i][0],i) for i in range(L))
    u=z[j+1][0]-z[j][0];v=z[j+1][1]-z[j][1]
    if v<0:u=-u;v=-v
    assert 0<v<p and (a*v-u)%p==0
    return u,v

def pmul(x,y,p):
 z=[0]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):z[i+j]=(z[i+j]+a*b)%p
 while len(z)>1 and z[-1]==0:z.pop()
 return z

def polyprod(lin, lo, hi,p):
 z=[1]
 for j in range(lo,hi):z=pmul(z,[(lin[0]+j)%p,lin[1]%p],p)
 return z

def psub(x,y,p):
 z=[((x[i] if i<len(x) else 0)-(y[i] if i<len(y) else 0))%p for i in range(max(len(x),len(y)))]
 while len(z)>1 and z[-1]==0:z.pop()
 return z

def peval(z,t,p):
 val=0
 for v in reversed(z):val=(val*t+v)%p
 return val

maps=0;pairchecks=0
for p in list(primerange(5,80)):
 f=[1]*p
 for n in range(1,p):f[n]=f[n-1]*n%p
 for a in range(p):
  u,v=approx(a,p);M=abs(u)+v
  D=max(1,int((p/M)**(1/3)))
  while (D+1)**3*M<=p:D+=1
  while D**3*M>p and D>1:D-=1
  if M*D>=p:continue
  for b in range(p):
   if a==1 and b==0:continue
   groups=[]
   for t in range(p):
    tag=(v*t//p,(u*t+b)//p)
    if not groups or groups[-1][0]!=tag:groups.append((tag,[]))
    if f[(v*t)%p]==f[(u*t+b)%p]:groups[-1][1].append(t)
   assert len(groups)<=M+1
   polys={}
   for d in range(1,D+1):
    left=polyprod((0,v),1,v*d+1,p)
    if u>0:
     right=polyprod((b,u),1,u*d+1,p)
     pol=psub(left,right,p)
    elif u<0:
     right=polyprod((b,u),-(-u*d)+1,1,p) # b+u*t, b+u*t-1, ..., b+u*t-(-u*d)+1
     pol=psub(pmul(left,right,p),[1],p)
    else:pol=psub(left,[1],p)
    assert len(pol)>1 or pol[0]!=0,(p,a,b,u,v,d)
    assert len(pol)-1<=M*d
    roots=sum(peval(pol,t,p)==0 for t in range(p))
    assert roots<=len(pol)-1
    polys[d]=pol
   S=sum(len(pos) for _,pos in groups)
   nlong=nshort=0
   for _,pos in groups:
    for x,y in zip(pos,pos[1:]):
     d=y-x
     if d>D:nlong+=1
     else:
      nshort+=1;pairchecks+=1
      assert peval(polys[d],x,p)==0,(p,a,b,u,v,d,x)
   assert nlong<=p//(D+1)
   assert nshort<=M*D*(D+1)//2
   assert S<=M+1+p//(D+1)+M*D*(D+1)//2
   maps+=1
print('verified maps',maps,'short equality-pair polynomial checks',pairchecks)

# Check the explicit near-injective Wilson/permutation model in exponent form.
for h in range(3, 102, 2):
    r, t, m = h//2, 2*h, 4*h
    def centered(k):
        k %= h
        return k if k <= r else k-h
    S = [None]*(m+1)
    S[0] = 0
    for k in range(h):
        S[2*k+1] = centered(k) % t
        c = centered(k+1)
        S[2*k+2] = (h-c+t*(c<0)) % m
    S[m] = t
    for i in range(1,t):
        S[m-i] = ((i+1)*t-S[i]) % m
    v = [(S[i]-S[i-1])%m for i in range(1,m+1)]
    assert len(set(v))==m and v[0]==0
    assert all((S[i]+S[m-i]-(i+1)*t)%m==0 for i in range(m+1))
    assert all((v[m-1-i]-v[i]-t)%m==0 for i in range(m))
    assert len(set(S[1:]))==m-1 and set(range(m))-set(S[1:])=={3*h}
    repeated = [(i,j) for i in range(1,m+1) for j in range(i+1,m+1) if S[i]==S[j]]
    assert repeated==[(1,m-1)]
    assert set(S[::2]) & set(S[1::2]) == {0}
    assert (v[h]-v[h-1])%m == (v[h+1]-v[h])%m
print('verified near-injective model for 50 odd parameter values')

# Verify the actual multiplication example and odd-gap signed pairing.
p=73
f=[1]*p
for i in range(1,p): f[i]=f[i-1]*i%p
assert [f[1],f[37],f[2]]==[1,50,2]
assert [f[10],f[46],f[20]]==[43,67,51]
assert len({f[1],f[37],f[2],f[10],f[46],f[20]})==6
assert next(k for k in range(1,p) if pow(4,k,p)==1)==9
assert f[1]*f[37]*pow(f[2],-1,p)%p == f[10]*f[46]*pow(f[20],-1,p)%p == 25
for d in range(1,p,2):
    plus=sum(f[n+d]==f[n] for n in range(p-d))
    minus=sum(f[n+d]==(-f[n])%p for n in range(p-d))
    assert plus==minus
print('verified actual p=73 multiplication example and all odd-gap pairings')

