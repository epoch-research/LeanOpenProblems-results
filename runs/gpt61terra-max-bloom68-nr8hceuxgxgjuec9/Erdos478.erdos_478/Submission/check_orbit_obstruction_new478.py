#!/usr/bin/env python3
import math, random
from collections import Counter
from fractions import Fraction
from scipy.optimize import linprog
from sympy import isprime, primitive_root

def quad_table(p):
    Q=bytearray(p)
    for k in range(1,(p+1)//2): Q[(k*k)%p]=1
    return Q

def fac(p):
    out=[1]*p
    for n in range(1,p): out[n]=out[n-1]*n%p
    return out

def exp_table(p):
    g=int(primitive_root(p)); m=(p-1)//2; h=g*g%p
    pw=[1]*m
    for k in range(1,m): pw[k]=pw[k-1]*h%p
    assert pw[-1]*h%p==1 and len(set(pw))==m
    return pw

def make_low(p):
    assert isprime(p) and p%4==3
    if p == 3:
        return (fac(p), [0, 1, 2]), 1
    q=p-1; m=q//2; h=(m-1)//2
    B=math.isqrt(h)+(math.isqrt(h)**2<h)
    QQ=quad_table(p); pw=exp_table(p)
    all_stars = h>=2*B-1
    used=list(range(1,B)) if all_stars else []
    if len(used)>=6:
        used=[1,6,2,5,3,4]+[b for b in used if b not in {1,2,3,4,5,6}]
    increments=[0]
    for b in used: increments.extend((b,(-b)%m))
    adj=[[] for _ in range(m)]
    for k in range(1,h+1):
        a,b=divmod(k,B)
        if a==0 and all_stars: continue
        u=(-a*B)%m; v=b
        adj[u].append(v); adj[v].append(u)
    stack=[0]; reverse=[]
    while stack:
        v=stack[-1]
        if adj[v]: stack.append(adj[v].pop())
        else: reverse.append(stack.pop())
    tour=list(reversed(reverse))
    increments.extend((v-u)%m for u,v in zip(tour,tour[1:]))
    assert len(increments)==m and sorted(increments)==list(range(m))
    return build(p,QQ,pw,increments), B

def build(p,QQ,pw,inc):
    q=p-1; m=q//2
    assert len(inc)==m and inc[0]==0
    w=[0]*(q+1)
    for i in range(1,m+1):
        w[i]=(pw[inc[i-1]] if QQ[i] else -pw[inc[i-1]])%p
        w[q+1-i]=(-w[i])%p
    assert len(set(w[1:]))==q and w[1]==1
    x=[1]*(q+1)
    for i in range(1,q+1): x[i]=x[i-1]*w[i]%p
    return x,w

def make_random(p,rng,QQ,pw):
    m=(p-1)//2
    u=list(range(1,m)); rng.shuffle(u)
    return build(p,QQ,pw,[0]+u)

def make_refined(p,mode,rng):
    assert p%8==7 and mode in ('min','max')
    q=p-1; m=q//2; N=(m-1)//2
    Q=quad_table(p); f=fac(p); pw=exp_table(p)
    even=list(range(2,m,2)); odd=list(range(3,m,2))
    assert len(even)==N and len(odd)==N-1
    te=[0]*N;to=[0]*N
    for _ in even: te[rng.randrange(N)]+=1
    for _ in odd: to[rng.randrange(N)]+=1
    part=[]
    for i in range(N):
        a=te[i];b=to[i]
        xa,ya=(a,0) if mode=='min' or a<2 else (1,a-1)
        za,wa=(b,0) if mode=='min' or b<2 else (1,b-1)
        if rng.randrange(2): xa,ya=ya,xa
        if rng.randrange(2): za,wa=wa,za
        part.append([xa,ya,za,wa])
    desired=sum(Q[f[n]] for n in odd); current=sum(v[2] for v in part)
    delta=desired-current
    for v in part:
        if delta>0:
            t=min(delta,v[3]);v[2]+=t;v[3]-=t;delta-=t
        elif delta<0:
            t=min(-delta,v[2]);v[2]-=t;v[3]+=t;delta+=t
        if delta==0: break
    assert delta==0
    E=[];O1=[];O0=[]
    for i,(a,b,c,d) in enumerate(part):
        E.extend([(i,0)]*a+[(i,1)]*b);O1.extend([i]*c);O0.extend([i]*d)
    rng.shuffle(E);rng.shuffle(O1);rng.shuffle(O0)
    x=[0]*(q+1);x[0]=x[1]=1;x[m]=f[m]
    orbit_ids={1:-1,p-1:-1}
    for i in range(N):
        a=pw[i+1];ai=pw[m-i-1]
        for z in (a,ai,p-a,p-ai):
            assert z not in orbit_ids
            orbit_ids[z]=i
    for n,(i,k) in zip(even,E):
        a=pw[i+1];ai=pw[m-i-1]
        x[n]= (a if Q[f[n]] else p-ai) if k==0 else (ai if Q[f[n]] else p-a)
    for n in odd:
        i=O1.pop() if Q[f[n]] else O0.pop()
        a=pw[i+1]
        x[n]=a if Q[f[n]] else p-a
    assert not O1 and not O0
    groups={}
    for n in range(1,m+1):
        a,b=orbit_ids[x[n-1]],orbit_ids[x[n]]
        key=(min(a,b),max(a,b))
        groups.setdefault(key,[]).append(n)
    marked=set()
    for (a,b),indices in groups.items():
        isbad=(a==b and a!=-1) or len(indices)>1
        if isbad:
            for i in indices:
                for j in (i-1,i):
                    if 2<=j<m: marked.add(j)
    empty=[i for i in range(N) if te[i]+to[i]==0]
    assert len(marked)<len(empty)
    rng.shuffle(empty)
    for j,i in zip(sorted(marked),empty):
        a=pw[i+1];x[j]=a if Q[f[j]] else p-a
    # p = 7 mod 8 implies chi(2)=+1; deliberately break permutation.
    x[2]=1
    for n in range(m): x[q-n]=(p-1 if n%2==0 else 1)*pow(x[n],-1,p)%p
    assert all(x[n] for n in range(q+1))
    assert all(Q[x[n]]==Q[f[n]] for n in range(q+1))
    assert all(x[n]*x[q-n]%p==(p-1 if n%2==0 else 1) for n in range(q+1))
    gg=Counter()
    for n in range(1,m+1):
        aa,bb=orbit_ids[x[n-1]],orbit_ids[x[n]]
        gg[min(aa,bb),max(aa,bb)]+=1
    assert max(gg.values())<=4
    assert max((v for (a,b),v in gg.items() if a==b),default=0)<=3
    assert x[1]==x[2]==1 and x[2]!=f[2]
    return x,len(marked),Counter(zip(te,to)),sum(z+w==0 for z,w in zip(te,to))

def checks(p,x,w,f,QQ):
    q=p-1;m=q//2
    for n in range(q+1):
        assert x[n]*x[q-n]%p== (p-1 if n%2==0 else 1)
        assert QQ[x[n]]==QQ[f[n]]
    assert x[0]==f[0]==1 and x[1]==f[1]==1 and x[m]==f[m] and x[q]==f[q]==p-1
    for n in range(m+1):
        assert QQ[(x[n]*x[m+n])%p]==QQ[(x[m]*x[2*n])%p]
    inv=[0]*(q+1)
    inv[1]=1
    for i in range(2,q+1): inv[i]=p-(p//i)*inv[p%i]%p
    ratios=[w[i+1]*inv[w[i]]%p for i in range(1,q)]
    repeated=len(set(ratios))<len(ratios)
    cs={d:sum(x[i]==x[i+d] for i in range(1,q-d+1)) for d in (2,4)}
    return len(set(x[1:])), repeated,cs

def factorial_stats(p):
    f=fac(p);q=p-1;m=q//2;Q=quad_table(p)
    cnt=Counter(f[1:]); ev=Counter(f[::2]);od=Counter(f[1::2]);
    inv=[0]*(q+1);inv[1]=1
    for i in range(2,q+1): inv[i]=p-(p//i)*inv[p%i]%p
    for a in range(1,p):
        assert cnt[a]+cnt[p-a]==cnt[inv[a]]+cnt[p-inv[a]]
        assert ev[a]==ev[p-inv[a]]
        assert od[a]==od[inv[a]]
    seen=set();rect=Counter();jhist=Counter()
    for a in range(1,p):
        if a in seen: continue
        o={a,p-a,inv[a],p-inv[a]};seen.update(o)
        if len(o)!=4: continue
        b=next(t for t in o if Q[t]) if p%4==3 else a
        b1=inv[b]
        ex,ey=ev[b],ev[p-b]
        oz,ow=od[b],od[p-b]
        assert (cnt[b],cnt[p-b],cnt[b1],cnt[p-b1]) == (ex+oz,ey+ow,ey+oz,ex+ow)
        z=sum(cnt[t]==0 for t in o)
        assert z in (0,1,2,4)
        rect[z]+=1
        jhist[ex+ey,oz+ow]+=1
    Z=lambda a: int(a not in cnt)
    z=sum(Z(a) for a in range(1,p))/q
    ms=sum(Z(a)*Z(p-a) for a in range(1,p))/q
    mi=sum(Z(a)*Z(inv[a]) for a in range(1,p))/q
    mt=sum(Z(a)*Z(p-inv[a]) for a in range(1,p))/q
    n4=sum(all(not Z(t) for t in (a,p-a,inv[a],p-inv[a])) for a in range(1,p))/q
    assert abs(n4-(1-4*z+2*mi+2*mt-ms))<1e-12
    table=Counter()
    if p%4==3:
        for i in range(1,q+1):
            even,odd=(f[i-1],f[i]) if i%2 else (f[i],f[i-1])
            table[Q[even],Q[odd]]+=1
        assert table[0,0]==table[1,0] and table[0,1]==table[1,1]
    return len(cnt)/p,z,ms,mi,mt,n4,rect,jhist,table

def lp(z):
    v0=[1,0,0,0,0,0];vi=[1,.5,0,0,0,0];vt=[1,0,.5,0,0,0]
    z2=float(z*z);A=[];b=[]
    for v in (v0,vi,vt):
        A.append([*v[:5],-1]);b.append(z2)
        A.append([-x for x in v[:5]]+[-1]);b.append(-z2)
    result=linprog([0,0,0,0,0,1],A_ub=A,b_ub=b,
             A_eq=[[1,1,1,1,1,0],[1,.5,.5,.25,0,0]],
             b_eq=[1,float(z)],bounds=[(0,None)]*6,method='highs')
    assert result.success
    delta=(4*z-1-3*z*z)/5
    assert abs(result.fun-float(delta))<1e-9
    n0=z*z-delta;ni=nt=4*delta;n3=4*(z-z*z-3*delta);n4=Fraction(0)
    assert sum([n0,ni,nt,n3,n4])==1
    assert n0+(ni+nt)/2+n3/4==z
    assert all(v>=0 for v in (n0,ni,nt,n3,n4,delta))
    return delta, result.x

def check_graph(p):
    f=fac(p);q=p-1;m=q//2
    iv=[0]*(q+1);iv[1]=1
    for i in range(2,q+1): iv[i]=p-(p//i)*iv[p%i]%p
    orb=lambda a:min(a,p-a,iv[a],p-iv[a])
    degree=Counter(); edge=Counter();te=Counter();to=Counter()
    for i in range(1,m+1):
        a,b=orb(f[i-1]),orb(f[i]); edge[min(a,b),max(a,b)]+=1
        degree[a]+=1;degree[b]+=1
    for i in range(1,m):
        (te if i%2==0 else to)[orb(f[i])]+=1
    assert max(edge.values())<=4
    assert max((c for (a,b),c in edge.items() if a==b),default=0)<=3
    for a in range(1,p):
        o={a,p-a,iv[a],p-iv[a]}
        if len(o)==4:
            v=orb(a); assert degree[v]==2*(te[v]+to[v])

def field_duplication_failures(p,x):
    m=(p-1)//2; inv4=pow(4,-1,p); t=1; bad=[]
    for n in range(m+1):
        if x[n]*x[m+n]%p != x[m]*t*x[2*n]%p: bad.append(n)
        t=t*inv4%p
    return bad

def check_multifold_projection(p,d):
    assert isprime(p) and (p-1)%(4*d)==0
    f=fac(p);m=(p-1)//2
    ch=lambda a:pow(a,(p-1)//d,p)
    assert ch(f[m])==1
    for n in range(0,m+1,d):
        assert ch(f[n])*ch(f[m+n])%p==ch(f[2*n])

def check_quartic(p):
    assert isprime(p) and p%16==1
    f=fac(p); m=(p-1)//2
    chi=lambda a: pow(a,(p-1)//4,p)
    assert chi(f[m])==1 and chi(4)==1
    for n in range(m+1):
        assert chi(f[n])*chi(f[m+n])%p==chi(f[2*n])

def main():
    print('LP sharp checks')
    for z in [Fraction(1,3),Fraction(7,20),Fraction(3,8),Fraction(1,2),Fraction(3,4)]:
        d, sol=lp(z); print(' z=',z,' delta=',d, 'solver=',round(sol[-1],9))
    print('\nactual factorial stats')
    for p in [23,103,10007,100003,1000003]:
        assert isprime(p) and p%4==3
        a,z,ms,mi,mt,n4,rect,jhist,T=factorial_stats(p)
        print(p, 'A/p',f'{a:.6f}','z',f'{z:.6f}','m_s,m_i,m_t',*[f'{x:.6f}' for x in (ms,mi,mt)],'n4',f'{n4:.6f}','edgeQ',dict(T))
    print('\nsmall-support exact model')
    for p in [103,10007,100003]:
        QQ=quad_table(p);f=fac(p);(x,w),B=make_low(p)
        s,repeated,cs=checks(p,x,w,f,QQ)
        m=(p-1)//2;h=(m-1)//2
        assert s<=4*(B+h//B)
        if B>=7: assert repeated
        if B>=11: assert cs[2]>2 or cs[4]>4
        bad=field_duplication_failures(p,x); assert bad
        print(p,'B',B,'support',s,'bound',4*(B+h//B),'repeat lag1',repeated,'c2,c4',cs,'field duplication failures',len(bad),'first',bad[0])
    print('\nPoisson-degree extreme words')
    for p in [10007,100103]:
        if p%8!=7: continue
        for mode in ('min','max'):
            x,marks,hist,empty=make_refined(p,mode,random.Random(478))
            print(p,mode,'support/p',round(len(set(x[1:]))/p,6),'modified',marks,'empty_orbits',empty)
    print('\nquadratic-preserving random permutation trials')
    p=10007; QQ=quad_table(p);pw=exp_table(p);f=fac(p);rng=random.Random(478)
    samples=[]
    for _ in range(20):
        x,w=make_random(p,rng,QQ,pw)
        s,rep,cs=checks(p,x,w,f,QQ)
        samples.append(s/p)
        assert rep
    print('p',p,'n',len(samples),'mean',round(sum(samples)/len(samples),6),'range',round(min(samples),6),round(max(samples),6))
    print('\nquartic duplication checks')
    for p in [17,97,113,1009,100129]:
        if isprime(p) and p%16==1:
            check_quartic(p); print(p, 'OK')
    print('\nall-prime graph and construction checks up to 500')
    for p in range(3,501,4):
        if not isprime(p): continue
        check_graph(p)
        (x,w),B=make_low(p)
        s,repeat,cs=checks(p,x,w,fac(p),quad_table(p))
        h=(p-3)//4
        assert s<=4*(B+h//B)
        if B>=7: assert repeat
        if B>=11: assert cs[2]>2 or cs[4]>4
    for p,d in [(241,3),(241,5),(1009,3),(1009,4),(1009,6),(1009,7)]:
        check_multifold_projection(p,d)
    print('all checks passed')
if __name__=='__main__': main()
