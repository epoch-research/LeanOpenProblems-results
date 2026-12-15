from sage.all import *
for p in list(prime_range(3,80)):
 F=GF(p); Rx=PolynomialRing(F,'X'); X=Rx.gen(); Rt=PolynomialRing(F,'T'); T=Rt.gen(); q=p-1
 vals=[F(1)]
 for n in range(1,p): vals.append(vals[-1]*n)
 P=Rx.lagrange_polynomial([(F(n),vals[n]) for n in range(p)])
 K=sum(vals)
 assert P(X+1)-(X+1)*P==1-(X+1)**q+K*(X**p-X)
 ss=[sum(v**k for v in vals[1:]) for k in range(q)]
 H=sum(ss[k]*T**(q-1-k) for k in range(q))
 assert all(H(a)==-sum(v==a for v in vals[1:])/a for a in F if a!=0)
 D=gcd(T**q-1,H).degree()
 assert D==q-len(set(vals[1:]))
print('PASS: exact factorial interpolation and global gcd for every odd prime < 80')
