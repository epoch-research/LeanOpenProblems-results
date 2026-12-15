#!/usr/bin/env python3
"""Independently replay and check every clause in the cubic k=51..70 CNFs.

The only intended input format is the mixed-row 7,13,19 local relaxation
in Erdos672MixedAnchorSearch.md.  This does not run a SAT solver: a DRAT
checker separately verifies unsatisfiability of the resulting CNFs.
"""
import argparse
from math import isqrt
from pathlib import Path


def primes_below(k):
    return [p for p in range(2,k) if all(p%d for d in range(2,isqrt(p)+1))]

def valuation(n,p):
    n=abs(n); assert n
    e=0
    while n%p==0: n//=p; e+=1
    return e

def centered(k,p,j):
    r=[0 if i==j else valuation(i-j,p)%3 for i in range(k)]
    r[j]=-sum(r)%3
    assert sum(r)%3==0
    return tuple(r)

class Replay:
    def __init__(self,path):
        self.f=open(path)
        for line in self.f:
            if line.startswith('p '): break
        else: raise AssertionError('DIMACS header not found')
        h=line.split(); assert h[:2]==['p','cnf']
        self.variables,self.total=map(int,h[2:]);self.n=0;self.count=0
    def var(self):
        self.n+=1; return self.n
    def clause(self,*expected):
        line=self.f.readline(); assert line,('unexpected EOF',self.count)
        vals=list(map(int,line.split()));assert vals[-1]==0
        actual=tuple(vals[:-1]);assert actual==expected,(self.count,actual,expected)
        self.count+=1
    def trit(self):
        x=[self.var() for _ in range(3)];self.clause(*x)
        for i in range(3):
            for j in range(i+1,3):self.clause(-x[i],-x[j])
        return x
    def exactly_one(self,x):
        self.clause(*x)
        if len(x)<2:return
        prev=self.var();self.clause(-x[0],prev)
        for a in x[1:-1]:
            nex=self.var();self.clause(-a,nex);self.clause(-prev,nex);self.clause(-a,-prev);prev=nex
        self.clause(-x[-1],-prev)
    def finish(self):
        assert not self.f.read().strip()
        assert self.n==self.variables and self.count==self.total
        self.f.close()


def check(k,path):
    P=primes_below(k); zero=(0,)*k; row={}
    for p in P:
        opts=[zero]
        for j in range(k):
            r=centered(k,p,j)
            if r not in opts:opts.append(r)
        row[p]=opts
    b=Replay(path); sel={}
    for p in P:
        sel[p]=[b.var() for _ in row[p]];b.exactly_one(sel[p])
    for j in range(k):
        incompatible=[sel[p][h] for p in P for h,r in enumerate(row[p])
                      if r!=zero and r!=centered(k,p,j)]
        b.clause(*incompatible)
    z=b.trit();b.clause(z[0])
    # The generators 3,2,2 are independently checked to have order q-1.
    for q,g in ((7,3),(13,2),(19,2)):
        log={};x=1
        for n in range(q-1):
            assert x not in log
            log[x]=n%3;x=x*g%q
        assert x==1 and len(log)==q-1
        omega=pow(g,(q-1)//3,q)
        for x,n in log.items(): assert pow(x,(q-1)//3,q)==pow(omega,n,q)
        H=[]
        for i in range(k):
            acc=z
            for p in P:
                if p==q:continue
                weight=log[p%q]
                cv=[weight*r[i]%3 for r in row[p]]
                if not any(cv):continue
                ci=b.trit()
                for r,v in enumerate(cv):b.clause(-sel[p][r],ci[v])
                if acc is z:acc=ci;continue
                out=b.trit()
                for a in range(3):
                    for c in range(3):b.clause(-acc[a],-ci[c],out[(a+c)%3])
                acc=out
            H.append(acc)
        patterns=[]
        for root in [None]+list(range(q)):
            if root is None:compatible=[0]
            else:
                nroots=sum(i%q==root for i in range(k));compatible=[]
                for j,r in enumerate(row[q]):
                    if (r==zero and nroots<=1) or (r!=zero and all(not e or i%q==root for i,e in enumerate(r))):
                        compatible.append(j)
            if not compatible:continue
            for c in range(3):
                s=b.var();patterns.append(s)
                b.clause(-s,*[sel[q][j] for j in compatible])
                for i in range(k):
                    if root is not None and (i-root)%q==0:continue
                    value=c if root is None else (c+log[(i-root)%q])%3
                    b.clause(-s,H[i][value])
        b.clause(*patterns)
    b.finish()
    print(f'k={k}: {b.n} variables and {b.count} clauses exactly audited')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--directory',default='/workspace/erdos672_mixed_search/adaptive')
    ap.add_argument('--start',type=int,default=51);ap.add_argument('--end',type=int,default=70)
    args=ap.parse_args()
    for k in range(args.start,args.end+1):check(k,Path(args.directory)/f'k{k}_A.cnf')
