#!/usr/bin/env python3
"""Audit listed character matches for exponents 5,7 and lengths 35..37.

The C++ programs independently certify exhaustion of the first-character
matches.  This script separately validates every listed row over the field,
all extensions by character-invisible primes, the second-character test,
all shallow rows, and the anchor-dependent grouping.  Pure Python, exact.
"""
from itertools import product
from math import isqrt, prod
from pathlib import Path
import argparse


def run(k, ell):
    assert k in (35,36,37) and ell in (5,7)
    primes=tuple(p for p in range(2,k)
                 if all(p%d for d in range(2,isqrt(p)+1)))
    assert primes==(2,3,5,7,11,13,17,19,23,29,31)
    first,second,hidden=(41,61,(3,)) if ell==5 else (71,43,(5,17))
    visible=tuple(p for p in primes if p not in hidden)
    zero=(0,)*k; all_anchors=(1<<k)-1

    def vp(x,p):
        x=abs(x);assert x
        e=0
        while x%p==0:x//=p;e+=1
        return e
    def deep(p,j):
        row=[vp(i-j,p)%ell if i!=j else 0 for i in range(k)]
        row[j]=-sum(row)%ell
        return tuple(row)
    def options(p):return tuple(dict.fromkeys([zero]+[deep(p,j) for j in range(k)]))
    def mask(p,row):
        return all_anchors if row==zero else sum(1<<j for j in range(k) if row==deep(p,j))
    def chars(rows,q):
        return tuple(prod(pow(p,((q-1)//ell)*row[i],q) for p,row in rows)%q for i in range(k))
    def targets(q):
        ans=[]
        for tau in range(q+1):
            iz=next((i for i in range(k) if tau<q and (tau+i)%q==0),None)
            ref=1 if iz==0 else 0
            t=tuple(1 if tau==q else pow((tau+i)%q,(q-1)//ell,q) for i in range(k))
            ans.append((iz,ref,t))
        return ans
    def match(v,q,target):
        iz,ref,t=target
        return all(i==iz or v[i]*t[ref]%q==v[ref]*t[i]%q for i in range(k))

    shallow_counts=[]
    for p in primes:
        power=p
        while power<k:power*=p
        allowed=set(options(p));count=0
        for z in range(k,power):
            vals=tuple(vp(z-i,p) for i in range(k))
            if sum(vals)%ell==0:
                count+=1
                assert tuple(e%ell for e in vals) in allowed
        if count:shallow_counts.append((p,count))

    for j in range(k):
        if j>=4 and k-1-j>=4:
            pairs=((-4,1),(-2,2),(-1,4))
        elif j<=3:
            pairs=((9,10),(6,15),(5,18))
        else:
            pairs=((-9,-10),(-6,-15),(-5,-18))
        products=[a*b for a,b in pairs];sums=[a+b for a,b in pairs]
        assert len(set(products))==1 and sums[0]-2*sums[1]+sums[2]==0 and sums[0]!=sums[1]
        assert all(a*b and 0<=j+a<k and 0<=j+b<k for a,b in pairs)
        for p in primes:
            row=deep(p,j)
            assert len({(row[j+a]+row[j+b])%ell for a,b in pairs})==1

    path=Path(__file__).with_name(f'Erdos672OddRows{ell}_{k}.txt')
    records=[]
    for line in path.read_text().splitlines():
        pieces=line.split();assert pieces[0]=='ROW'
        tau=int(pieces[1].split('=')[1]); lab={int(a):int(b) for a,b in (s.split(':') for s in pieces[2:])}
        assert tuple(lab)==visible
        rows=tuple((p,zero if lab[p]==-1 else deep(p,lab[p])) for p in visible)
        records.append((tau,rows))
    expected={(5,35):(54,1732,104),(5,36):(57,2000,109),(5,37):(54,1834,110),
              (7,35):(50,46564,236),(7,36):(49,52332,245),(7,37):(54,65410,254)}
    assert len(records)==len(set(records))==expected[ell,k][0]
    T1,T2=targets(first),targets(second)
    extras=[[(row,mask(p,row),chars([(p,row)],second)) for row in options(p)] for p in hidden]
    mixed=mixed_both=single=single_both=0;survivors=set()
    for tau,rows in records:
        assert match(chars(rows,first),first,T1[tau])
        m=all_anchors
        for p,row in rows:m &=mask(p,row)
        base=chars(rows,second)
        for x in product(*extras):
            mm=m
            for _,more,_ in x:mm &=more
            vals=tuple(base[i]*prod(item[2][i] for item in x)%second for i in range(k))
            ok=any(match(vals,second,t) for t in T2)
            if mm:
                single+=1;single_both+=ok
                if ok:
                    d=dict(rows);d.update((p,item[0]) for p,item in zip(hidden,x))
                    survivors.add(tuple(d[p] for p in primes))
            else:
                mixed+=1;mixed_both+=ok
    assert mixed_both==0
    boundary={tuple(deep(p,j) for p in primes) for j in range(k)}|{tuple(zero for p in primes)}
    assert (mixed,single)==expected[ell,k][1:] and single_both==k+1
    assert len(boundary)==k+1 and survivors==boundary
    print(f'k={k}, ell={ell}: shallow={shallow_counts}, first-matches={len(records)}, '
          f'mixed={mixed}, mixed-both={mixed_both}, single={single}, single-both={single_both}')
    print(f'  distinct two-place survivors={len(survivors)}; '
          f'nonboundary={len(survivors-boundary)}, boundary missing={len(boundary-survivors)}')
    print('  all shallow rows, listed first-place matches, extensions, and groupings passed')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('ell',type=int,choices=(5,7));ap.add_argument('k',type=int,choices=(35,36,37));args=ap.parse_args()
    run(args.k,args.ell)
if __name__=='__main__':main()
