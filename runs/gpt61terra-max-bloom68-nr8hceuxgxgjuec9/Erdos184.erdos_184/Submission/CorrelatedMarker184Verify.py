#!/usr/bin/env python3
"""Finite edge-accounting checks for CorrelatedMarker184Research.md.
Not a proof of a probability bound or of any asymptotic statement.
"""
from itertools import product
from math import sqrt, log, exp, prod, comb
from fractions import Fraction
from random import Random
from collections import Counter


def E(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(c) == len(set(c))
    return {E(c[i], c[(i+1) % len(c)]) for i in range(len(c))}


def walecki(q):
    assert q >= 3 and q % 2
    r = (q-1)//2
    inf = 2*r
    out = []
    for i in range(r):
        cyc = [inf, i]
        for k in range(1, r):
            cyc.extend([(i-k) % (2*r), (i+k) % (2*r)])
        cyc.append((i-r) % (2*r))
        out.append(tuple(cyc))
    seen = set()
    for c in out:
        es = cycle_edges(c)
        assert len(es) == q and not (seen & es)
        seen |= es
    assert len(seen) == q*(q-1)//2
    return out


def torus(q):
    """Explicit complementary Hamilton cycles of C_q square C_q."""
    c1 = tuple(((1-y+k) % q, y) for y in range(q) for k in range(q))
    c2 = tuple((x, (1-x+k) % q) for x in range(q) for k in range(q))
    e1, e2 = cycle_edges(c1), cycle_edges(c2)
    all_edges = {E((x,y), ((x+1)%q,y)) for x in range(q) for y in range(q)}
    all_edges |= {E((x,y), (x,(y+1)%q)) for x in range(q) for y in range(q)}
    assert len(c1) == len(c2) == q*q
    assert len(all_edges) == 2*q*q
    assert not (e1 & e2) and e1 | e2 == all_edges
    return c1, c2


def fiber_vertices(qs, axes):
    fixed = [j for j in range(len(qs)) if j not in axes]
    for values in product(*(range(qs[j]) for j in fixed)):
        base = [0]*len(qs)
        for j, x in zip(fixed,values): base[j]=x
        yield base


def product_checks(qs, seed):
    assert len(qs)%2 == 0
    for i in range(0,len(qs),2): assert qs[i]==qs[i+1]
    n = prod(qs); d = sum(q-1 for q in qs)
    family = []
    full = set()
    for axis,q in enumerate(qs):
        for base in fiber_vertices(qs,{axis}):
            for cyc in walecki(q):
                vertices = []
                for x in cyc:
                    v=base[:]; v[axis]=x; vertices.append(tuple(v))
                es=cycle_edges(vertices)
                assert not (full & es)
                full |= es
                family.append((tuple(vertices), es))
    assert len(full) == n*d//2
    expected = sum((n//q)*((q-1)//2) for q in qs)
    assert len(family) == expected

    rng=Random(seed)
    marked=set(); source=set()
    for cyc,es in family:
        e=rng.choice(sorted(es))
        assert e not in marked
        marked.add(e)
        path=es-{e}
        # Deleting exactly one edge from a simple cycle is one simple path.
        deg=Counter(v for f in path for v in f)
        assert len(path)==len(cyc)-1 and sorted(deg.values()).count(1)==2
        assert all(x in (1,2) for x in deg.values())
        assert not source.intersection(path)
        source |= path
    assert not(marked & source) and marked | source == full
    assert len(marked)==len(family)

    repacked=[]; result=set()
    for a in range(0,len(qs),2):
        b=a+1; q=qs[a]
        c1,c2=torus(q)
        for base in fiber_vertices(qs,{a,b}):
            for hc in walecki(q):
                for tc in (c1,c2):
                    vs=[]
                    for x,y in tc:
                        v=base[:]; v[a]=hc[x]; v[b]=hc[y]; vs.append(tuple(v))
                    es=cycle_edges(vs)
                    assert len(es)==q*q and not (result & es)
                    result |= es; repacked.append(tuple(vs))
    expected_out=sum((n//(qs[i]**2))*(qs[i]-1) for i in range(0,len(qs),2))
    assert result == full and len(repacked) == expected_out
    # A joint reserve chosen *after* this explicit repacking has one distinct
    # edge per new cycle, and makes each complementary path close in one edge.
    joint={min(cycle_edges(c)) for c in repacked}
    assert len(joint)==len(repacked)
    assert len(joint)<n
    print('product',qs,'n',n,'d',d,'old paths',len(family),
          'marked reserve edges',len(marked),'repacked cycles',len(repacked))


def poisson_binomial(probs):
    dist=[1.0]
    for p in probs:
        nxt=[0.0]*(len(dist)+1)
        for k,v in enumerate(dist):
            nxt[k] += v*(1-p); nxt[k+1] += v*p
        dist=nxt
    return dist


def concentration_checks():
    # K6 with two marked triangles; other nine edges independently sampled.
    V=range(6); edges={E(i,j) for i in V for j in V if i<j}
    fs=[cycle_edges((0,1,2)),cycle_edges((3,4,5))]
    assert not(fs[0]&fs[1])
    outside=edges-(fs[0]|fs[1]); d=5; delta=.5; q=d**(-delta)
    count=0
    for mask in range(1<<6):
        S={v for v in V if (mask>>v)&1}
        I={e for e in edges if e[0] in S and e[1] in S}
        probs=[len(F&I)/len(F) for F in fs]+[q for e in outside if e in I]
        mu=sum(probs)
        assert mu <= q*len(I)+1e-12
        p=poisson_binomial(probs)
        assert abs(sum(p)-1)<1e-10
        for k in range(1,len(p)):
            if mu and k>mu:
                tail=sum(p[k:]); bound=(exp(1)*mu/k)**k
                assert tail <= bound+1e-10
                count+=1
    print('dependent-group Poisson-binomial inequalities checked:',count)


def multiscale_formula_checks():
    for h in (8,16,32,64,128):
        L=(h//2).bit_length()-1
        q0=2*h**4+1
        sizes=[]
        for j in range(L): sizes += [2*h**4*(2**j)+1]*2
        sizes += [q0]*(h-2*L)
        assert len(sizes)==h and (h-2*L)%2==0
        d=sum(q-1 for q in sizes)
        assert q0*q0>=d and max(sizes)<=2*h**5+1
        assert len(set(sizes))==L
        n=prod(sizes)
        old=sum((n//q)*((q-1)//2) for q in sizes)
        new=sum((n//(sizes[i]**2))*(sizes[i]-1) for i in range(0,h,2))
        assert old*2 > n*(h-1) and new<n
        # A one-coordinate fiber cut has size n/q0 and q0-1 crossing edges
        # per vertex; the global maximum degree has h positive contributions.
        assert (q0-1)*(h-2*L)<=d
        print('symbolic h',h,'levels',L,'digits(n)',len(str(n)),
              'old/n',float(old/n),'new/n',float(new/n))


def quota_moment_checks():
    """Exact finite-population upper-orthant and Maclaurin inequalities."""
    count=0
    for ell in range(2,16):
        for k in range(ell+1):
            for a in range(ell+1):
                # Probability that a specified a-set is entirely sampled.
                joint = Fraction(comb(ell-a,k-a),comb(ell,k)) if a<=k else Fraction(0)
                assert joint <= Fraction(k,ell)**a
                for z in (Fraction(1,3),Fraction(1,2),Fraction(2),Fraction(3)):
                    mgf=Fraction(0)
                    for j in range(a+1):
                        if j<=k and k-j<=ell-a:
                            mgf += Fraction(comb(a,j)*comb(ell-a,k-j),comb(ell,k))*z**j
                    bound=(1+Fraction(a,ell)*(z-1))**k
                    assert mgf<=bound
                    count+=1
    print('exact hypergeometric upper-orthant/Maclaurin checks:',count)


def expansion_checks():
    # Check the Rayleigh-derived cut lower bound on every small product cut.
    for q1,q2 in ((3,3),(3,5)):
        vertices=list(product(range(q1),range(q2))); n=len(vertices)
        index={v:i for i,v in enumerate(vertices)}
        edges=set()
        for x,y in vertices:
            for x2 in range(q1):
                if x2!=x: edges.add(E(index[(x,y)],index[(x2,y)]))
            for y2 in range(q2):
                if y2!=y: edges.add(E(index[(x,y)],index[(x,y2)]))
        ncuts=0
        for mask in range(1,(1<<n)-1):
            s=mask.bit_count()
            if s>n//2: continue
            cut=sum(((mask>>u)&1)!=((mask>>v)&1) for u,v in edges)
            assert 2*cut >= min(q1,q2)*s
            ncuts+=1
        print('all small product cuts checked:',(q1,q2),ncuts)


def large_parameter_expansion_checks():
    for h in (1024,2048,4096):
        L=(h//2).bit_length()-1
        sizes=[]
        for j in range(L): sizes += [2*h**4*(2**j)+1]*2
        sizes += [2*h**4+1]*(h-2*L)
        d=sum(q-1 for q in sizes)
        for Q in (1,2,3):
            sampled_lower=(min(sizes)/2)/sqrt(d)
            required=16*(Q+4)*log(d)
            assert sampled_lower>=required
        assert min(sizes)**2>=d
        print('large h',h,'levels',L,'q*h lower',round(sampled_lower),
              'required Q=3',round(required))


def parity_quota_checks(qs, seed):
    # Build an actual product, sample fixed quotas per cycle, then add two
    # forests for connectivity and even-source parity.
    n=prod(qs); d=sum(q-1 for q in qs); rate=d**(-.5)
    vertices=list(product(*(range(q) for q in qs)))
    families=[]; full=set()
    for axis,q in enumerate(qs):
        assert q>=sqrt(d)
        for base in fiber_vertices(qs,{axis}):
            for cyc in walecki(q):
                vs=[]
                for x in cyc:
                    v=base[:];v[axis]=x;vs.append(tuple(v))
                es=cycle_edges(vs)
                assert not full.intersection(es)
                full.update(es);families.append(es)
    assert len(full)==n*d//2
    rng=Random(seed); R=set(); quotas=[]
    for es in families:
        k=int(rate*len(es)); assert 1<=k<=len(es)
        assert rate/2<=k/len(es)<=rate
        draw=set(rng.sample(sorted(es),k))
        quotas.append(k);R.update(draw)
    assert len(R)==sum(quotas)
    assert all(len(R&es)==k for es,k in zip(families,quotas))

    def spanning_forest(edges):
        par={v:v for v in vertices}
        def find(v):
            while par[v]!=v:
                par[v]=par[par[v]]; v=par[v]
            return v
        out=set()
        for u,v in sorted(edges):
            ru,rv=find(u),find(v)
            if ru!=rv: par[ru]=rv;out.add((u,v))
        return out

    T=spanning_forest(full); assert len(T)==n-1
    H0=full-(R|T); FT=spanning_forest(H0)
    adj={v:[] for v in vertices}
    for u,v in FT: adj[u].append(v);adj[v].append(u)
    deg=Counter(v for e in H0 for v in e)
    par={};order=[]
    for root in vertices:
        if root in par: continue
        par[root]=None; stack=[root]
        while stack:
            v=stack.pop();order.append(v)
            for w in adj[v]:
                if w not in par: par[w]=v;stack.append(w)
    odd={v:deg[v]%2 for v in vertices};F=set()
    for v in reversed(order):
        if par[v] is not None and odd[v]:
            F.add(E(v,par[v]));odd[par[v]] ^= 1
    assert all(not odd[v] for v in vertices if par[v] is None)
    Rplus=R|T|F;H=full-Rplus
    assert len(Rplus-R)<=2*(n-1) and R<=Rplus and T<=Rplus
    assert all(x%2==0 for x in Counter(v for e in H for v in e).values())
    assert all(x%2==0 for x in Counter(v for e in Rplus for v in e).values())
    fragments=0
    for es in families:
        left=es-Rplus; degleft=Counter(v for e in left for v in e)
        # A proper subgraph of a cycle is a disjoint union of paths.
        assert len(Rplus&es)>=1 and all(x<=2 for x in degleft.values())
        paths=sum(x==1 for x in degleft.values())//2
        assert paths<=len(Rplus&es)
        fragments+=paths
    assert fragments <= sum(quotas)+2*(n-1)
    print('quota and parity repair:',qs,'n',n,'raw reserved',len(R),
          'added',len(Rplus-R),'source fragments',fragments)


if __name__=='__main__':
    for q in (3,5,7,9,11): walecki(q); torus(q)
    concentration_checks()
    quota_moment_checks()
    expansion_checks()
    large_parameter_expansion_checks()
    parity_quota_checks([3,3],184)
    parity_quota_checks([7,7],184)
    for i,qs in enumerate(([3,3],[3,3,5,5],[5,5,5,5],[3,3,3,3,3,3])):
        product_checks(qs,184+i)
    multiscale_formula_checks()
    print('All checks passed. These finite tests do not prove Erdős 184.')
