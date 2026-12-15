#!/usr/bin/env python3
"""Finite checks of the unrestricted half-heavy Heisenberg refactorization.

Uses explicit simple cycles, including a checked 27-vertex triple template,
and exact edge counts.  It imports no optimizer; the p=3 templates are
static certificates.  Exhaustion is finite, not a proof for all p.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from random import Random

import Nonabelian184ResearchVerify as nh
from HeavyResolution184ResearchHeisenbergVerify import (
    E, X, Y, Z, class_edge_map, mul, inv, check_cycle, check_heavy)


# The three cycles partition Cay(H_3, +/-{X,Y,Z}); encoded by 9x+3y+z.
TRIPLE3_INDICES = [
 [0, 9, 10, 11, 20, 2, 8, 26, 17, 13, 22, 21, 12, 14, 23, 5, 3, 4, 7, 6, 24, 15, 16, 25, 18, 19, 1],
 [0, 18, 23, 22, 4, 1, 2, 11, 16, 7, 25, 24, 20, 19, 26, 21, 3, 12, 13, 9, 17, 8, 5, 14, 10, 15, 6],
 [0, 2, 5, 4, 13, 14, 15, 17, 16, 12, 11, 9, 18, 20, 22, 24, 26, 25, 23, 21, 19, 10, 1, 7, 8, 6, 3],
]

# Three Hamilton cycles on F_3^2 with directions +/- (1,0),(0,1),(1,1).
LOCAL3 = [
 [(0,0),(0,2),(1,0),(2,1),(2,0),(2,2),(1,2),(1,1),(0,1)],
 [(0,0),(2,2),(1,1),(2,1),(0,2),(0,1),(1,2),(2,0),(1,0)],
 [(0,0),(1,1),(1,0),(1,2),(0,2),(2,2),(2,1),(0,1),(2,0)],
]


def k3_tuple(i):
    return (i//9, (i//3)%3, i%3)


def circulant_factors(p, k):
    """Verify two Hamilton factors of Cay(Z_{p^3}, +/-{1,k p^2}).

    The finite construction switches adjacent fibers alternately at 0,k.
    The proof for all p may instead invoke the cited 4-regular circulant
    Hamilton-decomposition theorem.
    """
    k = min(k, p-k)
    assert 1 <= k <= (p-1)//2
    d, n = p*p, p**3
    ed = nh.edge
    A = {ed(x,(x+1)%n) for x in range(n)}
    B = {ed(x,(x+k*d)%n) for x in range(n)}
    expected = A | B
    assert len(A) == len(B) == n and not A & B
    def v(i,j):
        return i+(j%p)*d
    for i in range(d-1):
        j = (i%2)*k
        horizontal = {ed(v(i,j),v(i+1,j)), ed(v(i,j+k),v(i+1,j+k))}
        vertical = {ed(v(i,j),v(i,j+k)), ed(v(i+1,j),v(i+1,j+k))}
        assert horizontal <= A and vertical <= B
        A = (A-horizontal)|vertical
        B = (B-vertical)|horizontal
        assert len(nh.trace_two_regular(A)) == 1
        assert len(nh.trace_two_regular(B)) == d-i-1
    ca, cb = nh.trace_two_regular(A), nh.trace_two_regular(B)
    assert len(ca) == len(cb) == 1 and A | B == expected and not A & B
    assert len(ca[0]) == len(cb[0]) == n
    return ca[0], cb[0]


@lru_cache(maxsize=None)
def pair_cycles(p, a, b):
    assert nh.hcomm(a,b,p) != E
    cs = nh.h_noncomm_pair(p,a,b,nh.heisenberg_hamilton(p))
    emap = class_edge_map(nh.hvertices(p),[a,b],p)
    nh.check_partition(set(emap),cs)
    assert all(len(c)==p**3 for c in cs)
    return tuple(tuple(c) for c in cs)


@lru_cache(maxsize=None)
def triple_cycles(p, a, b, z):
    """Integral Hamilton partition of noncommuting a,b and central z."""
    assert nh.hcomm(a,b,p) != E and z[:2] == (0,0) and z != E
    std = nh.heisenberg_hamilton(p)
    if p == 3:
        base = [[k3_tuple(i) for i in c] for c in TRIPLE3_INDICES]
        assert z in (nh.hcomm(a,b,p), inv(nh.hcomm(a,b,p),p))
        cs = nh.h_noncomm_pair(p,a,b,base)
    else:
        c1,c2 = nh.h_noncomm_pair(p,a,b,std)
        next_z = mul(c1[0],z,p)
        shift = c1.index(next_z)
        assert shift % (p*p) == 0
        k = shift//(p*p)
        assert 1 <= k < p
        assert all(c1[(j+shift)%len(c1)] == mul(c1[j],z,p)
                   for j in range(len(c1)))
        cidx1,cidx2 = circulant_factors(p,k)
        cs = [[c1[i] for i in cidx1], [c1[i] for i in cidx2], c2]
    emap = class_edge_map(nh.hvertices(p),[a,b,z],p)
    nh.check_partition(set(emap),cs)
    assert len(cs)==3 and all(len(c)==p**3 for c in cs)
    return tuple(tuple(c) for c in cs)


def subgroup_of(g,p):
    return frozenset(nh.hpowers(g,p))


def is_independent(a,b,p):
    return b not in subgroup_of(a,p)


@lru_cache(maxsize=None)
def local_cycles(p, gens):
    """Actual Hamilton partition in every coset of an order-p^2 subgroup.

    p=3 handles all possible direction sets, including the static 3-class
    certificate.  For other tested primes, only independent pairs and sets
    admitting a perfect pairing are materialized.  The proof uses the general
    order-p^2 Hamilton decomposition theorem instead.
    """
    gens = list(gens)
    assert len(gens)>=2 and all(nh.hcomm(a,b,p)==E for a,b in combinations(gens,2))
    basis = next(((a,b) for a,b in combinations(gens,2) if is_independent(a,b,p)),None)
    assert basis is not None
    a,b = basis
    U = {mul(x,y,p) for x in nh.hpowers(a,p) for y in nh.hpowers(b,p)}
    assert len(U)==p*p and all(x in U for x in gens)
    reps = nh.coset_reps(p,U)
    result = []
    if p == 3 and len(gens) == 3:
        a,b,g = gens
        assert is_independent(a,b,p)
        # Orient the first two directions so their sum is +/-g.
        for aa in (a,inv(a,p)):
            for bb in (b,inv(b,p)):
                if mul(aa,bb,p) in (g,inv(g,p)):
                    break
            else:
                continue
            break
        else:
            raise AssertionError('three directions should form a projective triple')
        pa,pb = nh.hpowers(aa,p),nh.hpowers(bb,p)
        for rep in reps:
            for c in LOCAL3:
                result.append([mul(rep,mul(pa[x],pb[y],p),p) for x,y in c])
    elif p == 3 and len(gens) == 4:
        us = sorted(U)
        for rep in reps:
            for c in nh.walecki_odd(9):
                result.append([mul(rep,us[i],p) for i in c])
    else:
        remaining = list(gens)
        while remaining:
            freqs = Counter(subgroup_of(a,p) for a in remaining)
            ordered = sorted(freqs, key=lambda key: -freqs[key])
            assert len(ordered)>=2, ('finite test needs unmatched local class',p,gens)
            a = next(g for g in remaining if subgroup_of(g,p)==ordered[0])
            remaining.remove(a)
            b = next(g for g in remaining if subgroup_of(g,p)==ordered[1])
            remaining.remove(b)
            result.extend(nh.h_comm_pair(p,a,b,nh.torus_factors(p,False)))
    emap = class_edge_map(nh.hvertices(p),gens,p)
    nh.check_partition(set(emap),result)
    assert all(len(c)==p*p for c in result)
    return tuple(tuple(c) for c in result)


def pair_with_diverse_residual(p, noncentral, central):
    """Maximum noncommuting matching, with a spanning residual if needed."""
    byline = defaultdict(list)
    for a in noncentral:
        byline[nh.hline(a,p)].append(a)
    if not byline:
        return [],[]
    L = max(byline,key=lambda d:len(byline[d]))
    big = byline[L]
    outside = [a for d,vs in byline.items() if d != L for a in vs]
    u = len(big)-len(outside)
    if not central and u>=2:
        a,b = next((a,b) for a,b in combinations(big,2) if is_independent(a,b,p))
        pool = list(big)
        pool.remove(a);pool.remove(b)
        left = [a,b] + pool[:u-2]
        remaining = pool[u-2:]
        assert len(remaining)==len(outside)
        pairs = list(zip(remaining,outside))
    else:
        pairs,left = nh.maximal_direction_pairs(noncentral,p)
    assert all(nh.hcomm(a,b,p)!=E for a,b in pairs)
    assert len(left)==max(len(noncentral)%2,2*len(big)-len(noncentral))
    return pairs,left


def pack(p, gens):
    """Unrestricted integral cycle packing from the mathematical grouping."""
    gens = tuple(sorted(gens)); n=p**3; m=len(gens)
    vertices=nh.hvertices(p)
    emap=class_edge_map(vertices,gens,p)
    if not gens:
        return 0
    central=[g for g in gens if g[:2]==(0,0)]
    noncentral=[g for g in gens if g[:2]!=(0,0)]
    cycles=[]; uncovered=[]
    if m<=p:
        for g in gens:
            cycles.extend(nh.h_single(p,g))
    elif m<=p*p:
        pairs,left=pair_with_diverse_residual(p,noncentral,central)
        if left:
            if len(left)>=2 or central:
                cycles.extend(local_cycles(p,tuple(sorted(left+central))))
            else:
                uncovered.extend(left)
        elif central:
            assert pairs
            a,b=pairs.pop()
            if len(central)==1:
                cycles.extend(triple_cycles(p,a,b,central[0]))
            else:
                cycles.extend(local_cycles(p,tuple(sorted([a,central[0]]))))
                cycles.extend(local_cycles(p,tuple(sorted([b]+central[1:]))))
        for a,b in pairs:
            cycles.extend(pair_cycles(p,a,b))
    else:
        pairs,left=nh.maximal_direction_pairs(noncentral,p)
        assert len(left)<=1 and len(pairs)>=len(central)
        for z in central:
            a,b=pairs.pop()
            cycles.extend(triple_cycles(p,a,b,z))
        for a,b in pairs:
            cycles.extend(pair_cycles(p,a,b))
        uncovered.extend(left)
    assert len(uncovered)<=1
    loads=Counter()
    for c in cycles:
        es=check_cycle(c,vertices,emap,expected_length=len(c))
        check_heavy(c,2*m,threshold=Fraction(1,2))
        loads.update(es)
    uncovered_edges={e for e,i in emap.items() if gens[i] in uncovered}
    assert len(uncovered_edges)==len(uncovered)*n
    assert loads=={e:1 for e in emap if e not in uncovered_edges}
    assert len(uncovered_edges)<=n
    return len(uncovered_edges)


def verify_triples():
    for p in (3,5,7):
        a=(1,0,1);b=(1,1,1)
        for s in range(1,(p-1)//2+1):
            triple_cycles(p,a,b,(0,0,s))
        print(f'triple factors: p={p}, all {(p-1)//2} central inverse '
              'classes checked edge by edge; all cycles Hamiltonian.')


def verify_exhaustive_three():
    p=3;reps=nh.reps_heisenberg(p)
    total=Counter()
    for bits in range(1<<len(reps)):
        gens=[g for i,g in enumerate(reps) if bits>>i&1]
        remainder=pack(p,gens)
        total[(len(gens),remainder)]+=1
    assert sum(total.values())==8192
    print('all 8,192 H_3 Cayley graphs: actual edge-disjoint cycles, '
          'original half-heavy weights, and at most 27 uncovered edges; '
          f'{sum(v for (m,u),v in total.items() if u==0)} have zero '
          'remainder in this construction.')


def verify_quinary_examples():
    p=5;reps=nh.reps_heisenberg(p)
    central=[a for a in reps if a[:2]==(0,0)]
    noncentral=[a for a in reps if a[:2]!=(0,0)]
    rng=Random(184)
    byline=defaultdict(list)
    for a in noncentral:
        byline[nh.hline(a,p)].append(a)
    L0,L1=byline[0],byline[1]
    # Exercise a dominant line, odd balanced noncentral classes, two
    # central classes split between distinct local subgroups, and the
    # dense triple-factor regime.  These are explicit, no exception is
    # swallowed, and no solver is invoked.
    samples=[reps[:5], L0[:6], L0[:4]+L1[:3],
             L0[:2]+L1[:2]+central,
             L0[:6]+L1[:2], reps]
    for m in (26,27,40,61):
        samples.append(rng.sample(reps,m))
    for gens in samples:
        remainder=pack(p,gens)
        assert remainder<=p**3
        print(f'global packing: p=5, m={len(gens)}, original degree '
              f'{2*len(gens)}, uncovered {remainder} <= {p**3}.')


def main():
    verify_triples()
    verify_exhaustive_three()
    verify_quinary_examples()
    print('All integral Heisenberg finite certificates passed; no '
          'universal arbitrary-graph rounding theorem is claimed.')


if __name__ == '__main__':
    main()
