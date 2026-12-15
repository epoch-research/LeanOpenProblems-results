#!/usr/bin/env python3
"""Finite checks for RainbowRounding184Research.md; no infinite claim is proved by testing.

Run from anywhere with: python3 /workspace/leanproject/Submission/RainbowRounding184Verify.py
The only imports outside the standard library are from the companion project verifier.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, exp, expm1, factorial, isqrt, log, log2, sqrt
from random import Random

from BipartitePairingVerify import (check_coloring, edge, exact_partition_cost,
    max_pairings, max_spanning_forest_weight, one_factorization,
    rainbow_cycle_masks)
from Original184Verify import walecki


def cycle_edges(path):
    assert len(path) >= 3 and len(set(path)) == len(path)
    return [edge(path[i], path[(i+1) % len(path)]) for i in range(len(path))]


def rank(k, pairs):
    p = list(range(k))
    def root(v):
        while p[v] != v:
            p[v] = p[p[v]]
            v = p[v]
        return v
    r = 0
    for a, b in pairs:
        x, y = root(a), root(b)
        if x != y:
            p[x] = y
            r += 1
    return r


def test_hypercubes():
    counts = []
    for d in range(2, 11):
        k = 1 << d
        simple = [(x, x ^ (1 << i), i) for x in range(k) for i in range(d)
                  if x < (x ^ (1 << i))]
        check_coloring(k, simple)
        if d <= 3:
            assert not rainbow_cycle_masks(k, simple)
            assert exact_partition_cost(k, simple, 2) == k*d
        used = Counter()
        num_cycles = 0
        for start in range(k):
            if start.bit_count() % 2:
                continue
            x = start
            seen = [x]
            colors = []
            for t in range(2*d):
                i, label = t % d, t // d
                y = x ^ (1 << i)
                used[(edge(x, y), (i, label))] += 1
                colors.append((i, label))
                x = y
                if t < 2*d-1:
                    seen.append(x)
            assert x == start and len(set(seen)) == 2*d
            assert len(set(colors)) == 2*d
            num_cycles += 1
        expected = {(edge(x, x ^ (1 << i)), (i, label))
                    for x in range(k) for i in range(d) if x < (x ^ (1 << i))
                    for label in (0, 1)}
        assert set(used) == expected and set(used.values()) == {1}
        assert num_cycles == k//2 and len(expected) == k*d
        if d == 2:
            doubled = [(x, y, (c, label)) for x, y, c in simple for label in (0, 1)]
            assert exact_partition_cost(k, doubled, 2) == k//2
        counts.append((d, k, num_cycles))
    # A particular Hamilton support cycle of 2Q_3 cannot be made rainbow:
    # it has 8 edges but its lists collectively contain only 6 colors.
    gray = [0, 1, 3, 2, 6, 7, 5, 4]
    coords = [(a ^ b).bit_length()-1 for a, b in
              zip(gray, gray[1:]+gray[:1])]
    assert all((a ^ b).bit_count() == 1 for a, b in
               zip(gray, gray[1:]+gray[:1]))
    assert len({(i, s) for i in coords for s in (0, 1)}) == 6 < len(gray)
    return counts


def test_forest_exact():
    count = 0
    for k in range(2, 6):
        for ws in product(range(4), repeat=k-1):
            # The same color can be used on path edges of the same parity.
            h = [(i, i+1, (i % 2, j)) for i, w in enumerate(ws) for j in range(w)]
            check_coloring(k, h)
            val = exact_partition_cost(k, h, 2)
            expect = sum(w//2 + 2*(w % 2) for w in ws)
            assert val == expect, (k, ws, val, expect)
            assert max_spanning_forest_weight(k, list(zip(range(k-1), range(1,k))), ws) == sum(ws)
            count += 1
    return count


def test_dense_digon_barrier():
    cases = []
    for k in (3, 5, 7, 9, 11, 13):
        ham = walecki(k)
        seen = Counter(e for c in ham for e in cycle_edges(c))
        assert set(seen) == set(combinations(range(k), 2))
        assert set(seen.values()) == {1} and len(ham) == (k-1)//2
        for M in (1, 2, 3):
            # 2M uniquely colored copies of every edge, Hamilton cycles per layer.
            copies = Counter((e, layer) for layer in range(2*M)
                             for c in ham for e in cycle_edges(c))
            assert len(copies) == 2*M*comb(k, 2) and set(copies.values()) == {1}
            c = 2*M*len(ham)
            T = 2*M*(k-1)
            assert c == T//2 == M*(k-1)
            assert M*comb(k, 2)*2 == k*c  # digons-only / optimum = k/2
            if k == 3 and M == 1:
                h = [(a, b, (a, b, j)) for a, b in combinations(range(k), 2)
                     for j in range(2*M)]
                assert exact_partition_cost(k, h, 2) == c
            cases.append((k, M, c, M*comb(k, 2)))
    return cases


def hadamard(t):
    a = [[1]]
    while len(a) < t:
        a = [row+row for row in a] + [row+[-z for z in row] for row in a]
    assert len(a) == t
    return a


def test_hadamard_barrier():
    results = []
    for t in (4, 8, 16):
        h = hadamard(t)
        A = [[(1+v)//2 for v in row] for row in h]
        assert all(sum(row) % 2 == 0 for row in A)
        # Chain of diamonds: v_i=i, detour vertex u_i=t+1+i.
        cycles = []
        for j in range(t):
            path = [0]
            for i in range(t):
                if not A[i][j]:
                    path.append(t+1+i)
                path.append(i+1)
            es = cycle_edges(path)  # closing edge is the shortcut 0--t
            assert edge(0, t) in es and len(es) == len(path)
            cycles.append(es)
        demand2 = Counter(e for cs in cycles for e in cs)
        assert all(v % 2 == 0 for v in demand2.values())
        assert demand2[edge(0,t)] == t  # shortcut certifies LP optimum t/2
        best = None
        for mask in range(1 << t):
            z = [1 if mask >> j & 1 else -1 for j in range(t)]
            az = [sum(row[j]*z[j] for j in range(t)) for row in A]
            norm2 = sum(v*v for v in az)
            assert 4*norm2 == t*(t-1+(sum(z)+z[0])**2)
            maxerror2 = max(abs(v) for v in az)  # twice coordinate error
            assert 4*maxerror2*maxerror2 >= t-1
            best = maxerror2 if best is None else min(best, maxerror2)
        results.append((t, 2*t+1, Fraction(best, 2), sqrt(t-1)/4))
    return results


def round_distribution(x):
    """Exact outcome distribution of the dependent pair-rounding procedure."""
    frac = [i for i, v in enumerate(x) if 0 < v < 1]
    if not frac:
        return {tuple(int(v) for v in x): Fraction(1)}
    if len(frac) == 1:
        i = frac[0]
        ans = defaultdict(Fraction)
        for bit, p in ((0, 1-x[i]), (1, x[i])):
            y = list(x)
            y[i] = Fraction(bit)
            for z, q in round_distribution(tuple(y)).items():
                ans[z] += p*q
        return dict(ans)
    i, j = frac[:2]
    a, b = min(1-x[i], x[j]), min(x[i], 1-x[j])
    ans = defaultdict(Fraction)
    for di, p in ((a, b/(a+b)), (-b, a/(a+b))):
        y = list(x)
        y[i] += di
        y[j] -= di
        for z, q in round_distribution(tuple(y)).items():
            ans[z] += p*q
    return dict(ans)


def test_dependent_rounding():
    grid = tuple(map(Fraction, (0, Fraction(1,3), Fraction(1,2), Fraction(2,3), 1)))
    vectors = [x for n in range(1, 5) for x in product(grid, repeat=n)]
    rng = Random(31)
    vectors += [tuple(rng.choice(grid) for _ in range(6)) for _ in range(200)]
    for x in vectors:
        dist = round_distribution(x)
        assert sum(dist.values(), Fraction()) == 1
        s = sum(x, Fraction())
        permitted = {s.numerator//s.denominator, -(-s.numerator//s.denominator)}
        assert all(sum(z) in permitted for z in dist)
        for i in range(len(x)):
            assert sum((p*z[i] for z, p in dist.items()), Fraction()) == x[i]
        for mask in range(1 << len(x)):
            inds = [i for i in range(len(x)) if mask >> i & 1]
            for complement in (False, True):
                lhs = sum((p * prod01((1-z[i] if complement else z[i]) for i in inds)
                           for z, p in dist.items()), Fraction())
                rhs = prod01((1-x[i] if complement else x[i]) for i in inds)
                assert lhs <= rhs, (x, inds, complement, lhs, rhs)
    return len(vectors)


def prod01(xs):
    z = 1
    for x in xs:
        z *= x
    return z


def eta(w, L):
    z = 100*(w+100*L)*L
    r = isqrt(z)
    return r + (r*r != z) + 10*L


def test_comonotone_forests():
    for L in range(2, 12):
        for w in range(10000):
            assert 0 <= eta(w+1, L)-eta(w, L) <= 1
    k = 4
    pairs = list(combinations(range(k), 2))
    count = 0
    for ws in product((0, 100, 300, 400, 800), repeat=len(pairs)):
        tw = max_spanning_forest_weight(k, pairs, ws)
        for p in (1, 5, 40):
            rr = [min(w, p+eta(w, 2)) for w in ws]
            vv = [w-r for w, r in zip(ws, rr)]
            assert tw == (max_spanning_forest_weight(k, pairs, rr) +
                          max_spanning_forest_weight(k, pairs, vv)), (ws, p)
            count += 1
    for ws in product(range(4), repeat=len(pairs)):
        tw = max_spanning_forest_weight(k, pairs, ws)
        threshold_ranks = sum(rank(k, [e for e,w in zip(pairs,ws) if w >= j])
                              for j in range(1, max(ws)+1))
        assert tw == threshold_ranks
    return count


def test_logmax_boundary():
    """Check the exact deterministic boundary inequality, not the huge-degree theorem."""
    graph_count = triple_count = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        L = log2(n)
        for mask in range(1, 1 << len(pairs)):
            es = [e for i,e in enumerate(pairs) if mask >> i & 1]
            d = 2*len(es)/n
            logmax = True
            for subset in range(1, 1 << n):
                size = subset.bit_count()
                if size < 2:
                    continue
                ee = sum(bool(subset >> a & 1) and bool(subset >> b & 1) for a,b in es)
                if (2*ee/size)/log2(size) > d/L+1e-10:
                    logmax = False
                    break
            if not logmax:
                continue
            graph_count += 1
            for B in range(1, 1 << n):
                b = B.bit_count()
                if b > n//2:
                    continue
                complement = ((1 << n)-1) ^ B
                S = complement
                while True:
                    s = S.bit_count()
                    T = complement ^ S
                    eBT = sum(((B >> a & 1) and (T >> z & 1)) or
                              ((B >> z & 1) and (T >> a & 1)) for a,z in es)
                    def ulogu(x):
                        return x*log2(x) if x else 0
                    rhs = d/(2*L)*(n*L-ulogu(n-b)-ulogu(b+s))
                    assert eBT+1e-8 >= rhs, (n, es, B, S, eBT, rhs)
                    triple_count += 1
                    if not S:
                        break
                    S = (S-1) & complement
    return graph_count, triple_count



def test_connector_constants():
    """Check the explicit parameter inequalities for representative real L."""
    C = 10**12
    for step in range(600, 100001, 17):
        L = step/100
        R = ceil(4096*(L+3)*log(2*L))
        q = -expm1(-log(2)/R)
        D = ceil(2*log(200*R)/q)
        d = C*L*L*log(2*L)**3
        assert R <= 8192*L*log(2*L)
        assert 1/(3*R) <= q <= 1/R
        assert D <= 3*log(200*R)/q
        assert log(200*R) <= 10*log(2*L)
        assert d/(512*L)+2*R+1 <= d/(64*L)
        assert q*d/D >= Fraction(1,16)
        assert q*d/(32*L) >= log(100*R)
        assert 2*exp(-q*D) <= 1/(100*R)
        assert R >= 512*L+512*(L+3)*log(L)+2
    return len(range(600,100001,17))


def test_bounded_color_stage():
    """Execute the Hall scheduling stage for proper K4 multigraphs (p=2)."""
    k, p, L = 4, 2, 3
    factors = one_factorization(k)
    factor = {edge(a,b): i for i,F in enumerate(factors) for a,b in F}
    pairs = list(combinations(range(k),2))
    cycles = [cycle_edges(path) for path in
              ([0,1,2,3], [0,1,3,2], [0,2,1,3])]
    results = []
    for w in (700,800,1000,1300):
        reserved = min(w,p+eta(w,L))
        v = w-reserved
        assert v > 0
        # 3 Hamilton cycles, each with LP weight v/2; deterministic rounded
        # outcome from the exact dependent-rounding distribution.
        x = Fraction(v,2)
        fl = x.numerator//x.denominator
        frac = x-fl
        dist = round_distribution((frac,frac,frac))
        z = next(iter(dist))
        amounts = [fl+b for b in z]
        assert sum(amounts) <= ceil(3*x) <= 3*v
        demand = {e: sum(amounts[i] for i,C in enumerate(cycles) if e in C)
                  for e in pairs}
        assert all(abs(demand[e]-v) <= eta(w,L) for e in pairs)
        assert all(w-demand[e] >= p for e in pairs)
        pools = {e: {(factor[e],j) for j in range(w)} for e in pairs}
        used = set()
        for i,C in enumerate(cycles):
            for _ in range(amounts[i]):
                assert all(len(pools[e]) >= p for e in C)
                match = {}
                def augment(e,seen):
                    for c in pools[e]:
                        if c in seen:
                            continue
                        seen.add(c)
                        if c not in match or augment(match[c],seen):
                            match[c] = e
                            return True
                    return False
                assert all(augment(e,set()) for e in C)
                assert len(match) == 4 and len(set(match.values())) == 4
                for color,e in match.items():
                    assert (e,color) not in used
                    used.add((e,color))
                    pools[e].remove(color)
        assert all(len(pools[e]) == w-demand[e] for e in pairs)
        th = max_spanning_forest_weight(k,pairs,[len(pools[e]) for e in pairs])
        tw, tv, tr = 3*w, 3*v, 3*reserved
        assert tw == tv+tr
        assert sum(amounts) <= 2*(tw-th)+2*3*eta(w,L)
        assert th <= k*(p+240*L)+20*sqrt(k*L*tw)
        results.append((w,v,sum(amounts),th))
    return results

def finite_q(D):
    return Fraction(1) + sum((Fraction(2**(j-1), factorial(j))
                              for j in range(1, D//2+1)), Fraction())


def test_conditional_moments():
    max_moment = Fraction()
    argmax = None
    checks = 0
    for k in range(3, 9):
        for clen in range(3, k+1):
            C = set(cycle_edges(list(range(clen))))
            for mask in range(1 << k):
                N = [i for i in range(k) if mask >> i & 1]
                if len(N) < 2:
                    continue
                counts, weighted = Counter(), Counter()
                for M in max_pairings(N):
                    E = {edge(a,b) for a,b in M}
                    z = 2**len(E & C)
                    for e in E:
                        counts[e] += 1
                        weighted[e] += z
                D = len(N)+(len(N) % 2)
                for e, num in weighted.items():
                    val = Fraction(num, counts[e])
                    assert val <= 4*finite_q(D-2), (k, clen, N, e, val)
                    if val > max_moment:
                        max_moment, argmax = val, (k, clen, N, e)
                    checks += 1
    return checks, max_moment, argmax


def test_expected_forests():
    rng = Random(184)
    trials = 0
    for k in range(2, 8):
        pairs = list(combinations(range(k), 2))
        for _ in range(200):
            neighborhoods = [tuple(i for i in range(k) if rng.randrange(2))
                             for b in range(rng.randrange(1, 30))]
            mu = []
            for a, z in pairs:
                v = Fraction()
                for N in neighborhoods:
                    d = len(N)
                    if d >= 2 and a in N and z in N:
                        v += Fraction(1, d-1 if d % 2 == 0 else d)
                mu.append(v)
            tmu = max_spanning_forest_weight(k, pairs, mu)
            assert tmu <= len(neighborhoods), (k, neighborhoods, tmu)
            trials += 1
    return trials


def test_lll_realization():
    rng = Random(777)
    k, W = 6, 192
    factors = one_factorization(k)
    factor = {edge(a,b): i for i,F in enumerate(factors) for a,b in F}
    pairs = list(combinations(range(k),2))
    pools = {e: [(factor[e], t) for t in range(W)] +
                [('private', e, t) for t in range((3*e[0]+e[1]) % 5)]
             for e in pairs}
    assert min(map(len, pools.values())) == 64*3
    # All original color classes are matchings.
    H = [(a,b,c) for (a,b), pool in pools.items() for c in pool]
    check_coloring(k,H)
    paths = []
    for _ in range(85):
        p = list(range(k))
        rng.shuffle(p)
        paths.append(p)
    cycles = [cycle_edges(p) for p in paths]
    incidences = defaultdict(list)
    for i, C in enumerate(cycles):
        for e in C:
            incidences[e].append(i)
    assert all(len(incidences[e]) <= len(pools[e]) for e in pairs)
    r = max(Counter(c for e in C for c in pools[e]).most_common(1)[0][1]
            for C in cycles)
    assert r <= 3 and min(map(len,pools.values())) >= 64*r
    poolsets = {e: set(pools[e]) for e in pairs}
    bad = []
    index = defaultdict(list)
    for i,C in enumerate(cycles):
        for e,f in combinations(C,2):
            for c in poolsets[e] & poolsets[f]:
                a = len(bad)
                bad.append((i,e,f,c))
                for key in (('d',e,i), ('r',e,c), ('d',f,i), ('r',f,c)):
                    index[key].append(a)
    max_sum = Fraction()
    for a in rng.sample(range(len(bad)), min(500,len(bad))):
        i,e,f,c = bad[a]
        neigh = set()
        for key in (('d',e,i), ('r',e,c), ('d',f,i), ('r',f,c)):
            neigh.update(index[key])
        p_sum = sum((Fraction(1,len(pools[bad[j][1]])*len(pools[bad[j][2]]))
                     for j in neigh), Fraction())
        assert p_sum <= Fraction(4*r, W), (bad[a], p_sum)
        assert 2*p_sum <= Fraction(1,8)
        max_sum = max(max_sum,p_sum)
    # Independently sample the injections and actually realize all cycles.
    for attempt in range(1, 2001):
        colors = [dict() for _ in cycles]
        for e, ids in incidences.items():
            for i,c in zip(ids,rng.sample(pools[e],len(ids))):
                colors[i][e] = c
        if all(len(set(colors[i].values())) == len(C) for i,C in enumerate(cycles)):
            break
    else:
        raise AssertionError('finite realization search failed')
    for e, ids in incidences.items():
        assert len({colors[i][e] for i in ids}) == len(ids)
    # Why the lower bound on available copies is needed: a cube cycle.
    cube = [0,1,3,7,6,4]  # coordinate sequence 0,1,2,0,1,2
    coords = [(a ^ b).bit_length()-1 for a,b in zip(cube,cube[1:]+cube[:1])]
    assert coords == [0,1,2,0,1,2] and len(set(coords)) < len(coords)
    return len(bad), r, max_sum, attempt


def test_bipartite_pipeline():
    """A nonvacuous fixed-LP/random-pairing/LLL-mechanism sanity test.

    Here K_4 cycles force r=2 deterministically, so we may set W=128 directly.
    This is only one structured input, not a proof of the general theorem.
    """
    k, n, L, W = 4, 120000, 3, 128
    paths = [[0,1,2,3], [0,1,3,2], [0,2,1,3]]
    cycles = [cycle_edges(path) for path in paths]
    pairs = list(combinations(range(k),2))
    assert all(sum(e in C for C in cycles) == 2 for e in pairs)
    mu = Fraction(n,3)
    delta = Fraction(1,2)
    cutoff = float((1-delta)*mu)-40*(sqrt(float(mu)*L)+L)-W
    v = 2*(max(0,int(cutoff))//2)
    assert v > 0 and Fraction(3*v,2) <= 3*v <= n
    slots = [i for i in range(3) for _ in range(v//2)]
    per_e = {e: [j for j,i in enumerate(slots) if e in cycles[i]] for e in pairs}
    assert all(len(ids)==v for ids in per_e.values())
    factor = [tuple(edge(a,b) for a,b in F) for F in one_factorization(k)]
    trials = []
    for seed in (101, 202, 303):
        rng = Random(seed)
        pools = {e: [] for e in pairs}
        pairing = bytearray(n)
        for b in range(n):
            pairing[b] = rng.randrange(3)
            for e in factor[pairing[b]]:
                pools[e].append(b)
        assert all(len(set(pool)) == len(pool) for pool in pools.values())
        for e in pairs:
            assert abs(len(pools[e])-float(mu)) <= 10*(sqrt(float(mu)*L)+L)
            assert len(pools[e])-v >= W
        for attempt in range(1, 101):
            assigned = [dict() for _ in slots]
            for e, ids in per_e.items():
                for j,c in zip(ids,rng.sample(pools[e],len(ids))):
                    assigned[j][e] = c
            if all(len(set(assigned[j].values())) == 4 for j in range(len(slots))):
                break
        else:
            raise AssertionError('finite K_4 schedule search failed')
        seen, seen_original = set(), set()
        for j,i in enumerate(slots):
            assert set(assigned[j]) == set(cycles[i])
            assert len(set(assigned[j].values())) == 4
            # The lift alternates four distinct A vertices with four distinct
            # B colors; verify the actual original bipartite edge partition.
            lifted = []
            for a,e in zip(paths[i],cycles[i]):
                lifted.extend((('A',a), ('B',assigned[j][e])))
            assert len(set(lifted)) == 8
            for e,c in assigned[j].items():
                assert (e,c) not in seen and e in factor[pairing[c]]
                seen.add((e,c))
                for a in e:
                    assert (a,c) not in seen_original
                    seen_original.add((a,c))
        assert len(seen) == 6*v and len(seen_original) == 12*v
        h = [len(pools[e])-v for e in pairs]
        tres = max_spanning_forest_weight(k,pairs,h)
        bound = float(delta*n) + 60*sqrt((k-1)*n*L) + (k-1)*(60*L+W+2)
        assert tres <= bound
        trials.append((seed,v,len(slots),attempt,tres))
    return trials


def theta_graph(L):
    paths = []
    v = 2
    for _ in range(3):
        path = [0] + list(range(v,v+L-1)) + [1]
        v += L-1
        paths.append([edge(a,b) for a,b in zip(path,path[1:])])
    return v, paths


def test_theta_replication():
    results = []
    for L in range(2, 7):
        k, paths = theta_graph(L)
        for q in (1,2,3):
            used = Counter()
            for i,j in ((0,1),(1,2),(2,0)):
                for t in range(q):
                    # Give each occurrence of a path one of its two blocks.
                    for a in (i,j):
                        other = j if a == i else i
                        incident = sorted(x for x in range(3) if x != a)
                        block = incident.index(other)
                        for e in paths[a]:
                            used[(e,block*q+t)] += 1
            assert len(used) == 6*q*L and set(used.values()) == {1}
            assert 3*q == len(used)//(2*L)
            if L == 2 and q == 1:
                H = [(a,b,(a,b,t)) for P in paths for a,b in P for t in range(2*q)]
                assert exact_partition_cost(k,H,2) == 3*q
                simple = [(a,b,(a,b)) for P in paths for a,b in P]
                assert exact_partition_cost(k,simple,1) == L+1
            results.append((L,q,3*q))
    return results


def main():
    tests = [
        ('hypercube and doubled-hypercube constructions', test_hypercubes),
        ('exact forest-support costs', test_forest_exact),
        ('dense-support digon barrier', test_dense_digon_barrier),
        ('Hadamard prescribed-optimum discrepancy barrier', test_hadamard_barrier),
        ('exact dependent-rounding distributions', test_dependent_rounding),
        ('comonotone forest and threshold-rank identities', test_comonotone_forests),
        ('log-maximal deterministic boundary inequality', test_logmax_boundary),
        ('connector parameter inequalities', test_connector_constants),
        ('bounded-color Hall scheduling stages', test_bounded_color_stage),
        ('conditional random-matching exponential moments', test_conditional_moments),
        ('expected random-pairing forest weights', test_expected_forests),
        ('permutation-LLL neighborhood and realization', test_lll_realization),
        ('fixed-LP / random-pairing bipartite pipeline', test_bipartite_pipeline),
        ('theta-graph replication barrier', test_theta_replication),
    ]
    for name, fn in tests:
        out = fn()
        print(name + ': OK', out, flush=True)
    print('All finite checks passed. They do not replace the proofs.')


if __name__ == '__main__':
    main()
