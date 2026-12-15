#!/usr/bin/env python3
"""Exact finite falsification checks for the Heisenberg fractional theorem.

Constructs the literal Hamilton cycles in each part of the proof, verifies
all original-degree weights, and checks rational edge loads independently of
an optimizer.  Averaged distributions enumerate actual translated cycles;
finite computations do not constitute a proof for arbitrary primes.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm

import Nonabelian184ResearchVerify as nh

E = (0, 0, 0)
X = (1, 0, 0)
Y = (0, 1, 0)
Z = (0, 0, 1)


def mul(a, b, p):
    return nh.hmul(a, b, p)


def inv(a, p):
    return nh.hinv(a, p)


def conj(a, b, p):
    return mul(mul(b, a, p), inv(b, p), p)


def translate(c, g, p):
    return [mul(g, v, p) for v in c]


def class_edge_map(vertices, gens, p):
    vertices = set(vertices)
    result = {}
    for i, s in enumerate(gens):
        assert s != E and inv(s, p) != s
        es = {nh.edge(v, mul(v, s, p)) for v in vertices}
        assert len(es) == len(vertices)
        assert all(u in vertices and v in vertices for u, v in es)
        assert not (es & result.keys()), ('duplicate inverse generator class', i)
        result.update({e: i for e in es})
    return result


def check_cycle(c, vertices, edge_map, expected_length=None):
    length = len(vertices) if expected_length is None else expected_length
    assert len(c) == length and len(set(c)) == length and set(c) <= set(vertices)
    edges = nh.cycle_edges(c)
    assert all(e in edge_map for e in edges)
    return edges


def check_heavy(c, degree, threshold=Fraction(1)):
    assert degree > 0 and Fraction(len(c), degree) >= threshold


def translated_distribution(p, gens, cycles_and_probs):
    """Translation-average a probability distribution, checking every cycle."""
    vertices = nh.hvertices(p)
    emap = class_edge_map(vertices, gens, p)
    assert sum(q for _, q in cycles_and_probs) == 1
    denom = lcm(*(q.denominator for _, q in cycles_and_probs))
    counts = Counter()
    for c, q in cycles_and_probs:
        assert q > 0 and (q * denom).denominator == 1
        mult = int(q * denom)
        for g in vertices:
            translated = translate(c, g, p)
            es = check_cycle(translated, vertices, emap)
            check_heavy(translated, 2 * len(gens))
            if mult == 1:
                counts.update(es)
            else:
                for e in es:
                    counts[e] += mult
    loads = {e: Fraction(counts[e], denom * len(vertices)) for e in emap}
    return emap, loads


def assert_class_loads(emap, loads, target):
    assert set(loads) == set(emap)
    for e, i in emap.items():
        assert loads[e] == target[i], (e, i, loads[e], target[i])


def add_loads(target, loads, scalar):
    if scalar:
        assert scalar > 0
        for e, q in loads.items():
            target[e] += scalar * q


def central_standard_cycle(p, s):
    """A Hamilton cycle rich in Z^s, plus quotient X and Y steps."""
    assert 1 <= s < p
    base = nh.torus_factors(p, False)[0]
    assert base[0] == (0, 0) and len(base) == p*p
    axes = []
    for (x, y), (xx, yy) in zip(base, base[1:] + base[:1]):
        dx, dy = (xx - x) % p, (yy - y) % p
        assert ((dx in (1, p-1) and dy == 0) or
                (dy in (1, p-1) and dx == 0))
        axes.append((dx, dy, 0))
    cur = E
    for axis in axes:
        cur = mul(cur, axis, p)
    assert cur[:2] == (0, 0)
    voltage = cur[2]
    k = next(k for k in range(p) if (voltage + s * (p*p - 2*k)) % p == 0)
    signs = [-1] * k + [1] * (p*p - k)
    assert (voltage + s * sum(signs)) % p == 0
    out, cur = [], E
    for axis, sign in zip(axes, signs):
        central_step = (0, 0, (-sign*s) % p)
        for j in range(p):
            out.append(cur)
            if j < p-1:
                cur = mul(cur, central_step, p)
        cur = mul(cur, axis, p)
    assert cur == E and len(out) == len(set(out)) == p**3
    emap = class_edge_map(nh.hvertices(p), [X, Y, (0, 0, s)], p)
    ce = check_cycle(out, nh.hvertices(p), emap)
    counts = Counter(emap[e] for e in ce)
    assert counts[2] == (p-1)*p*p and counts[0] + counts[1] == p*p
    return out


def central_distribution(p, a, b, z):
    """Return exact edge loads for the central-rich Hamilton distribution."""
    comm = nh.hcomm(a, b, p)
    powers = nh.hpowers(comm, p)
    assert z in powers[1:]
    s = powers.index(z)
    c = central_standard_cycle(p, s)
    swapped = nh.h_noncomm_pair(p, Y, X, [c])[0]
    actual = nh.h_noncomm_pair(p, a, b, [c, swapped])
    emap, loads = translated_distribution(
        p, [a, b, z], [(actual[0], Fraction(1, 2)),
                       (actual[1], Fraction(1, 2))])
    assert_class_loads(emap, loads, [Fraction(1, 2*p),
                                    Fraction(1, 2*p),
                                    Fraction(p-1, p)])
    return loads


def pair_partition(p, a, b):
    std = nh.heisenberg_hamilton(p)
    cs = nh.h_noncomm_pair(p, a, b, std)
    vertices = nh.hvertices(p)
    emap = class_edge_map(vertices, [a, b], p)
    counts = Counter()
    for c in cs:
        counts.update(check_cycle(c, vertices, emap))
        check_heavy(c, 4)
    assert counts == {e: 1 for e in emap}
    return {e: Fraction(1) for e in emap}


def subgroup_u2(p):
    return {mul(x, z, p) for x in nh.hpowers(X, p) for z in nh.hpowers(Z, p)}


def local_hamilton_partition(p, inner, pairs):
    """Exact U=<X,Z> partition from independent generator pairs.

    pairs contains (i,j,q); q copies of the two-cycle torus partition.
    This is only used for finite tests; the proof uses the general
    elementary-abelian fractional Hamilton theorem.
    """
    u = subgroup_u2(p)
    emap = class_edge_map(u, inner, p)
    weighted = []
    base = nh.torus_factors(p, False)
    for i, j, q in pairs:
        assert 0 <= i < len(inner) and 0 <= j < len(inner) and i != j and q > 0
        pi, pj = nh.hpowers(inner[i], p), nh.hpowers(inner[j], p)
        assert nh.hcomm(inner[i], inner[j], p) == E
        assert len({mul(a, b, p) for a in pi for b in pj}) == p*p
        for c in base:
            actual = [mul(pi[x], pj[y], p) for x, y in c]
            check_cycle(actual, u, emap)
            weighted.append((actual, q))
    counts = Counter()
    for c, q in weighted:
        for e in nh.cycle_edges(c):
            counts[e] += q
    assert counts == {e: 1 for e in emap}
    assert sum(q for _, q in weighted) == len(inner)
    return u, weighted


def low_u2_distribution(p, inner, b, pairs):
    """Low-b Hamilton distribution by p layers and a random deleted edge."""
    u, local = local_hamilton_partition(p, inner, pairs)
    n, t = p**3, len(inner)
    vertices = nh.hvertices(p)
    emap = class_edge_map(vertices, inner + [b], p)
    assert len(u) == p*p and b not in u
    bpowers = nh.hpowers(b, p)
    for g in bpowers:
        assert {conj(x, g, p) for x in u} == u  # normality
    qden = lcm(*(q.denominator for _, q in local))
    counts = Counter()
    shape_count = 0
    for c, q in local:
        mult = int(q*qden)
        assert Fraction(mult, qden) == q
        for i in range(p*p):
            u0, u1 = c[i], c[(i+1) % (p*p)]
            diff = mul(inv(u0, p), u1, p)
            for g in inner:
                if diff == g:
                    start, step = i, -1
                    break
                if diff == inv(g, p):
                    start, step = (i+1) % (p*p), 1
                    break
            else:
                raise AssertionError('local edge has no generator class')
            path = [c[(start + step*k) % (p*p)] for k in range(p*p)]
            assert path[-1] == mul(path[0], g, p)
            prefix, out = E, []
            for bj in bpowers:
                relative = inv(conj(path[0], bj, p), p)
                for x in path:
                    pos = mul(mul(prefix, mul(relative, conj(x, bj, p), p), p), bj, p)
                    out.append(pos)
                prefix = mul(prefix, conj(g, bj, p), p)
            assert prefix == E and len(out) == len(set(out)) == n
            shape_count += 1
            for x0 in u:
                cycle = translate(out, x0, p)
                es = check_cycle(cycle, vertices, emap)
                check_heavy(cycle, 2*(t+1))
                if mult == 1:
                    counts.update(es)
                else:
                    for e in es:
                        counts[e] += mult
    denom = qden * t * p**4
    loads = {e: Fraction(counts[e], denom) for e in emap}
    v = Fraction(1, p*p)
    h = (1-v) / t
    assert_class_loads(emap, loads, [h]*t + [v])
    print(f'index-p subgroup: p={p}, t={t}, {shape_count*p*p} literal '
          f'Hamilton cycles, inner load {h}, b load {v}.')
    return loads


def verify_u2(p, inner, b, pairs, r):
    t, z = len(inner), len(inner)-r
    # Every constructed cycle has p^3 vertices and this *original* degree.
    assert Fraction(p**3, 2*(t+1)) > 1
    assert all(x[:2] != (0, 0) for x in inner[:r])
    assert all(x[:2] == (0, 0) for x in inner[r:])
    assert all(nh.hcomm(a, b, p) != E for a in inner[:r])
    low = low_u2_distribution(p, inner, b, pairs)
    v, h = Fraction(1, p*p), Fraction(p*p-1, p*p*t)
    q = Fraction(1, 2*(p-1))
    Q = z*q
    lam = Fraction(r-1, 1) / (r*h-v)
    A = 1-lam*h
    d = A * (1-Q/r)
    assert h >= 2*v and 0 <= Q <= Fraction(1, 4)
    assert lam >= 0 and A >= 0 and d >= 0
    combined = Counter()
    add_loads(combined, low, lam)
    for zgen in inner[r:]:
        for a in inner[:r]:
            rich = central_distribution(p, a, b, zgen)
            add_loads(combined, rich, A * Fraction(p, p-1) / r)
    for a in inner[:r]:
        add_loads(combined, pair_partition(p, a, b), d)
    emap = class_edge_map(nh.hvertices(p), inner + [b], p)
    assert combined == {e: Fraction(1) for e in emap}
    print(f'index-p subgroup: p={p}, r={r}, z={z}, lambda={lam}, '
          f'central residual={A}, pair coefficient={d}; exact load 1.')


def cyclic_walk_cycle(p, u):
    """Low-Y Hamilton cycle using X and X^u, with a nonzero period voltage."""
    assert 3 <= u <= p-2 and u % 2 == 1
    k = (u-1)//2
    base = [u] + [1]*(p-u) + [x for _ in range(k) for x in (1, -1)]
    assert len(base) == p and sum(base) % p == 0
    exits, x = [], 0
    for delta in base:
        x = (x+delta) % p
        exits.append(x)
    assert sum(exits) % p == (-(u-1)**2 * pow(2, -1, p)) % p
    idx = 1 + (p-u)
    assert base[idx:idx+2] == [1, -1]
    choices = []
    for d in (u, -u):
        walk = base.copy()
        walk[idx:idx+2] = [d, -d]
        x, vals = 0, []
        for delta in walk:
            x = (x+delta) % p
            vals.append(x)
        assert x == 0
        choices.append((walk, sum(vals) % p))
    assert (choices[0][1]-choices[1][1]) % p == 2*u % p != 0
    walk, sigma = next(item for item in choices if item[1])
    assert Counter(min(d % p, -d % p) for d in walk) == {
        1: p-3, min(u, p-u): 3}
    out, cur = [], E
    fibers = []
    for j in range(p*p):
        fibers.append(cur[1:])
        delta = walk[j % p]
        step = ((-delta) % p, 0, 0)
        for k in range(p):
            out.append(cur)
            if k < p-1:
                cur = mul(cur, step, p)
        cur = mul(cur, Y, p)
    assert cur == E and len(set(fibers)) == p*p
    assert len(out) == len(set(out)) == p**3
    emap = class_edge_map(nh.hvertices(p), [X, (u,0,0), Y], p)
    counts = Counter(emap[e] for e in check_cycle(out, nh.hvertices(p), emap))
    assert counts == {0: p*(p-3)*(p-1), 1: 3*p*(p-1), 2: p*p}
    return out


def low_u1_distribution(p, inner, b):
    r = len(inner)
    assert r >= 2
    vertices = nh.hvertices(p)
    emap = class_edge_map(vertices, inner + [b], p)
    raw = []
    for i in range(r):
        powers = nh.hpowers(inner[i], p)
        for j in range(r):
            if i == j:
                continue
            assert inner[j] in powers[1:]
            s = powers.index(inner[j])
            assert s not in (1, p-1)
            u = s if s % 2 else p-s
            assert 3 <= u <= p-2 and u % 2
            std = cyclic_walk_cycle(p, u)
            c = nh.h_noncomm_pair(p, inner[i], b, [std])[0]
            raw.append((c, Fraction(1, r*(r-1))))
    gotmap, loads = translated_distribution(p, inner + [b], raw)
    assert gotmap == emap
    v, h = Fraction(1, p), Fraction(p-1, p*r)
    assert_class_loads(emap, loads, [h]*r + [v])
    print(f'cyclic subgroup: p={p}, r={r}, {len(raw)*p**3} literal '
          f'Hamilton cycles, inner load {h}, b load {v}.')
    return loads


def verify_u1(p, inner, b):
    r = len(inner)
    assert Fraction(p**3, 2*(r+1)) > 1  # original graph degree
    low = low_u1_distribution(p, inner, b)
    v, h = Fraction(1,p), Fraction(p-1,p*r)
    lam = Fraction(r-1, 1)/(1-2*v)
    d = 1-lam*h
    assert h >= v and lam >= 0 and d >= 0
    combined = Counter()
    add_loads(combined, low, lam)
    for a in inner:
        add_loads(combined, pair_partition(p, a, b), d)
    emap = class_edge_map(nh.hvertices(p), inner + [b], p)
    assert combined == {e: Fraction(1) for e in emap}
    print(f'cyclic subgroup: p={p}, r={r}, lambda={lam}, '
          f'pair coefficient={d}; exact load 1.')


def verify_deletion(p):
    xy = mul(X,Y,p)
    gens = [X,Y,xy]
    emap = class_edge_map(nh.hvertices(p), gens, p)
    loads = Counter()
    for i in range(3):
        rem = [g for j,g in enumerate(gens) if j != i]
        add_loads(loads, pair_partition(p, *rem), Fraction(1,2))
    assert loads == {e: Fraction(1) for e in emap}
    print(f'deletion average: p={p}, all three 2-generator deletions '
          'are connected; exact load 1.')


def verify_one_noncentral(p):
    # r=1 in the index-p case has lambda=0, even with many central classes.
    a, b = (1,0,1), (1,1,1)
    central = [(0,0,s) for s in range(1,(p-1)//2+1)]
    gens = [a] + central + [b]
    q = Fraction(1,2*(p-1))
    Q = len(central)*q
    loads = Counter()
    for z in central:
        add_loads(loads, central_distribution(p,a,b,z), Fraction(p,p-1))
    add_loads(loads, pair_partition(p,a,b), 1-Q)
    emap = class_edge_map(nh.hvertices(p), gens, p)
    assert loads == {e: Fraction(1) for e in emap}
    assert Fraction(p**3,2*len(gens)) > 1
    print(f'index-p subgroup: p={p}, r=1, z={len(central)}, lambda=0; '
          'exact load 1 on every edge.')


def verify_all_walk_shapes():
    for p in (5,7,11,13,17,19):
        for u in range(3,p-1,2):
            cyclic_walk_cycle(p,u)
    print('cyclic-fiber voltage: every odd representative u for '
          'p=5,7,11,13,17,19 produces an actual Hamilton cycle.')


def verify_disconnected(p):
    xz = mul(X,Z,p)
    inner = [X,xz,Z]
    pairs = [(0,1,Fraction(1,2)), (0,2,Fraction(1,2)),
             (1,2,Fraction(1,2))]
    u, local = local_hamilton_partition(p, inner, pairs)
    vertices = nh.hvertices(p)
    emap = class_edge_map(vertices, inner, p)
    loads = Counter()
    for g in nh.hpowers(Y,p):
        for c,q in local:
            cs = translate(c,g,p)
            assert set(cs) == {mul(g,v,p) for v in u}
            for e in check_cycle(cs,vertices,emap,expected_length=p*p):
                loads[e] += q
            check_heavy(cs, 2*len(inner))
    assert loads == {e: Fraction(1) for e in emap}

    # A proper cyclic subgroup: each generator class is already a Hamilton
    # cycle in each component, including when multiple classes are present.
    r = min(2,(p-1)//2)
    gens = [(i,0,0) for i in range(1,r+1)]
    emap = class_edge_map(vertices, gens, p)
    subgroup = nh.hpowers(X,p)
    reps = nh.coset_reps(p,subgroup)
    loads = Counter()
    for g in reps:
        for a in gens:
            c = [mul(g,v,p) for v in nh.hpowers(a,p)]
            for e in check_cycle(c,vertices,emap,expected_length=p):
                loads[e] += 1
            check_heavy(c, 2*r)
    assert loads == {e: 1 for e in emap}
    print(f'disconnected: p={p}, order-p and order-p^2 components; '
          'actual heavy Hamilton cycles have exact load 1.')


def verify_parameter_bounds():
    for p in (3,5,7,11,13,17,19,23,29,31):
        v = Fraction(1,p*p)
        for r in range(1,p*(p-1)//2+1):
            for s in range((p-1)//2+1):
                t = r+s
                if t < 2:
                    continue
                h = (1-v)/t
                assert h >= 2*v
                Q = Fraction(s,2*(p-1))
                lam = Fraction(r-1,1)/(r*h-v)
                A = 1-lam*h
                d = A*(1-Q/r)
                assert 0 <= Q <= Fraction(1,4) and lam >= 0 and A >= 0 and d >= 0
                assert lam*h+A == 1
                assert lam*h+A*Q/r+d == 1
                assert lam*v+A*Q+r*d == 1
        for r in range(2,(p-1)//2+1):
            v = Fraction(1,p)
            h = (1-v)/r
            lam = Fraction(r-1,1)/(1-2*v)
            d = 1-lam*h
            assert h >= v and lam >= 0 and d >= 0
            assert lam*h+d == lam*v+r*d == 1
    print('exact coefficients: all admissible rank-two and cyclic class '
          'counts checked for ten odd primes up to 31.')


def main():
    verify_parameter_bounds()
    for p in (3,5,7):
        # Test all central generator powers and a nonstandard noncommuting pair.
        a = (1,0,1)
        b = (1,1,1)
        for s in range(1,(p-1)//2+1):
            z = (0,0,s)
            central_distribution(p,a,b,z)
        print(f'central-rich: p={p}, all {(p-1)//2} central inverse '
              'classes; actual translated cycles and exact loads checked.')
        verify_deletion(p)
        verify_disconnected(p)
        verify_one_noncentral(p)

    verify_all_walk_shapes()
    half = Fraction(1,2)
    for p in (3,5,7):
        inner = [X, mul(X,Z,p), Z]
        pairs = [(0,1,half), (0,2,half), (1,2,half)]
        b = (1,1,1) if p != 7 else Y
        verify_u2(p, inner, b, pairs, r=2)
    # Both zero-central and maximal 4-class local subgroups at p=3.
    p = 3
    xz, xzz = mul(X,Z,p), mul(X,(0,0,2),p)
    verify_u2(p,[X,xz],Y,[(0,1,Fraction(1))],r=2)
    verify_u2(p,[X,xz,xzz],Y,[(0,1,half),(0,2,half),(1,2,half)],r=3)
    verify_u2(p,[X,xz,xzz,Z],Y,[(0,1,Fraction(1)),(2,3,Fraction(1))],r=3)
    # Two central classes, a 5-cycle of independent local pairings.
    p = 5
    inner = [X, mul(X,Z,p), mul(X,(0,0,2),p), Z, (0,0,2)]
    pairs = [(0,3,half), (3,1,half), (1,4,half),
             (4,2,half), (2,0,half)]
    verify_u2(p, inner, Y, pairs, r=3)

    for p in (5,7):
        a = (1,0,2)
        powers = nh.hpowers(a,p)
        inner = [powers[i] for i in range(1,(p-1)//2+1)]
        b = (1,1,1)
        verify_u1(p, inner, b)
    print('All Heisenberg exact finite certificates passed; the universal '
          'small-c graph question remains open.')


if __name__ == '__main__':
    main()
