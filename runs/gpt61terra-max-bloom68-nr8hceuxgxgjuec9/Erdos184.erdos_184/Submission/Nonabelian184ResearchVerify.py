#!/usr/bin/env python3
"""Finite falsification checks for Nonabelian184Research.md.

All cycles below are literal simple cycles and are checked against the exact
edge set.  Exhaustive computations are finite certificates only; the
asymptotic results have separate proofs in the accompanying note.  Standard
library only.  Run without -O because assertions are intentional.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations, product
from math import factorial, gcd
from random import Random
import heapq
import sys

sys.dont_write_bytecode = True
import Amplification184Verify as prior


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def cycle_edges(c):
    assert len(c) >= 3 and len(c) == len(set(c)), ('not a simple cycle', c)
    return [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def check_partition(expected, cycles, singles=()):
    counts = Counter(e for c in cycles for e in cycle_edges(c))
    counts.update(edge(*e) for e in singles)
    assert counts == {e: 1 for e in expected}, (
        'bad partition', len(counts), len(expected),
        list(set(counts) ^ set(expected))[:5],
        [(e, v) for e, v in counts.items() if v != 1][:5])


def trace_two_regular(es):
    adj = defaultdict(list)
    for u, v in es:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(z) == 2 for z in adj.values())
    unseen = set(adj)
    out = []
    while unseen:
        v = start = min(unseen)
        prev = None
        c = []
        while True:
            assert v in unseen
            unseen.remove(v)
            c.append(v)
            a, b = adj[v]
            nxt = a if a != prev else b
            prev, v = v, nxt
            if v == start:
                break
        assert len(c) >= 3
        out.append(c)
    return out


# 1. The odd torus and the noncommutative Heisenberg lift.
def square(n, a, b):
    a1, b1 = (a + 1) % n, (b + 1) % n
    h = {edge((a, b), (a1, b)), edge((a, b1), (a1, b1))}
    v = {edge((a, b), (a, b1)), edge((a1, b), (a1, b1))}
    return h, v


def torus_factors(n, final_switch):
    assert n >= 3 and n % 2
    red = {edge((x, y), ((x + 1) % n, y)) for x, y in product(range(n), repeat=2)}
    blue = {edge((x, y), (x, (y + 1) % n)) for x, y in product(range(n), repeat=2)}
    original = red | blue
    assert len(red) == len(blue) == n * n and not (red & blue)
    for i in range(n):
        h, v = square(n, i, i)
        assert h <= red and v <= blue
        red.difference_update(h)
        red.update(v)
        blue.difference_update(v)
        blue.update(h)
    r, b = trace_two_regular(red), trace_two_regular(blue)
    assert len(r) == len(b) == 1 and len(r[0]) == len(b[0]) == n * n
    if final_switch:
        assert n >= 5
        h, v = square(n, 1, n - 1)
        assert h <= red and v <= blue
        red.difference_update(h)
        red.update(v)
        blue.difference_update(v)
        blue.update(h)
        r, b = trace_two_regular(red), trace_two_regular(blue)
        assert len(r) == len(b) == 1 and len(r[0]) == len(b[0]) == n * n
        for c in (r[0], b[0]):
            w = sum(x * (y1 - y) for (x, y), (x1, y1) in zip(c, c[1:] + c[:1])) % n
            assert w in {4 % n, (-4) % n}, (n, w)
            assert gcd(w, n) == 1
    assert not (red & blue) and red | blue == original
    return r[0], b[0]


def hmul(a, b, p):
    x, y, z = a
    u, v, w = b
    return ((x + u) % p, (y + v) % p, (z + w + x * v) % p)


def hinv(a, p):
    x, y, z = a
    return (-x % p, -y % p, (x * y - z) % p)


def hpowers(a, p):
    result = [(0, 0, 0)]
    for _ in range(1, p):
        result.append(hmul(result[-1], a, p))
    assert hmul(result[-1], a, p) == (0, 0, 0)
    return result


def hcomm(a, b, p):
    return hmul(hmul(hmul(a, b, p), hinv(a, p), p), hinv(b, p), p)


def hvertices(p):
    return tuple(product(range(p), repeat=3))


def cayley_edges(p, gens):
    return {edge(v, hmul(v, s, p)) for v in hvertices(p) for s in gens}


def lift_torus_cycle(base, p):
    assert len(base) == p * p
    start = base[0] + (0,)
    cur = start
    c = []
    while True:
        x, y, z = cur
        j = len(c) % len(base)
        assert (x, y) == base[j]
        c.append(cur)
        x1, y1 = base[(j + 1) % len(base)]
        dx, dy = (x1 - x) % p, (y1 - y) % p
        assert (dx, dy) in {(1, 0), (p - 1, 0), (0, 1), (0, p - 1)}
        cur = (x1, y1, (z + x * dy) % p)
        if cur == start:
            break
        assert len(c) <= p**3
    return c


# This finite p=3 certificate is independently checked against all 54 edges.
H3_INDEX_CYCLES = [
    [0, 9, 13, 4, 22, 24, 20, 11, 12, 3, 6, 15, 10, 14, 5, 2, 8,
     17, 26, 21, 19, 1, 7, 16, 25, 23, 18],
    [0, 6, 24, 15, 14, 23, 5, 8, 26, 19, 10, 1, 4, 7, 25, 18, 9,
     17, 13, 22, 20, 2, 11, 16, 12, 21, 3],
]


def heisenberg_hamilton(p):
    if p == 3:
        return [[(v // 9, (v // 3) % 3, v % 3) for v in c] for c in H3_INDEX_CYCLES]
    red, blue = torus_factors(p, True)
    cs = [lift_torus_cycle(red, p), lift_torus_cycle(blue, p)]
    assert all(len(c) == p**3 for c in cs)
    return cs


def verify_torus_and_heisenberg():
    for n in range(5, 102, 2):
        r, b = torus_factors(n, True)
        assert len(r) == len(b) == n*n
    for p in (3, 5, 7, 9, 11):
        cs = heisenberg_hamilton(p)
        standard = [(1, 0, 0), (p-1, 0, 0), (0, 1, 0), (0, p-1, 0)]
        check_partition(cayley_edges(p, standard), cs)
        assert all(len(c) == p**3 for c in cs)
    # Exhaustion distinguishes a failed quotient-lift argument at p=3
    # from the actual two-cycle decomposition of the 27-vertex lift.
    n = 3
    vs = list(product(range(n), repeat=2))
    es = {edge((x, y), ((x + 1) % n, y)) for x, y in vs}
    es |= {edge((x, y), (x, (y + 1) % n)) for x, y in vs}
    hs = list(prior.hamilton_cycles(vs, es))
    assert len(hs) == 48
    for c in hs:
        w = sum(x * (y1 - y) for (x, y), (x1, y1) in zip(c, c[1:] + c[:1])) % 3
        assert w == 0
        assert len(trace_two_regular(es - set(cycle_edges(c)))) == 1
    print('Odd tori 5..101: two Hamilton factors have voltage +/-4; '
          'Heisenberg orders 3,5,7,9,11 checked; 48 p=3 quotient cycles have voltage 0.')


def reps_heisenberg(p):
    e = (0, 0, 0)
    return [s for s in hvertices(p) if s != e and s < hinv(s, p)]


def hline(a, p):
    x, y, _ = a
    if x == y == 0:
        return None
    return p if x == 0 else (y * pow(x, -1, p)) % p


def coset_reps(p, subgroup):
    unseen = set(hvertices(p))
    reps = []
    while unseen:
        g = min(unseen)
        orb = {hmul(g, h, p) for h in subgroup}
        assert len(orb) == len(subgroup) and orb <= unseen
        unseen.difference_update(orb)
        reps.append(g)
    return reps


def h_single(p, a):
    powers = hpowers(a, p)
    return [[hmul(g, x, p) for x in powers] for g in coset_reps(p, powers)]


def h_noncomm_pair(p, a, b, stdcycles):
    comm = hcomm(a, b, p)
    assert comm[:2] == (0, 0) and comm[2] != 0
    pa, pb, pc = hpowers(a, p), hpowers(b, p), hpowers(comm, p)
    def f(v):
        x, y, z = v
        return hmul(hmul(pa[x], pb[y], p), pc[(z - x*y) % p], p)
    assert len({f(v) for v in hvertices(p)}) == p**3
    return [[f(v) for v in c] for c in stdcycles]


def h_comm_pair(p, a, b, basecycles):
    assert hcomm(a, b, p) == (0, 0, 0)
    pa, pb = hpowers(a, p), hpowers(b, p)
    subgroup = [hmul(x, y, p) for x in pa for y in pb]
    assert len(set(subgroup)) == p*p
    cs = []
    for g in coset_reps(p, subgroup):
        for c in basecycles:
            cs.append([hmul(g, hmul(pa[x], pb[y], p), p) for x, y in c])
    return cs


def maximal_direction_pairs(noncentral, p):
    groups = defaultdict(list)
    for a in noncentral:
        groups[hline(a, p)].append(a)
    heap = []
    for d, vals in groups.items():
        vals.sort()
        heap.append((-len(vals), d, vals))
    heapq.heapify(heap)
    pairs = []
    while len(heap) >= 2:
        ca, da, aa = heapq.heappop(heap)
        cb, db, bb = heapq.heappop(heap)
        pairs.append((aa.pop(), bb.pop()))
        if aa:
            heapq.heappush(heap, (-len(aa), da, aa))
        if bb:
            heapq.heappush(heap, (-len(bb), db, bb))
    left = [] if not heap else heap[0][2]
    # Maximum matching size in a complete multipartite graph.
    m = len(noncentral)
    big = max((len(x) for x in groups.values()), default=0)
    # The original group lists were mutated; recover the multiplicities.
    freq = Counter(hline(a, p) for a in noncentral)
    big = max(freq.values(), default=0)
    assert len(left) == max(m % 2, 2 * big - m)
    return pairs, list(left)


def abelian_remainder_pairs(vals, p):
    vals = list(vals)
    pairs = []
    while True:
        picked = None
        for i, j in combinations(range(len(vals)), 2):
            if vals[j] not in hpowers(vals[i], p):
                picked = (i, j)
                break
        if picked is None:
            return pairs, vals
        i, j = picked
        a, b = vals[i], vals[j]
        assert hcomm(a, b, p) == (0, 0, 0)
        pairs.append((a, b))
        vals = [v for z, v in enumerate(vals) if z not in (i, j)]


def verify_arbitrary_heisenberg():
    rng = Random(1842026)
    for p, trials in ((3, None), (5, 120), (7, 20)):
        reps = reps_heisenberg(p)
        assert len(reps) == (p**3 - 1)//2
        std = heisenberg_hamilton(p)
        torus = torus_factors(p, False)
        single_cache, pair_cache = {}, {}
        class_edges = {a: cayley_edges(p, [a]) for a in reps}
        assert all(len(e) == p**3 for e in class_edges.values())
        def single(a):
            if a not in single_cache:
                single_cache[a] = h_single(p, a)
                check_partition(class_edges[a], single_cache[a])
            return single_cache[a]
        def pair(a, b):
            key = tuple(sorted((a, b)))
            if key not in pair_cache:
                if hcomm(a, b, p) != (0, 0, 0):
                    pieces = h_noncomm_pair(p, a, b, std)
                    assert len(pieces) == 2 and all(len(c) == p**3 for c in pieces)
                else:
                    pieces = h_comm_pair(p, a, b, torus)
                    assert len(pieces) == 2*p and all(len(c) == p*p for c in pieces)
                check_partition(class_edges[a] | class_edges[b], pieces)
                pair_cache[key] = pieces
            return pair_cache[key]
        if trials is None:
            masks = range(1 << len(reps))
            samples = ([reps[i] for i in range(len(reps)) if mask >> i & 1] for mask in masks)
        else:
            samples = ([a for a in reps if rng.randrange(7) < threshold]
                       for threshold in (1, 2, 3, 4, 5, 6) for _ in range(trials//6))
        count = 0
        for chosen in samples:
            central = [a for a in chosen if hline(a, p) is None]
            noncentral = [a for a in chosen if hline(a, p) is not None]
            pp, left = maximal_direction_pairs(noncentral, p)
            assert len({hline(a, p) for a in left}) <= 1
            qq, rem = abelian_remainder_pairs(left + central, p)
            pieces = []
            for a, b in pp + qq:
                pieces.extend(pair(a, b))
            for a in rem:
                pieces.extend(single(a))
            expected = set().union(*(class_edges[a] for a in chosen)) if chosen else set()
            check_partition(expected, pieces)
            assert len(pieces) <= p**3-p, (p, len(chosen), len(pieces))
            count += 1
        print(f'Heisenberg H_{p}: {count} actual Cayley partitions verified; '
              f'{len(pair_cache)} pair and {len(single_cache)} single templates.')


# 2. Central voltage bundles and higher-dimensional examples.
def extra_mul(a, b, p, d):
    q = tuple((a[i] + b[i]) % p for i in range(2*d))
    z = (a[-1] + b[-1] + sum(a[i] * b[d+i] for i in range(d))) % p
    return q + (z,)


def extra_inv(a, p, d):
    q = tuple(-a[i] % p for i in range(2*d))
    z = (-a[-1] + sum(a[i] * a[d+i] for i in range(d))) % p
    return q + (z,)


def walecki_odd(n):
    assert n >= 3 and n % 2
    k = (n - 1)//2
    base = [x for i in range(k) for x in (i, n-2-i)]
    return [[n-1] + [(x+s) % (n-1) for x in base] for s in range(k)]


def bundle_cycles(base, offsets, p, rng, full=False):
    """Partition all matching edges over one simple base cycle."""
    L = len(base)
    assert L >= 3 and len(set(base)) == L and len(offsets) == L
    r = len(offsets[0])
    assert 1 <= r <= p and all(len(set(x)) == len(x) == r for x in offsets)
    if full:
        assert r == p
        if L % 2 == 0:
            coeff = [1, -1] * (L//2)
        else:
            coeff = [1, 1, -2] + [1, -1] * ((L-3)//2)
        vals = [[(coeff[i]*j + (i == 0)) % p for j in range(p)] for i in range(L)]
    else:
        for _ in range(10000):
            vals = [rng.sample(list(row), r) for row in offsets]
            zeros = sum(sum(vals[i][j] for i in range(L)) % p == 0 for j in range(r))
            if zeros <= 1:
                break
        else:
            raise AssertionError('random matching did not reach a guaranteed configuration')
    assert all(set(vals[i]) == set(offsets[i]) for i in range(L))
    cs = []
    for j in range(r):
        w = sum(vals[i][j] for i in range(L)) % p
        starts = [0] if w else list(range(p))
        for start in starts:
            z = start
            c = []
            while True:
                for i in range(L):
                    c.append(base[i] + (z,))
                    z = (z + vals[i][j]) % p
                if z == start:
                    break
                assert len(c) <= L*p
            cs.append(c)
    if full:
        assert len(cs) == p and all(len(c) == L*p for c in cs)
    else:
        assert len(cs) <= p+r-1
    expected = {edge(base[i] + (z,), base[(i+1) % L] + ((z+v) % p,))
                for i in range(L) for v in offsets[i] for z in range(p)}
    assert len(expected) == L*p*r
    check_partition(expected, cs)
    return cs


def verify_extra_uniform():
    rng = Random(6184)
    for p, d, r in ((3, 1, 1), (3, 1, 2), (3, 1, 3), (5, 1, 2),
                    (5, 1, 5), (3, 2, 1), (3, 2, 2), (3, 2, 3)):
        qs = list(product(range(p), repeat=2*d))
        zero = (0,) * (2*d)
        qreps = [q for q in qs if q != zero and q < tuple(-x % p for x in q)]
        S = set()
        for q in qreps:
            for z in rng.sample(range(p), r):
                a = q + (z,)
                S.add(a)
                S.add(extra_inv(a, p, d))
        # Include every nonidentity central element, also checked explicitly.
        S |= {zero + (z,) for z in range(1, p)}
        assert S == {extra_inv(s, p, d) for s in S}
        by_q = defaultdict(list)
        for s in S:
            by_q[s[:-1]].append(s[-1])
        bases = walecki_odd(len(qs))
        check_partition(set(combinations(range(len(qs)), 2)), bases)
        pieces = []
        for c in bases:
            base = [qs[v] for v in c]
            offsets = []
            for a, b in zip(base, base[1:] + base[:1]):
                delta = tuple((v-u) % p for u, v in zip(a, b))
                twist = sum(a[i]*delta[d+i] for i in range(d))
                offsets.append([(z+twist) % p for z in by_q[delta]])
            pieces.extend(bundle_cycles(base, offsets, p, rng, full=(r == p)))
        # Each central antipodal pair gives one p-cycle per fiber.
        for q in qs:
            for z in range(1, (p+1)//2):
                pieces.append([q + ((j*z) % p,) for j in range(p)])
        vertices = [q + (z,) for q in qs for z in range(p)]
        expected = {edge(v, extra_mul(v, s, p, d)) for v in vertices for s in S}
        check_partition(expected, pieces)
        n = p**(2*d+1)
        assert len(pieces) <= (p+r-1)*p**(2*d) + ((p-1)//2)*p**(2*d)
        if r == p:
            assert 2*len(pieces) < 3*n
        print(f'Extraspecial uniform p={p}, d={d}, r={r}: '
              f'n={n}, {len(pieces)} checked cycles.')


def verify_extra_unequal():
    """Check the direction-by-direction bound (9a) with unequal fibers."""
    rng = Random(184314159)
    for p, d, count in ((3, 2, 6), (3, 2, 15), (3, 2, 40),
                        (5, 2, 5), (5, 2, 10)):
        qs = list(product(range(p), repeat=2*d))
        zero = (0,) * (2*d)
        qreps = [q for q in qs if q != zero and q < tuple(-x % p for x in q)]
        chosen = rng.sample(qreps, count)
        S = set()
        rs = {}
        for q in chosen:
            r = rng.randint(1, p)
            rs[q] = r
            for z in rng.sample(range(p), r):
                s = q + (z,)
                S.add(s)
                S.add(extra_inv(s, p, d))
        S |= {zero + (z,) for z in range(1, p)}
        by_q = defaultdict(list)
        for s in S:
            by_q[s[:-1]].append(s[-1])
        def lift(base, r, table=by_q):
            offsets = []
            for a, b in zip(base, base[1:] + base[:1]):
                delta = tuple((v-u) % p for u, v in zip(a, b))
                twist = sum(a[i]*delta[d+i] for i in range(d))
                offsets.append([(z+twist) % p for z in table[delta]])
            return bundle_cycles(base, offsets, p, rng, full=(r == p))
        pieces = []
        for q in chosen:
            unseen = set(qs)
            while unseen:
                root = min(unseen)
                base = [tuple((root[i]+j*q[i]) % p for i in range(2*d))
                        for j in range(p)]
                assert len(set(base)) == p and set(base) <= unseen
                unseen.difference_update(base)
                pieces.extend(lift(base, rs[q]))
        central = [[q + ((j*z) % p,) for j in range(p)]
                   for q in qs for z in range(1, (p+1)//2)]
        pieces.extend(central)
        vertices = [q + (z,) for q in qs for z in range(p)]
        expected = {edge(v, extra_mul(v, s, p, d)) for v in vertices for s in S}
        check_partition(expected, pieces)
        bound = (len(qs)//p) * sum(p+r-1 for r in rs.values())
        bound += ((p-1)//2)*len(qs)
        assert len(pieces) <= bound
        print(f'Extraspecial unequal p={p}, d={d}, {count} directions: '
              f'{len(pieces)} actual cycles, bound {bound}.')
        # Also check (9b) by mixing directions within each exact-size layer.
        # The prior verifier has explicit quotient torus templates only for
        # the small dimensions below; skip a layer if its template is absent.
        layers = []
        for r in sorted(set(rs.values())):
            directions = [q for q in chosen if rs[q] == r]
            t, ell, rem = prior.prime_capacity_parameters(p, len(directions))
            if t > 1 and (p, t) not in prior.ODD_TORUS_HAMILTON:
                layers = None
                break
            capacities = [t]*ell + ([rem] if rem else [])
            groups, _ = prior.matroid_exchange_prime(directions, capacities, p)
            quotient_cycles = [[prior.base_digits(v, p, 2*d) for v in c]
                               for c in prior.prime_torus_lift(p, 2*d, groups)]
            quotient_edges = {
                edge(q, tuple((q[i]+g[i]) % p for i in range(2*d)))
                for q in qs for g in directions
            }
            check_partition(quotient_edges, quotient_cycles)
            assert len(quotient_cycles) <= len(qs)
            layers.append((r, quotient_cycles))
        if layers is not None:
            mixed = list(central)
            for r, quotient_cycles in layers:
                for base in quotient_cycles:
                    mixed.extend(lift(base, r))
            check_partition(expected, mixed)
            layer_bound = len(qs)*sum(p+r-1 for r in set(rs.values()))
            layer_bound += len(central)
            assert len(mixed) <= layer_bound
            print(f'  Exact-size mixed layers: {len(mixed)} actual cycles, '
                  f'bound {layer_bound}.')
        # Rebuild each fiber into inverse-consistent binary blocks, as in (9).
        bit_tables = defaultdict(lambda: defaultdict(list))
        for q in chosen:
            zs = sorted(by_q[q])
            pos = 0
            for j in range(p.bit_length()):
                size = 1 << j
                if rs[q] & size:
                    block = zs[pos:pos+size]
                    assert len(block) == size
                    pos += size
                    for z in block:
                        bit_tables[j][q].append(z)
                        inv = extra_inv(q + (z,), p, d)
                        bit_tables[j][inv[:-1]].append(inv[-1])
            assert pos == len(zs)
        dyadic = []
        for j, table in sorted(bit_tables.items()):
            directions = [q for q in chosen if q in table]
            t, ell, rem = prior.prime_capacity_parameters(p, len(directions))
            if t > 1 and (p, t) not in prior.ODD_TORUS_HAMILTON:
                dyadic = None
                break
            capacities = [t]*ell + ([rem] if rem else [])
            groups, _ = prior.matroid_exchange_prime(directions, capacities, p)
            quotient_cycles = [[prior.base_digits(v, p, 2*d) for v in c]
                               for c in prior.prime_torus_lift(p, 2*d, groups)]
            quotient_edges = {
                edge(q, tuple((q[i]+g[i]) % p for i in range(2*d)))
                for q in qs for g in directions
            }
            check_partition(quotient_edges, quotient_cycles)
            assert len(quotient_cycles) <= len(qs)
            dyadic.append((j, table, quotient_cycles))
        if dyadic is not None:
            mixed = list(central)
            for j, table, quotient_cycles in dyadic:
                for base in quotient_cycles:
                    mixed.extend(lift(base, 1 << j, table))
            check_partition(expected, mixed)
            dyadic_bound = len(qs)*sum(p+(1 << j)-1 for j in bit_tables)
            dyadic_bound += len(central)
            assert len(mixed) <= dyadic_bound
            print(f'  Dyadic mixed layers: {len(mixed)} actual cycles, '
                  f'bound {dyadic_bound}.')


# 3. Reflection layers in dihedral Cayley graphs.
def verify_dihedral():
    for m in range(2, 12):
        prime = all(m % d for d in range(2, int(m**0.5) + 1))
        for mask in range(1 << m):
            ds = [d for d in range(m) if mask >> d & 1]
            r = len(ds)
            removed = ds.pop() if r % 2 else None
            singles = [] if removed is None else [
                edge((0, x), (1, (x + removed) % m)) for x in range(m)
            ]
            cycles = []
            if ds:
                options = []
                for shift in (0, 1):
                    pairs = [
                        (ds[(2*j + shift) % len(ds)],
                         ds[(2*j + shift + 1) % len(ds)])
                        for j in range(len(ds)//2)
                    ]
                    gaps = sum((b-a) % m for a, b in pairs)
                    options.append((gaps, pairs))
                gap, pairs = min(options)
                assert gap <= m//2
                for a, b in pairs:
                    es = {edge((0, x), (1, (x + d) % m))
                          for x in range(m) for d in (a, b)}
                    cs = trace_two_regular(es)
                    assert len(cs) == gcd(m, (a-b) % m)
                    cycles.extend(cs)
                assert len(cycles) <= gap
            expected = {
                edge((0, x), (1, (x + d) % m))
                for x in range(m) for d in range(m) if mask >> d & 1
            }
            check_partition(expected, cycles, singles)
            if prime:
                want = r//2 if r % 2 == 0 else m+(r-1)//2
                assert len(cycles)+len(singles) == want
    print('Dihedral reflection layers m=2..11: all subsets checked; '
          'prime-order cases meet the exact parity/edge-capacity bound.')


# 4. Exact partitions of clique-of-arcs graphs K(M).
def walecki_paths(t):
    assert t >= 2 and t % 2 == 0
    r = t//2
    paths = []
    for i in range(r):
        c = [i]
        for j in range(1, r):
            c.extend(((i-j) % t, (i+j) % t))
        c.append((i-r) % t)
        paths.append(c)
    return paths


def lift_factors(vertices, multiplicity, factors):
    """Lift labelled loopless regular multigraph factors to actual cycles.

    multiplicity maps a base unordered edge to its number of copies.  Each
    factor is a list of base vertex cycles; their multiedge labels are
    assigned greedily and checked for exact ownership.
    """
    vertices = list(vertices)
    used = Counter()
    labelled = []
    incidences = {v: [[] for _ in factors] for v in vertices}
    for fi, fac in enumerate(factors):
        fac1 = []
        for c in fac:
            assert len(c) >= 3 and len(set(c)) == len(c)
            steps = []
            for u, v in zip(c, c[1:] + c[:1]):
                e = edge(u, v)
                j = used[e]
                used[e] += 1
                assert j < multiplicity[e]
                steps.append((u, v, j))
                incidences[u][fi].append((u, v, j))
                incidences[v][fi].append((v, u, j))
            fac1.append(steps)
        labelled.append(fac1)
    assert used == multiplicity
    t = len(factors)*2
    assert all(len(incidences[v][i]) == 2 for v in vertices for i in range(len(factors)))
    templates = walecki_paths(t)
    paths = {}
    arcs = set()
    for v in vertices:
        pairs = [incidences[v][i] for i in range(len(factors))]
        flat = [x for pair in pairs for x in pair]
        assert len(set(flat)) == t
        arcs.update(flat)
        mapping = [pair[0] for pair in pairs] + [pair[1] for pair in pairs]
        for i, path in enumerate(templates):
            paths[v, i] = [mapping[x] for x in path]
    expect = set()
    for v in vertices:
        av = [x for x in arcs if x[0] == v]
        assert len(av) == t
        expect.update(edge(a, b) for a, b in combinations(av, 2))
    for (u, v), mult in multiplicity.items():
        for j in range(mult):
            expect.add(edge((u, v, j), (v, u, j)))
    cycles = []
    for fi, fac in enumerate(labelled):
        for steps in fac:
            c = []
            for k, (u, v, lab) in enumerate(steps):
                prev_u, _, prev_lab = steps[k-1]
                incoming, outgoing = (u, prev_u, prev_lab), (u, v, lab)
                path = paths[u, fi]
                if path[0] != incoming:
                    path = path[::-1]
                assert path[0] == incoming and path[-1] == outgoing
                c.extend(path)
            cycles.append(c)
    check_partition(expect, cycles)
    assert len(arcs) == len(vertices)*t and len(expect) == len(arcs)*t//2
    return cycles


def cube_data():
    vertices = list(range(8))
    es = {edge(x, x ^ (1 << j)) for x in vertices for j in range(3)}
    hs = list(prior.hamilton_cycles(vertices, es))
    hs = [list(c) for c in hs]
    assert len(hs) == 6
    matchings = [es - set(cycle_edges(c)) for c in hs]
    assert all(len(x) == 4 for x in matchings)
    assert all(sum(e in m for m in matchings) == 2 for e in es)
    witness = {edge(0,1), edge(2,6), edge(5,7)}
    assert len(witness) == 3
    assert all(len(witness & m) % 2 == 0 for m in matchings)
    return vertices, es, hs, matchings


def verify_arc_cliques():
    for t in range(2, 82, 2):
        paths = walecki_paths(t)
        assert len(paths) == t//2
        assert all(len(c) == len(set(c)) == t for c in paths)
        assert {edge(c[0], c[-1]) for c in paths} == {edge(i, i+t//2) for i in range(t//2)}
        counts = Counter(edge(a,b) for c in paths for a,b in zip(c,c[1:]))
        assert counts == {e: 1 for e in combinations(range(t), 2)}
    vertices, es, hs, matchings = cube_data()
    i, j = next((i,j) for i,j in combinations(range(6),2) if not (matchings[i] & matchings[j]))
    two_squares = trace_two_regular(matchings[i] | matchings[j])
    assert sorted(map(len, two_squares)) == [4,4]
    for m in (2, 6, 10, 14):
        a = (m-2)//4
        factors = [[h] for _ in range(a) for h in hs] + [[hs[i]], [hs[j]], two_squares]
        multiplicity = Counter({e:m for e in es})
        cs = lift_factors(vertices, multiplicity, factors)
        n = 24*m
        assert len(cs) == 3*m//2+1
        assert sorted(map(len, cs)) == [n//2, n//2] + [n]*(3*m//2-1)
        print(f'K({m} Q3): n={n}, {len(cs)} cycles, exact lower {3*m//2+1}.')
    # Petersen line graph: one Hamilton cycle plus a 12-cycle and a triangle.
    P = prior.P_EDGES
    assert not list(prior.hamilton_cycles(range(10), P))
    H = prior.H_EDGES
    hc = [0,1,5,6,11,4,9,7,13,3,12,2,14,10,8]
    twelve = [0,7,3,2,4,14,8,1,12,5,11,9]
    tri = [6,10,13]
    assert Counter(e for c in (hc,twelve,tri) for e in cycle_edges(c)) == {e:1 for e in H}
    hs2 = list(prior.hamilton_cycles(range(15), H))
    assert len(hs2) == 160
    assert all(len(trace_two_regular(H-set(cycle_edges(c)))) == 2 for c in hs2)
    cs = lift_factors(range(15), Counter({e:1 for e in H}), [[hc],[twelve,tri]])
    assert sorted(map(len, cs)) == [12,48,60]
    # A5 is regular on the 2-arcs of Petersen = Kneser KG(5,2).
    A, B, C = frozenset((2,3)), frozenset((0,1)), frozenset((2,4))
    orbit = set()
    for pi in permutations(range(5)):
        inv = sum(pi[i] > pi[j] for i in range(5) for j in range(i+1,5))
        if inv % 2 == 0:
            orbit.add(tuple(frozenset(pi[x] for x in s) for s in (A,B,C)))
    assert len(orbit) == 60
    print('Petersen and A5: no Hamilton decomposition and exact 3-cycle partition '
          'of the 60-vertex Cayley graph checked.')


# 4. Nonabelian permutation monodromy.
def pcompose(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def pinverse(a):
    b = [0]*len(a)
    for i, v in enumerate(a):
        b[v] = i
    return tuple(b)


def verify_bowtie_lifts():
    for t in range(4, 8):
        ident = tuple(range(t))
        alpha = tuple((i+1) % t for i in range(t))
        sig = (1,0) + tuple(range(2,t))
        beta = pcompose(pcompose(sig, alpha), sig)
        seen, todo = {ident}, deque([ident])
        while todo:
            cur = todo.popleft()
            for g in (alpha, beta):
                z = pcompose(cur, g)
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        assert len(seen) == factorial(t) // (1 if t % 2 == 0 else 2)
        es, cs = set(), []
        for arm, perm in (((0,1,2),alpha), ((0,3,4),beta)):
            a,b,c = arm
            for s in range(t):
                es.add(edge((a,s),(b,s)))
                es.add(edge((b,s),(c,s)))
                es.add(edge((c,s),(a,perm[s])))
            cyc, s = [], 0
            while True:
                cyc.extend(((a,s),(b,s),(c,s)))
                s = perm[s]
                if s == 0:
                    break
            assert len(cyc) == 3*t
            cs.append(cyc)
        check_partition(es, cs)
        assert all(sum((v,s) in e for e in es) == 4 for s in range(t) for v in [0])
    print('Bow-tie lifts t=4..7: exact 2 cycles; monodromy is S_t/A_t.')


# 5. Complete transposition graphs on symmetric groups.
def transposition_groups(m):
    assert m >= 4
    odd = m % 2
    q = m if odd else m-1
    inf = m-1
    factors = []
    for r in range(q):
        M = {edge((r-j) % q, (r+j) % q) for j in range(1, (q-1)//2+1)}
        if not odd:
            M.add(edge(inf, r))
        factors.append(M)
    assert set().union(*factors) == set(combinations(range(m), 2))
    assert sum(map(len, factors)) == m*(m-1)//2
    assert all(len({x for e in f for x in e}) == 2*len(f) for f in factors)
    k = (m-1)//2 if odd else m//2
    singles = []
    if k % 2:
        for r, f in enumerate(factors):
            f.remove(edge((r-1) % q, (r+1) % q))
        order = [edge((r-1) % q, (r+1) % q) for r in ((2*i) % q for i in range(q))]
        assert len(set(order)) == q
        assert all(set(order[i]) & set(order[(i+1) % q]) for i in range(q))
        singles = [order[-1]]
        path = order[:-1]
        if m % 4 == 2:
            colors = [[e for i,e in enumerate(path) if i % 2 == j] for j in (0,1)]
        else:
            assert m % 4 == 3 and len(path) >= 6
            R = len(path)
            if R % 6 == 0:
                pattern = [0,1,0,2,1,2] * (R//6)
            elif R % 6 == 4:
                pattern = [0,1,0,2,1,2] * (R//6) + [0,1,0,1]
            else:
                assert R % 6 == 2 and R >= 8
                pattern = [0,1,0,2,1,2] * ((R-8)//6) + [0,1,0,2,0,1,0,2]
            assert len(pattern) == R
            colors = [[e for i,e in enumerate(path) if pattern[i] == j] for j in range(3)]
        factors.extend(map(set, colors))
    factors = [f for f in factors if f]
    assert all(len(f) % 2 == 0 for f in factors)
    assert all(len({x for e in f for x in e}) == 2*len(f) for f in factors)
    owned = Counter(e for f in factors for e in f)
    owned.update(singles)
    assert owned == {e:1 for e in combinations(range(m),2)}
    assert len(singles) == (m*(m-1)//2) % 2
    return factors, singles


def swap_positions(pi, e):
    a,b = e
    p = list(pi)
    p[a],p[b] = p[b],p[a]
    return tuple(p)


def transposition_partition(m):
    factors, singles = transposition_groups(m)
    vertices = set(permutations(range(m)))
    out, se = [], []
    for f in factors:
        gens = sorted(f)
        h = len(gens)
        assert h in (2,4,6)
        templates = prior.hamilton_cube_cycles(h)
        unseen = set(vertices)
        while unseen:
            root = min(unseen)
            orbit = []
            for mask in range(1 << h):
                v = root
                for j, g in enumerate(gens):
                    if mask >> j & 1:
                        v = swap_positions(v,g)
                orbit.append(v)
            assert len(set(orbit)) == 1 << h and set(orbit) <= unseen
            unseen.difference_update(orbit)
            out.extend([[orbit[x] for x in c] for c in templates])
    for g in singles:
        se.extend(edge(v, swap_positions(v,g)) for v in vertices if v < swap_positions(v,g))
    expected = {edge(v, swap_positions(v,g)) for v in vertices for g in combinations(range(m),2)}
    check_partition(expected, out, se)
    return len(vertices), len(out), len(se)


def verify_symmetric():
    for m in range(4, 201):
        fs, singles = transposition_groups(m)
        assert len(fs) <= 2*m
        assert all(3*len(f) >= m-9 for f in fs)
    for m in (4,5,6,7,8):
        n, c, s = transposition_partition(m)
        print(f'S_{m} all-transposition Cayley: n={n}, {c} cycles + {s} singletons checked.')


# 6. Affine-line overlay: check the finite combinatorics, not factorial graphs.
def gf64_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 0b1000011  # x^6 + x + 1
    return result


def affine_lines64(h):
    q = 64
    for a in range(q):
        for b in range(q):
            yield [q*x + (gf64_mul(a,x) ^ b) for x in range(h)]
    for a in range(q):
        yield [q*a + y for y in range(h)]


def verify_overlay():
    q, k = 64, 4
    h = 14*k
    assert all(gf64_mul(a,b) != 0 for a in range(1,q) for b in range(1,q))
    vertices, es = prior.verify_ring(k, check_fraction=False)
    assert len(vertices) == h and len(es) == 28*k
    supports = set()
    lines = list(affine_lines64(h))
    assert len(lines) == q*(q+1) and all(len(set(L)) == h for L in lines)
    for L in lines:
        for u,v in es:
            e = edge(L[u],L[v])
            assert e not in supports
            supports.add(e)
    assert len(supports) == len(lines)*len(es)
    for L in lines[::53]:
        for u,v in combinations(range(h), 2):
            assert (edge(L[u],L[v]) in supports) == (edge(u,v) in es)
    # Explicitly check the translation-injectivity mechanism in S_6.
    # c0=(012), c1=(345); c0^-1 c1 has order 3, not 2.
    def comp(a,b): return tuple(a[b[i]] for i in range(len(a)))
    c0=(1,2,0,3,4,5); c1=(0,1,2,4,5,3)
    def inv(a):
        b=[0]*len(a)
        for i,x in enumerate(a): b[x]=i
        return tuple(b)
    gdiff=comp(inv(c0),c1)
    identity=tuple(range(6))
    assert comp(gdiff,gdiff)!=identity and comp(comp(gdiff,gdiff),gdiff)==identity
    translates={edge(comp(g,c0),comp(g,c1)) for g in permutations(range(6))}
    assert len(translates)==factorial(6)
    print(f'Affine overlay q={q}: {len(lines)} lines, {len(supports)} disjoint '
          'ring edge-types; induced-copy tests and S_6 translation check passed.')


def main():
    verify_torus_and_heisenberg()
    verify_arbitrary_heisenberg()
    verify_extra_uniform()
    verify_extra_unequal()
    verify_dihedral()
    verify_arc_cliques()
    verify_bowtie_lifts()
    verify_symmetric()
    verify_overlay()
    print('All nonabelian checks passed.  Finite checks are not asymptotic proofs.')


if __name__ == '__main__':
    main()
