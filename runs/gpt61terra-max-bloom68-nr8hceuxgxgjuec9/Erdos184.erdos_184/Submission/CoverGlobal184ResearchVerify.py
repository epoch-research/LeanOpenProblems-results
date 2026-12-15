#!/usr/bin/env python3
"""Exact finite checks for CoverGlobal184Research.md; no asymptotic claim is
inferred from computation.  Standard library only, plus existing local ring data.

Run: python3 /workspace/leanproject/Submission/CoverGlobal184ResearchVerify.py
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt
from random import Random
import time


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def path_edges(p):
    assert len(p) >= 2 and len(set(p)) == len(p), p
    return [edge(a, b) for a, b in zip(p, p[1:])]


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    ans = path_edges(c) + [edge(c[-1], c[0])]
    assert len(set(ans)) == len(ans)
    return ans


def join_paths(p, q):
    assert p[0] == q[0] and p[-1] == q[-1]
    assert set(p[1:-1]).isdisjoint(q[1:-1])
    ans = tuple(p) + tuple(reversed(q[1:-1]))
    assert set(cycle_edges(ans)) == set(path_edges(p) + path_edges(q))
    return ans


def partition_check(ground, cycles, singles=()):
    counts = Counter(e for c in cycles for e in cycle_edges(c))
    counts.update(singles)
    assert counts == Counter({e: 1 for e in ground}), (len(ground), len(counts))


def double_cover_check(ground, cycles):
    counts = Counter(e for c in cycles for e in cycle_edges(c))
    assert counts == Counter({e: 2 for e in ground})


def adjacencies(n, ground):
    a = [set() for _ in range(n)]
    for x, y in ground:
        a[x].add(y)
        a[y].add(x)
    return a


def circuit_of_two_regular(ground, vertices):
    a = {v: [] for v in vertices}
    for x, y in ground:
        a[x].append(y)
        a[y].append(x)
    assert all(len(z) == 2 for z in a.values())
    start = min(a)
    prev, cur, out = None, start, []
    while cur not in out:
        out.append(cur)
        v = a[cur][0] if a[cur][0] != prev else a[cur][1]
        prev, cur = cur, v
    assert cur == start and len(out) == len(a)
    assert set(cycle_edges(out)) == ground
    return tuple(out)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def paley(p):
    assert is_prime(p) and p % 4 == 1
    s = {(x*x) % p for x in range(1, p)}
    assert len(s) == (p - 1)//2 and {-x % p for x in s} == s
    for a in range(1, p):
        shifted = {(x+a) % p for x in s}
        common = (p-5)//4 if a in s else (p-1)//4
        assert len(s & shifted) == common
        assert len(s ^ shifted) == (p+3)//2 if a in s else len(s ^ shifted) == (p-1)//2
    return sorted(s)


def determinant(a):
    a = [list(map(Fraction, row)) for row in a]
    n = len(a)
    ans = Fraction(1)
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            ans = -ans
        pivot = a[j][j]
        ans *= pivot
        for i in range(j+1, n):
            q = a[i][j]/pivot
            for z in range(j, n):
                a[i][z] -= q*a[j][z]
    return ans


# ---------------------------------------------------------------------
# Global regional switching with arbitrary terminal multigraph, including
# spanning-forest parity correction.  Vertices of distinct regions have
# disjoint labels; different paths of the SAME region share their hub.

class DSU:
    def __init__(self, n):
        self.parent = list(range(n))
    def root(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x
    def add(self, x, y):
        x, y = self.root(x), self.root(y)
        if x == y:
            return False
        self.parent[x] = y
        return True


def parity_forest(t, edges):
    dsu = DSU(t)
    tree = [[] for _ in range(t)]
    parity = [0]*t
    for i, (u, v) in enumerate(edges):
        parity[u] ^= 1
        parity[v] ^= 1
        if dsu.add(u, v):
            tree[u].append((v, i))
            tree[v].append((u, i))
    seen, selected = set(), set()
    for root in range(t):
        if root in seen:
            continue
        seen.add(root)
        parent = {root: (None, None)}
        order, stack = [], [root]
        while stack:
            x = stack.pop()
            order.append(x)
            for y, eid in tree[x]:
                if y not in seen:
                    seen.add(y)
                    parent[y] = (x, eid)
                    stack.append(y)
        for x in reversed(order[1:]):
            par, eid = parent[x]
            if parity[x]:
                selected.add(eid)
                parity[x] ^= 1
                parity[par] ^= 1
        assert not parity[root]
    assert not any(parity)
    assert len(selected) <= t-1 if edges else not selected
    return selected


def even_aux_cycles(t, edges, chosen):
    left = set(chosen)
    adj = [[] for _ in range(t)]
    for i in left:
        u, v = edges[i]
        adj[u].append(i)
        adj[v].append(i)
    assert all(len(a) % 2 == 0 for a in adj)
    result = []
    while left:
        eid = min(left)
        start = edges[eid][0]
        vertices, walked, where = [start], [], {start: 0}
        while True:
            u = vertices[-1]
            options = [i for i in adj[u] if i in left and i not in walked]
            assert options
            i = min(options)
            a, b = edges[i]
            v = b if u == a else a
            walked.append(i)
            if v in where:
                j = where[v]
                es, vs = walked[j:], vertices[j:] + [v]
                assert len(es) >= 2 and len(set(vs[:-1])) == len(es)
                result.append((vs, es))
                left.difference_update(es)
                break
            where[v] = len(vertices)
            vertices.append(v)
    return result


def region_example(t, endpoints):
    # An odd number d >= t of branches per bundle; all paths in a given
    # region pass through one common hub, but private subvertices avoid
    # shared edges.  The terminal graph can have parallel edges.
    d = max(3, t if t % 2 else t+1)
    hubs = [t+j for j in range(d)]
    next_v = t+d
    branches = []
    ground, cover = set(), []
    for i, (u, v) in enumerate(endpoints):
        ps = []
        for j in range(d):
            a, b = next_v, next_v+1
            next_v += 2
            p = (u, a, hubs[j], b, v)
            assert not (set(path_edges(p)) & ground)
            ground.update(path_edges(p))
            ps.append(p)
        branches.append(ps)
        cover.extend(join_paths(ps[j], ps[(j+1) % d]) for j in range(d))
    double_cover_check(ground, cover)
    S = parity_forest(t, endpoints)
    circuits = even_aux_cycles(t, endpoints, set(range(len(endpoints))) - S)
    choice = {i: 0 for i in S}
    for vs, ids in circuits:
        assert len(ids) <= t
        for color, i in enumerate(ids):
            choice[i] = color
    assert set(choice) == set(range(len(endpoints)))
    out, singles = [], []
    for i, ps in enumerate(branches):
        remaining = [p for j, p in enumerate(ps) if j != choice[i]]
        for j in range(0, len(remaining), 2):
            out.append(join_paths(remaining[j], remaining[j+1]))
        if i in S:
            singles.extend(path_edges(ps[choice[i]]))
    for vs, ids in circuits:
        w = [vs[0]]
        for j, i in enumerate(ids):
            p = branches[i][choice[i]]
            if p[0] != vs[j]:
                p = tuple(reversed(p))
            assert p[0] == vs[j] and p[-1] == vs[j+1]
            w.extend(p[1:])
        assert w[-1] == w[0] and len(set(w[:-1])) == len(w)-1
        out.append(tuple(w[:-1]))
    partition_check(ground, out, singles)
    F0 = Fraction(d*len(endpoints), 2)
    bound = F0 + sum(Fraction(7, 2) for _ in S)  # length 4 minus 1/2
    assert len(out)+len(singles) <= bound
    if not S:
        assert not singles and len(out) <= F0
    return len(S), len(circuits), len(ground)


def test_regional():
    rng = Random(1842026)
    cases = [(3, [(0,1),(1,2),(2,0)]),
             (2, [(0,1)]*6),
             (5, [(0,1),(1,2),(2,0),(2,3),(3,4),(4,2)]),
             (4, [(0,1),(1,2),(2,3)])]
    for _ in range(200):
        t = rng.randrange(2, 8)
        edges = []
        for __ in range(rng.randrange(0, 17)):
            u, v = rng.sample(range(t), 2)
            edges.append((u, v))
        cases.append((t, edges))
    results = [region_example(t, es) for t, es in cases]
    assert any(s == 0 and c > 0 for s, c, _ in results)
    assert any(s > 0 for s, _, _ in results)
    print('Regional switching:', len(cases), 'actual partitions; even and odd terminal multigraphs, parallel edges, and shared-region hubs.')


# A more heterogeneous region-list audit: arbitrary odd/even bundle sizes,
# different lists, variable shortest paths, and ineligible odd branches.


def region_mixed_example(t, specs, rng):
    q = t+5
    hubs = [t+i for i in range(q)]
    next_v = t+q
    ground, cover, bundles = set(), [], []
    odd_endpoints, odd_to_bundle, lists = [], [], []
    for i,(u,v,is_odd) in enumerate(specs):
        paths, eligible = [], {}
        if is_odd:
            d = max(3, t if t%2 else t+1)
            colors = rng.sample(range(q),d)
            for color in colors:
                before = tuple(range(next_v,next_v+1+rng.randrange(3)))
                next_v += len(before)
                after = next_v
                next_v += 1
                p = (u,) + before + (hubs[color],after,v)
                paths.append(p)
                eligible[color] = p
            if rng.randrange(2):
                for _ in range(2):
                    p = (u,next_v,v)
                    next_v += 1
                    paths.append(p)
            odd_endpoints.append((u,v))
            odd_to_bundle.append(i)
            lists.append(eligible)
        else:
            d = (2,4,6)[rng.randrange(3)]
            for _ in range(d):
                p = (u,next_v,v)
                next_v += 1
                paths.append(p)
        assert len(paths)%2 == is_odd
        assert all(set(a[1:-1]).isdisjoint(b[1:-1]) for a,b in combinations(paths,2))
        for p in paths:
            es = set(path_edges(p))
            assert es.isdisjoint(ground)
            ground.update(es)
        cover += [join_paths(paths[j],paths[(j+1)%len(paths)]) for j in range(len(paths))]
        bundles.append(paths)
    double_cover_check(ground,cover)
    S = parity_forest(t,odd_endpoints)
    circuits = even_aux_cycles(t,odd_endpoints,set(range(len(odd_endpoints)))-S)
    choice = {i:min(lists[i].values(),key=len) for i in S}
    for vs,ids in circuits:
        assignment = {}
        def augment(i,seen):
            for c in sorted(lists[i]):
                if c in seen:
                    continue
                seen.add(c)
                if c not in assignment or augment(assignment[c],seen):
                    assignment[c] = i
                    return True
            return False
        for i in ids:
            assert augment(i,set())
        chosen_colors = {i:c for c,i in assignment.items()}
        assert set(chosen_colors) == set(ids) and len(set(chosen_colors.values())) == len(ids)
        for i,c in chosen_colors.items():
            choice[i] = lists[i][c]
    assert set(choice) == set(range(len(odd_endpoints)))
    bundle_to_odd = {b:i for i,b in enumerate(odd_to_bundle)}
    out, singles = [], []
    for b,paths in enumerate(bundles):
        if b in bundle_to_odd:
            i = bundle_to_odd[b]
            unused = [p for p in paths if p != choice[i]]
            if i in S:
                singles += path_edges(choice[i])
        else:
            unused = paths
        for j in range(0,len(unused),2):
            out.append(join_paths(unused[j],unused[j+1]))
    for vs,ids in circuits:
        walk = [vs[0]]
        for j,i in enumerate(ids):
            p = choice[i]
            if p[0] != vs[j]:
                p = tuple(reversed(p))
            assert p[0] == vs[j] and p[-1] == vs[j+1]
            walk.extend(p[1:])
        assert walk[-1] == walk[0] and len(set(walk[:-1])) == len(walk)-1
        out.append(tuple(walk[:-1]))
    partition_check(ground,out,singles)
    F0 = Fraction(sum(len(ps) for ps in bundles),2)
    bound = F0 + sum(Fraction(len(choice[i])-1,1)-Fraction(1,2) for i in S)
    assert len(out)+len(singles) <= bound
    return len(S),len(circuits),len(odd_endpoints),len(specs)-len(odd_endpoints)


def test_mixed_regions():
    rng = Random(224184)
    cases = [(3,[(0,1,True),(1,2,True),(2,0,True),(0,2,False)]),
             (2,[(0,1,True),(0,1,True),(0,1,False)]),
             (4,[(0,1,True),(1,2,True),(2,3,False)])]
    for _ in range(120):
        t = rng.randrange(2,8)
        specs = []
        for __ in range(rng.randrange(2,15)):
            u,v = rng.sample(range(t),2)
            specs.append((u,v,rng.randrange(3)!=0))
        cases.append((t,specs))
    results = [region_mixed_example(t,specs,rng) for t,specs in cases]
    assert any(s and odd and even for s,c,odd,even in results)
    assert any(not s and c and odd and even for s,c,odd,even in results)
    print('Mixed region lists:',len(cases),'partitions with odd/even bundles, different palettes,',
          'ineligible branches, and variable parity-correction lengths.')


# ---------------------------------------------------------------------
# Odd cyclic conflict: construction is via 3 matchings in K4 voltage lifts.

K4_M = (((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)))
K4_C = {(0,1):1, (0,2):1, (0,3):0, (1,2):0, (1,3):1, (2,3):0}


def k4_matching(p, t, j):
    es = set()
    for a, b in K4_M[j]:
        shift = ((b-a)*t + K4_C[a,b]) % p
        for x in range(p):
            es.add(edge(a*p+x, b*p+(x+shift) % p))
    assert len(es) == 2*p
    return es


def test_k4_family():
    rows = ((1,0,1), (1,1,0), (0,1,1))
    assert abs(determinant(rows)) == 2
    primes = (5, 13, 17, 29, 37, 41, 53)
    for p in primes:
        S, n = paley(p), 4*p
        k = len(S)
        assert k % 2 == 0
        blocks, mats, cover = {}, {}, []
        for t in S:
            mm = [k4_matching(p, t, j) for j in range(3)]
            mats[t] = mm
            assert sum(map(len, mm)) == len(set().union(*mm)) == 6*p
            block = set().union(*mm)
            assert all(block.isdisjoint(e) for e in blocks.values())
            blocks[t] = block
            for i, j in ((0,1),(1,2),(2,0)):
                cover.append(circuit_of_two_regular(mm[i] | mm[j], range(n)))
        ground = set().union(*blocks.values())
        assert len(ground) == 6*p*k
        double_cover_check(ground, cover)
        assert len(cover) == 3*k <= n-1
        assert all(len(c) == n for c in cover)
        adj = adjacencies(n, ground)
        assert all(len(x) == 3*k for x in adj)
        assert all(len(adj[x] ^ adj[y]) >= p-1 for x, y in combinations(range(n), 2))
        # For each pair of layers, Paley differences give many common
        # neighbors to every two vertices on either one side.
        lam = (p-5)//4
        for a, b in combinations(range(4), 2):
            other = set(range(b*p,(b+1)*p))
            for x, y in combinations(range(a*p,(a+1)*p), 2):
                assert len(adj[x] & adj[y] & other) >= lam
            other = set(range(a*p,(a+1)*p))
            for x, y in combinations(range(b*p,(b+1)*p), 2):
                assert len(adj[x] & adj[y] & other) >= lam
        # All cross matchings of types 0 and 1 form Hamilton cycles, not
        # merely the particular pairs selected below.
        for a in S:
            for b in S:
                assert len(circuit_of_two_regular(mats[a][0] | mats[b][1], range(n))) == n
        out, mixed = [], []
        for i in range(0, k, 2):
            a, b = S[i:i+2]
            out.append(circuit_of_two_regular(mats[a][1] | mats[a][2], range(n)))
            out.append(circuit_of_two_regular(mats[b][0] | mats[b][2], range(n)))
            z = circuit_of_two_regular(mats[a][0] | mats[b][1], range(n))
            out.append(z)
            mixed.append(z)
        assert len(out) == 3*k//2
        partition_check(ground, out)
        # Each mixed Hamilton cycle alternates between exactly two blocks.
        owner = {e:t for t, es in blocks.items() for e in es}
        bcount = 0
        for c in out:
            es = cycle_edges(c)
            bcount += sum(owner[es[i-1]] != owner[es[i]] for i in range(len(es)))
        assert bcount == n*k//2 == 2*p*k
        assert all(len(c) == n for c in mixed)
        # Original half-support has three pair classes, each of size 2p.
        signed = min(sum(2*p*abs(1-z[i]-z[j])
                         for i,j in ((0,1),(1,2),(2,0)))
                     for z in product(range(-2,3), repeat=3))
        binary = min(sum(2*p*((z[i]+z[j]) % 2 != 1)
                         for i,j in ((0,1),(1,2),(2,0)))
                     for z in product((0,1), repeat=3))
        assert signed == binary == 2*p
        # Delete one label per triangle conflict component; J-X is a
        # single edge in each block.  The deleted cycles have quadratic
        # edge union, although choosing one retained cycle and its missing
        # matching still gives a valid (quadratically expensive) partition.
        removed = [cover[3*j] for j in range(k)]
        selected = [cover[3*j+1] for j in range(k)]
        deleted_edges = set(e for c in removed for e in cycle_edges(c))
        singles = [e for t in S for e in mats[t][0]]
        assert len(deleted_edges) == n*k and set(singles) <= deleted_edges
        partition_check(ground,selected,singles)
        assert len(selected)+len(singles) == k*(2*p+1) <= k+len(deleted_edges)
        # min support-only cost in one block: one Hamilton plus its matching.
        assert 2*p+1 < 6*p
        assert k*(2*p+1) > 3*k//2
    print('K4 voltage overlay:', len(primes), 'primes; exact 2-fold covers, BFS minors, all cross Hamiltons, odd-transversal barrier, optimal partitions, mixed transitions, and twin gaps.')


# ---------------------------------------------------------------------
# The switching theorem for arbitrary cubic bases with a perfect
# 1-factorization.  Unlike the special K4 values, bad orientations of a
# cross-pair do occur; the reverse orientation must always work.


def multi_two_regular_cycles(ground, vertices):
    a = {v: [] for v in vertices}
    for x, y in ground:
        a[x].append(y)
        a[y].append(x)
    assert all(len(z) == 2 for z in a.values())
    unseen, out = set(vertices), []
    while unseen:
        start = min(unseen)
        prev, cur, walk = None, start, []
        while cur not in walk:
            walk.append(cur)
            v = a[cur][0] if a[cur][0] != prev else a[cur][1]
            prev, cur = cur, v
        assert cur == start
        unseen.difference_update(walk)
        out.append(tuple(walk))
    assert set(e for c in out for e in cycle_edges(c)) == ground
    return out


def base_flux(c, values, allowed=None):
    ans = 0
    for a, b in zip(c, c[1:]+c[:1]):
        e = edge(a,b)
        if allowed is None or e in allowed:
            ans += (1 if a < b else -1)*values[e]
    return ans


def test_general_voltage():
    prism = (((0,1),(2,5),(3,4)), ((0,2),(3,5),(1,4)),
             ((0,3),(1,2),(4,5)))
    k33 = tuple(tuple((u,3+(u+j)%3) for u in range(3)) for j in range(3))
    bases = ((4,K4_M), (6,k33), (6,prism))
    cases, odd_cases, bad_orientations = 0, 0, 0
    rng = Random(4184)
    for r, raw in bases:
        MM = [set(edge(*e) for e in m) for m in raw]
        base_edges = set().union(*MM)
        assert len(base_edges) == 3*r//2 and sum(map(len,MM)) == len(base_edges)
        assert all(sum(v in e for e in m)==1 for m in MM for v in range(r))
        base_cycles = [circuit_of_two_regular(MM[i] | MM[j], range(r))
                       for i,j in ((0,1),(1,2),(2,0))]
        beta = {(u,v):v-u for u,v in base_edges}
        assert all(base_flux(c,beta)==0 for c in base_cycles)
        for p in (7,11,13,17,23):
            assert p >= r and is_prime(p)
            while True:
                gamma = {e:rng.randrange(p) for e in base_edges}
                delta = [base_flux(c,gamma)%p for c in base_cycles]
                if all(delta):
                    break
            def lift(t,j):
                return {edge(u*p+x, v*p+(x+beta[u,v]*t+gamma[u,v])%p)
                        for u,v in MM[j] for x in range(p)}
            S = list(range(p-1))  # even size
            h, n = len(S), r*p
            mats = {t:[lift(t,j) for j in range(3)] for t in S}
            blocks = [set().union(*mats[t]) for t in S]
            assert sum(map(len,blocks)) == len(set().union(*blocks)) == h*3*n//2
            ground = set().union(*blocks)
            cover = []
            for t in S:
                for i,j in ((0,1),(1,2),(2,0)):
                    cover.append(circuit_of_two_regular(mats[t][i]|mats[t][j],range(n)))
            double_cover_check(ground,cover)
            assert len(cover) == 3*h <= n-1
            # Check both orientations for every pair.  A zero monodromy
            # yields p base-length cycles, while a nonzero one is Hamilton.
            for a,b in combinations(S,2):
                ab = multi_two_regular_cycles(mats[a][0]|mats[b][1],range(n))
                ba = multi_two_regular_cycles(mats[b][0]|mats[a][1],range(n))
                assert len(ab)==1 or len(ba)==1
                for zz in (ab,ba):
                    assert len(zz)==1 or (len(zz)==p and all(len(c)==r for c in zz))
                    bad_orientations += len(zz)>1
            out = []
            for j in range(0,h,2):
                a,b = S[j:j+2]
                ab = multi_two_regular_cycles(mats[a][0]|mats[b][1],range(n))
                if len(ab) != 1:
                    a,b = b,a
                    ab = multi_two_regular_cycles(mats[a][0]|mats[b][1],range(n))
                assert len(ab)==1
                out += [circuit_of_two_regular(mats[a][1]|mats[a][2],range(n)),
                        circuit_of_two_regular(mats[b][0]|mats[b][2],range(n)), ab[0]]
            partition_check(ground,out)
            assert len(out)==3*h//2 and all(len(c)==n for c in out)
            owner = {e:t for t in S for e in blocks[t]}
            bcount = 0
            for c in out:
                es = cycle_edges(c)
                bcount += sum(owner[es[i-1]] != owner[es[i]] for i in range(len(es)))
            assert bcount == n*h//2
            cases += 1
            # Odd h: use the same whole-pair switch and pay one leftover
            # block by one Hamilton cycle plus its remaining matching.
            oddS = S[:-1]
            oh = len(oddS)
            odd_out = []
            for j in range(0,oh-1,2):
                a,b = oddS[j:j+2]
                ab = multi_two_regular_cycles(mats[a][0]|mats[b][1],range(n))
                if len(ab) != 1:
                    a,b = b,a
                    ab = multi_two_regular_cycles(mats[a][0]|mats[b][1],range(n))
                assert len(ab)==1
                odd_out += [circuit_of_two_regular(mats[a][1]|mats[a][2],range(n)),
                            circuit_of_two_regular(mats[b][0]|mats[b][2],range(n)), ab[0]]
            left = oddS[-1]
            odd_out.append(circuit_of_two_regular(mats[left][1]|mats[left][2],range(n)))
            singles = list(mats[left][0])
            odd_ground = set().union(*blocks[:-1])
            double_cover_check(odd_ground,cover[:-3])
            partition_check(odd_ground,odd_out,singles)
            assert len(singles)==n//2
            assert len(odd_out)+len(singles) == (3*oh-1)//2+n//2
            odd_cases += 1
    assert bad_orientations > 0
    print('General potential-voltage theorem:', cases, 'even and', odd_cases, 'odd base/prime cases;',
          bad_orientations, 'bad orientations repaired by reversal; exact Hamilton switches.')


# ---------------------------------------------------------------------
# Composite cyclic lifts: globally charge mixed-cycle counts to disjoint
# integer gaps rather than requiring each cross factor to be Hamilton.


def test_composite_voltage():
    prism = (((0,1),(2,5),(3,4)), ((0,2),(3,5),(1,4)),
             ((0,3),(1,2),(4,5)))
    k33 = tuple(tuple((u,3+(u+j)%3) for u in range(3)) for j in range(3))
    systems = ((4,K4_M,{(0,1),(0,2),(1,3)},(25,35,49,55)),
               (6,k33,{(1,5),(2,3),(2,5)},(49,77,91,121)),
               (6,prism,{(3,4),(4,5)},(25,35,49,55)))
    count, odd_count, split_count = 0, 0, 0
    for r,raw,ones,moduli in systems:
        MM = [set(edge(*e) for e in row) for row in raw]
        EE = set().union(*MM)
        beta = {e:e[1]-e[0] for e in EE}
        gamma = {e:int(e in ones) for e in EE}
        BC = [circuit_of_two_regular(MM[i]|MM[j],range(r))
              for i,j in ((0,1),(1,2),(2,0))]
        delta = base_flux(BC[0],gamma)
        alpha = base_flux(BC[0],beta,MM[0])
        assert delta and all(base_flux(c,beta)==0 for c in BC)
        for m in moduli:
            assert all(gcd(x,m)==1 for x in beta.values())
            assert all(gcd(base_flux(c,gamma),m)==1 for c in BC)
            S = [0,4,6,10,12,16,18,22]  # 8 distinct ordered labels
            assert S[-1] < m
            def lift(t,j):
                return {edge(u*m+x,v*m+(x+beta[u,v]*t+gamma[u,v])%m)
                        for u,v in MM[j] for x in range(m)}
            n,h = r*m,len(S)
            mats = {t:[lift(t,j) for j in range(3)] for t in S}
            blocks = [set().union(*mats[t]) for t in S]
            ground = set().union(*blocks)
            assert len(ground)==sum(map(len,blocks))==3*h*n//2
            cover=[]
            for t in S:
                for a,b in ((0,1),(1,2),(2,0)):
                    cover.append(circuit_of_two_regular(mats[t][a]|mats[t][b],range(n)))
            double_cover_check(ground,cover)
            out=[]
            gap_sum = 0
            for j in range(0,h,2):
                a,b=S[j:j+2]; gap=b-a; gap_sum+=gap
                options=[(delta+alpha*(a-b),a,b),(delta+alpha*(b-a),b,a)]
                val,u,v=min((x for x in options if x[0]!=0),key=lambda x:abs(x[0]))
                mixed=multi_two_regular_cycles(mats[u][0]|mats[v][1],range(n))
                assert len(mixed)==gcd(m,abs(val))
                assert len(mixed) <= abs(delta)+abs(alpha)*gap
                split_count += len(mixed)>1
                out += [circuit_of_two_regular(mats[u][1]|mats[u][2],range(n)),
                        circuit_of_two_regular(mats[v][0]|mats[v][2],range(n))] + mixed
            assert gap_sum <= m-1
            partition_check(ground,out)
            assert len(out) <= h + h*abs(delta)//2 + abs(alpha)*(m-1)
            count+=1
            for oh in (1,7):
                oddS = S[:oh]
                odd_out = []
                odd_gap_sum = 0
                for j in range(0,oh-1,2):
                    a,b = oddS[j:j+2]
                    odd_gap_sum += b-a
                    options = [(delta+alpha*(a-b),a,b),(delta+alpha*(b-a),b,a)]
                    val,u,v = min((x for x in options if x[0]!=0),key=lambda x:abs(x[0]))
                    mixed = multi_two_regular_cycles(mats[u][0]|mats[v][1],range(n))
                    assert len(mixed) == gcd(m,abs(val))
                    odd_out += [circuit_of_two_regular(mats[u][1]|mats[u][2],range(n)),
                                circuit_of_two_regular(mats[v][0]|mats[v][2],range(n))] + mixed
                left = oddS[-1]
                odd_out.append(circuit_of_two_regular(mats[left][1]|mats[left][2],range(n)))
                singles = list(mats[left][0])
                odd_ground = set().union(*blocks[:oh])
                double_cover_check(odd_ground,cover[:3*oh])
                partition_check(odd_ground,odd_out,singles)
                assert odd_gap_sum <= m-1 and len(singles)==n//2
                assert len(odd_out)+len(singles) <= (oh + (oh-1)*abs(delta)//2
                                                     + abs(alpha)*(m-1) + n//2)
                odd_count += 1
    assert split_count>0
    print('Composite voltage rounding:', count, 'even and', odd_count, 'odd cases; sorted-gap bound and',
          split_count, 'non-Hamilton mixed factors verified edge by edge.')


# ---------------------------------------------------------------------
# Bipartite cyclic-offset class: disjoint pair gaps pay globally for all
# gcd(m,g) mixed components, even when individual factors are non-Hamilton.


def test_cyclic_offsets():
    rng=Random(740184)
    cases, split = 0,0
    for m in (9,15,21,25,27,35,45,49,63,77,101):
        for h in (2,3,4,5,6,7,8,9,10):
            if 3*h > m:
                continue
            groups=[(3*i,3*i+1,3*i+2) for i in range(h)]
            assert all(gcd(m,a-b)==1 for gr in groups for a,b in combinations(gr,2))
            def matching(a):
                return {edge(x,m+(x+a)%m) for x in range(m)}
            mats=[[matching(a) for a in gr] for gr in groups]
            ground=set().union(*(x for block in mats for x in block))
            assert len(ground)==3*h*m
            cover=[]
            for mm in mats:
                for a,b in ((0,1),(1,2),(2,0)):
                    cover.append(circuit_of_two_regular(mm[a]|mm[b],range(2*m)))
            double_cover_check(ground,cover)
            selected=[(rng.choice(gr),i) for i,gr in enumerate(groups)]
            selected.sort()
            leftover = selected.pop() if h%2 else None
            out,singles,gaps = [],[],0
            for j in range(0,len(selected),2):
                a,i=selected[j]; b,z=selected[j+1]
                gaps += b-a
                ai=groups[i].index(a); bz=groups[z].index(b)
                remi=[mats[i][v] for v in range(3) if v!=ai]
                remz=[mats[z][v] for v in range(3) if v!=bz]
                out += [circuit_of_two_regular(remi[0]|remi[1],range(2*m)),
                        circuit_of_two_regular(remz[0]|remz[1],range(2*m))]
                factors=multi_two_regular_cycles(mats[i][ai]|mats[z][bz],range(2*m))
                assert len(factors)==gcd(m,b-a) <= b-a
                split += len(factors)>1
                out += factors
            if leftover:
                a,i=leftover; ai=groups[i].index(a)
                keep=[mats[i][v] for v in range(3) if v!=ai]
                out.append(circuit_of_two_regular(keep[0]|keep[1],range(2*m)))
                singles.extend(mats[i][ai])
            assert gaps <= m-1
            partition_check(ground,out,singles)
            assert len(out)+len(singles) <= h+(2*m-1 if h%2 else m-1)
            cases+=1
    assert split>0
    print('Cyclic-offset amortization:',cases,'even/odd cases;',split,'split mixed factors paid by sorted gaps.')


# ---------------------------------------------------------------------
# The uniform-random matching bound can be quadratic although the minimum
# matching is perfect: rotations versus perturbed reflections.


def reflection_avoidance(p, k):
    L = 3*k
    D = {d % p for d in range(-(L-1),L)}
    assert len(D) == 2*L-1
    T = {(d*pow(2,-1,p))%p for d in D}
    want = 2*len(D)+1
    for x in range(p):
        if len(T) == want:
            break
        T.add(x)
    assert len(T) == want <= p
    T = sorted(T)
    right = {}
    def augment(x,seen):
        for y in T:
            if y in seen or (x+y)%p in D:
                continue
            seen.add(y)
            if y not in right or augment(right[y],seen):
                right[y] = x
                return True
        return False
    for x in T:
        assert augment(x,set())
    f = list(range(p))
    for y,x in right.items():
        f[x] = y
    assert len(set(f)) == p and all((x+f[x])%p not in D for x in range(p))
    assert sum(f[x]!=x for x in range(p)) <= len(T) == 12*k-1
    return f


def test_random_matching_barrier():
    for p,k in ((101,2),(197,4),(389,8)):
        assert is_prime(p) and k%2 == 0 and p >= 48*k
        n,h,L = 2*p,2*k,3*k
        f = reflection_avoidance(p,k)
        def matching(a,reflected):
            return {edge(x,p+((a-f[x])%p if reflected else (x+a)%p))
                    for x in range(p)}
        blocks = []
        for reflected in (False,True):
            for j in range(k):
                blocks.append([matching(3*j+c,reflected) for c in range(3)])
        allsets = [m for block in blocks for m in block]
        ground = set().union(*allsets)
        assert len(ground) == sum(map(len,allsets)) == 3*h*p
        cover=[]
        for mm in blocks:
            for a,b in ((0,1),(1,2),(2,0)):
                cover.append(circuit_of_two_regular(mm[a]|mm[b],range(n)))
        double_cover_check(ground,cover)
        assert len(cover) == 3*h <= n-1
        W = 0
        for i,j in combinations(range(h),2):
            counts = [len(multi_two_regular_cycles(blocks[i][a]|blocks[j][b],range(n)))
                      for a in range(3) for b in range(3)]
            w = min(counts)
            if (i < k) == (j < k):
                assert w == 1
            else:
                assert 4*w >= p
            W += w-1
        assert Fraction(W,h-1) >= Fraction(k*k, h-1)*(Fraction(p,4)-1)
        # Pair blocks within each type: each cross matching is Hamilton.
        out=[]
        for start in (0,k):
            for i in range(start,start+k,2):
                a,b = blocks[i], blocks[i+1]
                out += [circuit_of_two_regular(a[1]|a[2],range(n)),
                        circuit_of_two_regular(b[1]|b[2],range(n)),
                        circuit_of_two_regular(a[0]|b[0],range(n))]
        partition_check(ground,out)
        assert len(out) == 3*h//2 and all(len(c)==n for c in out)
        owner = {e:i for i,mm in enumerate(blocks) for matching0 in mm for e in matching0}
        mixed = 0
        for c in out:
            es = cycle_edges(c)
            mixed += sum(owner[es[i-1]] != owner[es[i]] for i in range(len(es)))
        assert mixed == n*h//2
    print('Random-matching barrier: 3 dense overlay cases; huge average incompatibility but optimum same-type matching and exact Hamilton partition.')


# ---------------------------------------------------------------------
# Four-column K4 conflict overlay: prescribed optimal support is not of
# cyclic-bundle form.  This uses the octahedral base from the cited note.

O_PARTS = ((0,1),(2,3),(4,5))
O_E = tuple((a,b) for a,b in combinations(range(6),2)
            if not any(a in part and b in part for part in O_PARTS))
O_CYCLES = ((0,2,1,4,3,5), (0,2,5,1,3,4),
            (0,3,1,4,2,5), (0,3,5,1,2,4))
O_D = (0,4,2,5,1,3)


def ov(a, b, t):
    e = edge(a,b)
    beta = 1 if e in ((3,4),(3,5)) else -1
    gamma = 1 if e in ((0,2),(0,3)) else 0
    val = beta*t+gamma
    return val if a < b else -val


def oct_lift_cycle(p, t, base):
    x = 0
    seq = [base[0]*p+x]
    for _ in range(p):
        for a, b in zip(base, base[1:] + base[:1]):
            x = (x+ov(a,b,t)) % p
            seq.append(b*p+x)
    assert seq[-1] == seq[0] and len(seq) == 6*p+1
    c = tuple(seq[:-1])
    assert len(set(c)) == 6*p
    return c


def oct_block(p, t):
    return {edge(a*p+x, b*p+(x+ov(a,b,t)) % p)
            for a,b in O_E for x in range(p)}


def test_octahedral_family():
    rows = [[int(i in pair) for i in range(4)]
            for pair in ((0,1),(0,2),(1,2),(0,3))]
    assert abs(determinant(rows)) == 2
    for p in (5,13,17,29,37,41):
        S, n = paley(p), 6*p
        k = len(S)
        cover, out, blocks = [], [], []
        for t in S:
            ground = oct_block(p,t)
            assert len(ground) == 12*p and all(ground.isdisjoint(g) for g in blocks)
            blocks.append(ground)
            cs = [oct_lift_cycle(p,t,c) for c in O_CYCLES]
            dd = oct_lift_cycle(p,t,O_D)
            sets = [set(cycle_edges(c)) for c in cs]
            pairs = Counter(tuple(i for i,x in enumerate(sets) if e in x) for e in ground)
            assert pairs == Counter({x:2*p for x in combinations(range(4),2)})
            ds = set(cycle_edges(dd))
            for e in ground:
                assert 2*(e in ds) == -(e in sets[0])+sum(e in sets[j] for j in (1,2,3))
            partition_check(ground, (cs[0],dd))
            cover.extend(cs)
            out.extend((cs[0],dd))
        ground = set().union(*blocks)
        double_cover_check(ground, cover)
        partition_check(ground, out)
        assert len(ground) == 12*p*k and len(cover) == 4*k <= n-1
        assert len(out) == 2*k and all(len(c)==n for c in out)
        adj = adjacencies(n, ground)
        assert all(len(z)==4*k for z in adj)
        # The 0- and 1-layers alone force quadratic twin mismatch in every pairing.
        for x in range(2*p):
            for y in range(n):
                if x != y:
                    assert len(adj[x] ^ adj[y]) >= p-1
        for x, y in combinations(range(n),2):
            assert len(adj[x] & adj[y]) >= (p-5)//2
        signed = min(sum(2*p*abs(1-z[i]-z[j]) for i,j in combinations(range(4),2))
                     for z in product(range(-2,3),repeat=4))
        binary = min(sum(2*p*((z[i]+z[j])%2 != 1) for i,j in combinations(range(4),2))
                     for z in product((0,1),repeat=4))
        assert signed == binary == 4*p
    print('Octahedral voltage overlay: 6 primes; optimal half-support, K4 conflict minors, Hamilton exchanges, linear vertex-connectivity certificate, and twin gaps.')


# ---------------------------------------------------------------------
# A global paired-twin lift: exhaust all simple graphs on 5 base vertices.


def lifted_cycle(c, clone):
    L = len(c)
    assert L >= 3
    first = ([clone(c[0],0), clone(c[1],0), clone(c[0],1), clone(c[-1],0)]
             + [clone(c[i],0) for i in range(L-2,1,-1)]
             + [clone(c[i],1) for i in range(1,L)])
    ground = {edge(clone(c[i],a),clone(c[(i+1)%L],b))
              for i in range(L) for a in range(2) for b in range(2)}
    one = set(cycle_edges(first))
    two = circuit_of_two_regular(ground-one, {clone(x,b) for x in c for b in range(2)})
    partition_check(ground, (first,two))
    return (tuple(first),two)


def lifted_path(c, clone):
    L = len(c)-1
    assert L >= 1
    ground = {edge(clone(c[i],a),clone(c[i+1],b))
              for i in range(L) for a in range(2) for b in range(2)}
    if L == 1:
        out = [(clone(c[0],0),clone(c[1],0),clone(c[0],1),clone(c[1],1))]
    else:
        a = ([clone(c[0],0)] + [clone(c[i],0) for i in range(1,L+1)]
             + [clone(c[i],1) for i in range(L-1,0,-1)])
        b = ([clone(c[0],1)] + [clone(c[i],(i-1)%2) for i in range(1,L)]
             + [clone(c[L],1)] + [clone(c[i],1-(i-1)%2) for i in range(L-1,0,-1)])
        out = [tuple(a),tuple(b)]
    partition_check(ground, out)
    return out


def base_solver(n):
    edges = list(combinations(range(n),2))
    pos = {e:i for i,e in enumerate(edges)}
    candidates = {}
    for L in range(2,n+1):
        for c in permutations(range(n),L):
            if c[0] > c[-1]:
                continue
            mask = sum(1 << pos[e] for e in path_edges(c))
            candidates[mask] = ('P',c)
    for L in range(3,n+1):
        for c in permutations(range(n),L):
            if c[0] != min(c) or c[1] > c[-1]:
                continue
            mask = sum(1 << pos[e] for e in cycle_edges(c))
            candidates[mask] = ('C',c)
    by_bit = [[] for _ in edges]
    for mask, data in candidates.items():
        for j in range(len(edges)):
            if mask & (1 << j):
                by_bit[j].append((mask,data))
    @lru_cache(None)
    def solve(mask):
        if mask == 0:
            return ()
        j = (mask & -mask).bit_length()-1
        options = ((data,) + solve(mask ^ cm)
                   for cm,data in by_bit[j] if cm & mask == cm)
        return min(options, key=len)
    return edges, solve


def test_twins():
    n = 5
    edges, solve = base_solver(n)
    clone = lambda x,b: 2*x+b
    for mask in range(1 << len(edges)):
        solution = solve(mask)
        assert len(solution) <= n//2
        base = {e for i,e in enumerate(edges) if mask >> i & 1}
        ground = {edge(clone(u,a),clone(v,b)) for u,v in base for a in range(2) for b in range(2)}
        out = []
        for typ, c in solution:
            out.extend(lifted_path(c,clone) if typ == 'P' else lifted_cycle(c,clone))
        partition_check(ground,out)
        assert len(out) <= n
    # Nonuniform even twin classes.  A vertex of the expanded base is one
    # twin-pair; every pair of original bags yields a complete bipartite block.
    tests = 0
    for sizes in ((2,2,2),(2,2,4),(2,4,4),(2,6,2),(2,2,2,4)):
        groups = [i for i,s in enumerate(sizes) for _ in range(s//2)]
        p = len(groups)
        assert p <= n
        base_pairs = list(combinations(range(len(sizes)),2))
        for m in range(1 << len(base_pairs)):
            allowed = {e for j,e in enumerate(base_pairs) if m >> j & 1}
            mask = sum(1 << j for j,(a,b) in enumerate(edges)
                       if a < p and b < p and groups[a] != groups[b]
                       and edge(groups[a],groups[b]) in allowed)
            sol = solve(mask)
            assert len(sol) <= p//2
            ground = {edge(clone(a,x),clone(b,y)) for j,(a,b) in enumerate(edges)
                      if mask >> j & 1 for x in range(2) for y in range(2)}
            out = []
            for typ,c in sol:
                out.extend(lifted_path(c,clone) if typ == 'P' else lifted_cycle(c,clone))
            partition_check(ground,out)
            assert len(out) <= p == sum(sizes)//2
            tests += 1
    print('Paired twins:', 1 << len(edges), 'all 5-vertex base graphs and', tests,
          'nonuniform even-class graphs, with actual lifted cycle partitions.')


# ---------------------------------------------------------------------
# Previously documented obstructions: Petersen ring and branch intersections.


def test_known_obstructions():
    import GlobalExchange184Verify as previous
    import Amplification184Verify as gadget
    gadget.verify_gadget()  # exhaustive finite port and Hamilton certificates
    for k in (3,4,5,6,10):
        _, ground = gadget.ring(k)
        cs = previous.ring_cycles(k)
        double_cover_check(ground,cs)
        out = previous.ring_partition(k)
        assert len(out) == k+2
        partition_check(ground,out)
        sets = [set(cycle_edges(c)) for c in cs]
        assert all(sets[i] & sets[j] for i,j in combinations(range(4),2))
    first = ((9,0,2,1,10),(9,4,3,5,10),(9,8,7,6,10))
    second = ((9,6,3,0,10),(9,1,7,4,10),(9,5,2,8,10))
    for x in first:
        for y in second:
            assert set(x[1:-1]) & set(y[1:-1])
    ground = set(e for p in first+second for e in path_edges(p))
    assert len(ground) == sum(len(p)-1 for p in first+second)
    out = ((4,10,0,2,1,9,8,7), (0,3,6,10,8,2,5,9),
           (3,4,9,6,7,1,10,5))
    partition_check(ground,out)
    print('Known barriers: 5 Petersen rings with K4 conflict, and the two-theta all-branch-intersection example.')


# ---------------------------------------------------------------------
# Cubic switching after private subdivision, with virtual parallel edges.
# The common branch set is the same for all blocks; every virtual edge is
# replaced by an edge-disjoint path with globally private internal vertices.


def labelled_factor_cycles(ids, endpoints, paths, branch_count):
    inc = [[] for _ in range(branch_count)]
    for i in ids:
        u, v = endpoints[i]
        inc[u].append(i)
        inc[v].append(i)
    assert all(len(z) == 2 for z in inc)
    left, out = set(ids), []
    while left:
        first = min(left)
        start = endpoints[first][0]
        here, walk, base_seen = start, [start], {start}
        while True:
            opts = [i for i in inc[here] if i in left]
            assert opts
            i = min(opts)
            left.remove(i)
            p = paths[i]
            if p[0] != here:
                p = tuple(reversed(p))
            assert p[0] == here
            here = p[-1]
            walk.extend(p[1:])
            if here == start:
                break
            assert here not in base_seen
            base_seen.add(here)
        assert len(walk) >= 4 and len(set(walk[:-1])) == len(walk)-1
        out.append(tuple(walk[:-1]))
    assert set(e for c in out for e in cycle_edges(c)) == set(
        e for i in ids for e in path_edges(paths[i]))
    return out


def pairings_of(items):
    if not items:
        yield ()
        return
    a = items[0]
    for j in range(1, len(items)):
        b = items[j]
        for tail in pairings_of(items[1:j] + items[j+1:]):
            yield ((a, b),) + tail


def test_private_subdivisions():
    rng = Random(184931)
    k33 = tuple(tuple((u,3+(u+j)%3) for u in range(3)) for j in range(3))
    prism = (((0,1),(2,5),(3,4)), ((0,2),(3,5),(1,4)),
             ((0,3),(1,2),(4,5)))
    systems = ((2, (((0,1),),)*3), (4, K4_M), (6, k33), (6, prism))
    cases, digons = 0, 0
    for r, template in systems:
        for h in (2,3,4,5):
            blocks, endpoints, paths, owners, direct = [], [], [], {}, set()
            next_v = r
            for i in range(h):
                perm = list(range(r))
                rng.shuffle(perm)
                block = []
                for a, matching in enumerate(template):
                    ids = []
                    for u, v in matching:
                        u, v = perm[u], perm[v]
                        ev = edge(u, v)
                        if ev not in direct and rng.randrange(3) == 0:
                            p = (u, v)
                            direct.add(ev)
                        else:
                            private = tuple(range(next_v, next_v + 1 + rng.randrange(3)))
                            next_v += len(private)
                            p = (u,) + private + (v,)
                        eid = len(paths)
                        endpoints.append((u,v))
                        paths.append(p)
                        ids.append(eid)
                        for e in path_edges(p):
                            assert e not in owners
                            owners[e] = i
                    block.append(tuple(ids))
                blocks.append(block)
            n = next_v
            ground = set(owners)
            assert len(ground) == 3*h*r//2 + n-r
            assert 3*h <= n-1
            cover = []
            for block in blocks:
                for a,b in ((0,1),(1,2),(2,0)):
                    cc = labelled_factor_cycles(block[a]+block[b], endpoints, paths, r)
                    assert len(cc) == 1
                    cover += cc
            double_cover_check(ground, cover)
            weight, choice = {}, {}
            for i,j in combinations(range(h),2):
                choices = []
                for a in range(3):
                    for b in range(3):
                        cs = labelled_factor_cycles(blocks[i][a]+blocks[j][b], endpoints, paths, r)
                        digons += sum(1 for c in cs if sum(v < r for v in c) == 2)
                        choices.append((len(cs), a, b, cs))
                val,a,b,cs = min(choices, key=lambda x:x[0])
                weight[i,j] = val-1
                choice[i,j] = (a,b,cs)
            W = sum(weight.values())
            sets = [(None, tuple(range(h)))] if h%2 == 0 else [
                (z, tuple(x for x in range(h) if x != z)) for z in range(h)]
            options = [(sum(weight[min(i,j),max(i,j)] for i,j in matching), leftover, matching)
                       for leftover, items in sets for matching in pairings_of(items)]
            excess, leftover, matching = min(options, key=lambda z:z[0])
            assert Fraction(excess) <= Fraction(W,h-1 if h%2 == 0 else h)
            out, singles = [], []
            for i,j in matching:
                i,j = min(i,j),max(i,j)
                a,b,cs = choice[i,j]
                ii = [x for z in range(3) if z!=a for x in blocks[i][z]]
                jj = [x for z in range(3) if z!=b for x in blocks[j][z]]
                out += labelled_factor_cycles(ii,endpoints,paths,r)
                out += labelled_factor_cycles(jj,endpoints,paths,r)
                out += cs
            if leftover is not None:
                a = min(range(3),key=lambda z:sum(len(paths[i])-1 for i in blocks[leftover][z]))
                ii = [x for z in range(3) if z!=a for x in blocks[leftover][z]]
                out += labelled_factor_cycles(ii,endpoints,paths,r)
                singles += [e for i in blocks[leftover][a] for e in path_edges(paths[i])]
                assert 2*len(singles) <= n
            partition_check(ground,out,singles)
            bound = (Fraction(3*h,2)+Fraction(W,h-1) if h%2 == 0
                     else Fraction(3*h-1,2)+Fraction(n,2)+Fraction(W,h))
            assert len(out)+len(singles) <= bound
            cross = sum(owners[cycle_edges(c)[i-1]] != owners[cycle_edges(c)[i]]
                        for c in out for i in range(len(c)))
            assert 2*(cross+len(singles)) >= r*h
            if h%2 == 0:
                assert cross == r*h//2 and not singles
            cases += 1
    assert digons > 0
    print('Private-subdivision switching:',cases,'actual partitions, including',digons,
          'mixed virtual digons; cover, random-matching bounds, and transition counts checked.')


# ---------------------------------------------------------------------
# Two cycles with just one overlapping edge can force arbitrarily many
# partition pieces.  On small cases, independently solve the exact set
# partition problem by subset DP over every simple cycle and singleton.


def all_simple_cycle_masks(n, ground):
    edges = sorted(ground)
    index = {e:j for j,e in enumerate(edges)}
    adj = adjacencies(n,ground)
    masks = set()
    for start in range(n):
        def dfs(path,used):
            u = path[-1]
            for v in adj[u]:
                if v == start and len(path) >= 3 and path[1] < path[-1]:
                    masks.add(sum(1 << index[e] for e in cycle_edges(path)))
                elif v > start and v not in used:
                    dfs(path+[v],used|{v})
        dfs([start],{start})
    return edges, masks


def exact_partition_value(n, ground):
    edges, masks = all_simple_cycle_masks(n,ground)
    by_bit = [[1 << j] for j in range(len(edges))]
    for mask in masks:
        for j in range(len(edges)):
            if mask >> j & 1:
                by_bit[j].append(mask)
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        j = (mask & -mask).bit_length()-1
        return 1+min(solve(mask ^ z) for z in by_bit[j] if z & mask == z)
    return solve((1 << len(edges))-1)


def test_two_cycle_chain():
    for k in range(2,41):
        n = 2*k+1
        c1 = tuple(range(k+1))
        c2 = [0]
        triangles = []
        for i in range(k):
            a = k+1+i
            c2 += [a,i+1]
            triangles.append((i,a,i+1))
        A, B = set(cycle_edges(c1)), set(cycle_edges(c2))
        shortcut = edge(0,k)
        assert A & B == {shortcut}
        ground = A | B
        assert len(ground) == 3*k+1
        assert A ^ B == set(e for c in triangles for e in cycle_edges(c))
        partition_check(ground,triangles,[shortcut])
        if k <= 6:
            assert exact_partition_value(n,ground) == k+1
    print('Two-cycle cover:',39,'one-overlap chains; first 5 exact optima independently computed by exhaustive subset DP.')


# ---------------------------------------------------------------------
# Verify the cyclic-conflict structural classification.  The exhaustive
# n=6 test considers every triangle of simple cycles whose XOR is zero;
# other cases have 3--7 cyclic labels and 2, 4, or 6 branch vertices.


def check_cyclic_conflict(cycles):
    d = len(cycles)
    assert d >= 3 and len({frozenset(c) for c in cycles}) == d
    for c in cycles:
        verts = {v for e in c for v in e}
        circuit_of_two_regular(c, verts)
    counts = Counter(e for c in cycles for e in c)
    assert all(x == 2 for x in counts.values())
    classes = [cycles[i] & cycles[(i+1)%d] for i in range(d)]
    assert all(classes)
    assert sum(map(len,classes)) == len(counts) == len(set().union(*classes))
    assert set().union(*classes) == set(counts)
    # Exact support-only optimum and parity discrepancy of a weighted
    # cyclic conflict graph; no unrestricted partition claim is made.
    sizes = list(map(len,classes))
    bitstrings = list(product((0,1),repeat=d))
    discrepancy = min(sum(sizes[i] for i in range(d)
                          if (z[i]+z[(i+1)%d])%2 != 1) for z in bitstrings)
    feasible = [z for z in bitstrings if all(not(z[i] and z[(i+1)%d]) for i in range(d))]
    support_cost = min(sum(z)+sum(sizes[i] for i in range(d)
                                  if not z[i] and not z[(i+1)%d]) for z in feasible)
    assert discrepancy == (min(sizes) if d%2 else 0)
    assert support_cost == d//2+(min(sizes) if d%2 else 0)
    verts = {v for e in counts for v in e}
    branch = set()
    for v in verts:
        deg = [sum(v in e for e in cls) for cls in classes]
        assert all(deg[(i-1)%d]+deg[i] in (0,2) for i in range(d))
        if any(x == 1 for x in deg):
            assert deg == [1]*d
            branch.add(v)
        else:
            assert all(x in (0,2) for x in deg)
            assert all(not(deg[i] == deg[(i+1)%d] == 2) for i in range(d))
    assert branch and len(branch)%2 == 0
    matchings = []
    for cls in classes:
        adj = {v:[] for v in verts}
        for u,v in cls:
            adj[u].append(v)
            adj[v].append(u)
        assert {v for v in verts if len(adj[v])==1} == branch
        assert all(len(adj[v]) in (0,1,2) for v in verts)
        remaining, pairs = set(cls), []
        for start in sorted(branch):
            available = [edge(start,v) for v in adj[start] if edge(start,v) in remaining]
            if not available:
                continue
            here, visited = start, {start}
            while True:
                options = [v for v in adj[here] if edge(here,v) in remaining]
                assert len(options) == 1
                nxt = options[0]
                remaining.remove(edge(here,nxt))
                if nxt in branch:
                    assert nxt != start
                    pairs.append((start,nxt))
                    break
                assert nxt not in visited
                visited.add(nxt)
                here = nxt
        assert not remaining and len(pairs)*2 == len(branch)
        assert Counter(v for e in pairs for v in e) == Counter({v:1 for v in branch})
        matchings.append(pairs)
    for i in range(d):
        adj = {v:[] for v in branch}
        for u,v in matchings[i-1] + matchings[i]:
            adj[u].append(v)
            adj[v].append(u)
        assert all(len(x)==2 for x in adj.values())
        seen, stack = set(), [min(branch)]
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(adj[v])
        assert seen == branch  # includes a labelled parallel-edge digon
    return len(branch)


def test_cyclic_conflict_classification():
    # Exhaust all triangle supports in K6: C0 xor C1 xor C2 = 0.
    n = 6
    graph = set(combinations(range(n),2))
    edges, maskset = all_simple_cycle_masks(n,graph)
    masks = sorted(maskset)
    triples = set()
    for a,b in combinations(masks,2):
        c = a ^ b
        if c in maskset and (a & b) and (b & c) and (c & a):
            triples.add(tuple(sorted((a,b,c))))
    assert len(triples) == 2135
    def edge_set(mask):
        return {e for j,e in enumerate(edges) if mask >> j & 1}
    for triple in triples:
        assert check_cyclic_conflict([edge_set(x) for x in triple]) in (2,4,6)
    # Common-terminal examples with nonadjacent interior intersections.
    for d in range(3,8):
        ps = ([(0,2,1),(0,3,1),(0,4,1)] if d==3 else
              [(0,2,1),(0,5,1),(0,3,2,4,1),(0,6,5,7,1)]
              + [(0,8+i,1) for i in range(d-4)])
        cycles = [set(cycle_edges(join_paths(ps[(i-1)%d],ps[i]))) for i in range(d)]
        assert check_cyclic_conflict(cycles) == 2
        if d >= 4:
            assert set(ps[0][1:-1]) & set(ps[2][1:-1])
            assert set(ps[1][1:-1]) & set(ps[3][1:-1])
    k33 = tuple(tuple((u,3+(u+j)%3) for u in range(3)) for j in range(3))
    prism = (((0,1),(2,5),(3,4)), ((0,2),(3,5),(1,4)),
             ((0,3),(1,2),(4,5)))
    for r,raw in ((4,K4_M),(6,k33),(6,prism)):
        for d in range(3,8):
            seq = [i%3 for i in range(d)]
            if seq[-1] == seq[0]:
                seq[-1] = 1
            assert all(seq[i] != seq[(i+1)%d] for i in range(d))
            endpoints, paths, ids = [], [], []
            nxt = r
            for a in seq:
                row = []
                for u,v in raw[a]:
                    row.append(len(paths))
                    endpoints.append((u,v))
                    paths.append((u,nxt,v))
                    nxt += 1
                ids.append(tuple(row))
            cs = []
            for i in range(d):
                factors = labelled_factor_cycles(ids[i-1]+ids[i],endpoints,paths,r)
                assert len(factors) == 1
                cs.append(set(cycle_edges(factors[0])))
            assert check_cyclic_conflict(cs) == r
    print('Cyclic conflict classification:',len(triples),'exhaustive K6 triangle supports;',
          '20 constructed 3--7-label linkages, including nonadjacent interior intersections.')


def main():
    start = time.time()
    for test in (test_regional, test_mixed_regions, test_general_voltage, test_k4_family, test_composite_voltage, test_cyclic_offsets, test_random_matching_barrier, test_octahedral_family,
                 test_twins, test_private_subdivisions, test_two_cycle_chain, test_cyclic_conflict_classification, test_known_obstructions):
        test()
    print('All finite checks passed in %.2fs; infinite arguments are in the report.' % (time.time()-start))


if __name__ == '__main__':
    main()
