#!/usr/bin/env python3
"""Finite edge-by-edge checks for SeparatorParity184Independent.md.

Uses only Python's standard library.  These are certificate checks, not
extrapolations to an infinite family or a brute-force counterexample search.
"""
from itertools import combinations
from math import gcd
from random import Random


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(c) == len(set(c)), ('non-simple cycle', c)
    return [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def check_partition(expected, cycles, singletons=()):
    seen = set()
    for c in cycles:
        for e in cycle_edges(c):
            assert e in expected and e not in seen, ('bad cycle edge', e)
            seen.add(e)
    for u, v in singletons:
        e = edge(u, v)
        assert e in expected and e not in seen, ('bad singleton', e)
        seen.add(e)
    assert seen == expected, ('uncovered', len(expected - seen))


def adj_lists(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    return adj


def recover_one_cycle(edges):
    adj = adj_lists(edges)
    assert adj and all(len(a) == 2 for a in adj.values())
    start = next(iter(adj))
    out, prev, cur = [], None, start
    while True:
        assert cur not in out
        out.append(cur)
        a, b = adj[cur]
        nxt = a if a != prev else b
        prev, cur = cur, nxt
        if cur == start:
            break
    assert len(out) == len(adj)
    assert set(cycle_edges(out)) == edges
    return tuple(out)


def path_from_edges(edges):
    adj = adj_lists(edges)
    assert adj and all(len(a) in (1, 2) for a in adj.values())
    ends = [v for v, a in adj.items() if len(a) == 1]
    assert len(ends) == 2
    out, prev, cur = [], None, ends[0]
    while True:
        assert cur not in out
        out.append(cur)
        nxt = [v for v in adj[cur] if v != prev]
        if not nxt:
            break
        assert len(nxt) == 1
        prev, cur = cur, nxt[0]
    assert len(out) == len(adj)
    assert {edge(out[i], out[i+1]) for i in range(len(out)-1)} == edges
    return tuple(out)


def interface(u, v):
    return {edge(2*u+a, 2*v+b) for a in range(2) for b in range(2)}


def path_lift(path):
    assert len(path) >= 2 and len(path) == len(set(path))
    expected = set().union(*(interface(u, v) for u, v in zip(path, path[1:])))
    if len(path) == 2:
        u, v = path
        cycles = [(2*u, 2*v, 2*u+1, 2*v+1)]
    else:
        first = tuple([2*u for u in path] + [2*u+1 for u in reversed(path[1:-1])])
        remain = expected - set(cycle_edges(first))
        cycles = [first, recover_one_cycle(remain)]
    check_partition(expected, cycles)
    return cycles


def base_cycle_lift(base):
    L = len(base)
    assert L >= 3 and len(base) == len(set(base))
    expected = set().union(*(interface(base[i], base[(i+1) % L]) for i in range(L)))
    first = tuple([2*base[0], 2*base[1], 2*base[0]+1]
                  + [2*base[i] for i in range(L-1, 1, -1)]
                  + [2*base[1]+1]
                  + [2*base[i]+1 for i in range(2, L)])
    remain = expected - set(cycle_edges(first))
    cycles = [first, recover_one_cycle(remain)]
    check_partition(expected, cycles)
    return cycles


def test_blocks_and_lifts():
    for z in range(16):
        a, b, c, d = [(z >> i) & 1 for i in range(4)]
        ones = a+b+c+d
        disc = abs(a-b)+abs(c-d)+abs(a-c)+abs(b-d)
        edits = min(ones, 4-ones)
        assert disc <= 2*edits and edits <= disc
        if 0 < ones < 4:
            assert disc >= 2 and 2*ones <= 3*disc
        else:
            assert disc == 0
    for L in range(1, 201):
        cs = path_lift(tuple(range(L+1)))
        assert len(cs) == (1 if L == 1 else 2)
    for L in range(3, 201):
        assert len(base_cycle_lift(tuple(range(L)))) == 2
    print('16 mixed-block types; path lifts through 200 edges; cycle lifts through 200 vertices: OK')


def neighborhoods(n, es):
    out = [set() for _ in range(n)]
    for u, v in es:
        out[u].add(v)
        out[v].add(u)
    return out


def discrepancy(N, u, v):
    return len((N[u] ^ N[v]) - {u, v})


def test_planted_pairings():
    rng = Random(1841201)
    count = 0
    for m in (12, 16, 20, 26):
        for odd in (0, 1):
            for _ in range(12):
                perm = list(range(m))
                rng.shuffle(perm)
                bp = []
                bc = [tuple(perm)]
                base_edges = {edge(perm[i], perm[(i+1) % m]) for i in range(m)}
                for _attempt in range(3):
                    for _ in range(1000):
                        p = list(range(m))
                        rng.shuffle(p)
                        ee = {edge(p[i], p[i+1]) for i in range(m-1)}
                        if not (ee & base_edges):
                            bp.append(tuple(p))
                            base_edges |= ee
                            break
                assert len(bp) + len(bc) <= m//2
                n = 2*m + odd
                es = set()
                for u, v in base_edges:
                    es |= interface(u, v)
                cycles = [c for p in bp for c in path_lift(p)]
                cycles += [c for b in bc for c in base_cycle_lift(b)]
                singles = []
                for i in range(m):
                    if rng.randrange(2):
                        singles.append(edge(2*i, 2*i+1))
                missing = [e for e in combinations(range(m), 2) if e not in base_edges]
                rng.shuffle(missing)
                for u, v in missing[:min(6, len(missing))]:
                    opts = list(interface(u, v))
                    rng.shuffle(opts)
                    singles.extend(opts[:rng.randint(1, 3)])
                if odd:
                    w = 2*m
                    singles.extend(edge(w, v) for v in range(2*m) if rng.randrange(5) == 0)
                assert not (es & set(singles))
                es |= set(singles)
                check_partition(es, cycles, singles)
                N = neighborhoods(n, es)
                D = sum(discrepancy(N, 2*i, 2*i+1) for i in range(m))
                unmatched_edges = sum(w in e for e in es) if odd else 0
                assert 2*(len(cycles)+len(singles)) <= 4*m+3*D+2*unmatched_edges
                edits = 0
                for i, j in combinations(range(m), 2):
                    ones = sum(edge(2*i+a, 2*j+b) in es for a in range(2) for b in range(2))
                    edits += min(ones, 4-ones)
                if odd:
                    edits += sum((w in N[2*i]) != (w in N[2*i+1]) for i in range(m))
                assert D <= 2*edits and edits <= D
                # A fixed pairing's discrepancy changes by at most two per edge edit.
                changed = set(es)
                edits_list = rng.sample(list(combinations(range(n), 2)), 10)
                for e in edits_list:
                    if e in changed:
                        changed.remove(e)
                    else:
                        changed.add(e)
                NN = neighborhoods(n, changed)
                DD = sum(discrepancy(NN, 2*i, 2*i+1) for i in range(m))
                assert abs(D-DD) <= 20
                count += 1
    print(count, 'actual near-twin partitions and discrepancy/edit checks: OK')


def half_graph(s):
    return {edge(i-1, s+j-1) for i in range(1, s+1) for j in range(1, i+1)}


def strict_half_paths(r):
    paths = []
    all_edges = set()
    for k in range(1, r):
        ee = {edge(i-1, r+j-1) for i in range(1, r+1)
              for j in range(1, i) if i+j in (2*k+1, 2*k+2)}
        assert ee and not (ee & all_edges)
        p = path_from_edges(ee)
        if k == r-1:
            assert len(ee) == 1
        else:
            assert len(ee) >= 2
        paths.append(p)
        all_edges |= ee
    expected = {edge(i-1, r+j-1) for i in range(1, r+1) for j in range(1, i)}
    assert all_edges == expected
    return paths


def test_half_graphs():
    for r in list(range(2, 65)) + [96, 128]:
        s = 2*r
        es = half_graph(s)
        paths = strict_half_paths(r)
        cycles = [c for p in paths for c in path_lift(p)]
        singles = [edge(2*i+a, s+2*i+b) for i in range(r)
                   for a in range(2) for b in range(2) if 2*i+b <= 2*i+a]
        assert len(singles) == 3*r and len(cycles) == 2*r-3
        check_partition(es, cycles, singles)
        N = neighborhoods(2*s, es)
        D = sum(discrepancy(N, 2*i, 2*i+1) +
                discrepancy(N, s+2*i, s+2*i+1) for i in range(r))
        assert D == s
        assert all(discrepancy(N, u, v) >= 1 for u, v in combinations(range(2*s), 2))
        odd = sum(len(N[v]) % 2 for v in range(2*s))
        assert odd == s
        # Exact minimum-singleton witness: its boundary is the odd-degree set.
        parity_edges = {edge(0, s), edge(s-1, 2*s-1), edge(s-1, s)}
        parity_edges |= {edge(2*i-2, s+2*i-3) for i in range(2, r+1)}
        assert len(parity_edges) == r+2 and parity_edges <= es
        P = neighborhoods(2*s, parity_edges)
        assert all((len(N[v])-len(P[v])) % 2 == 0 for v in range(2*s))
        assert len(P[s-1]) == len(P[s]) == 2  # A_s and B_1 hubs
    print('65 strict-half partitions, pairing bounds, and exact parity-correction witnesses: OK')


def test_dyadic():
    for h in range(2, 9):
        s = 1 << h
        factors = []
        def visit(lo, hi):
            size = hi-lo
            if size == 1:
                factors.append(({edge(lo, s+lo)}, 1))
                return
            mid = (lo+hi)//2
            factors.append(({edge(i, s+j) for i in range(mid, hi) for j in range(lo, mid)}, mid-lo))
            visit(lo, mid)
            visit(mid, hi)
        visit(0, s)
        seen = set()
        cost = 0
        for ee, side in factors:
            assert not (seen & ee)
            seen |= ee
            cost += side//2 if side > 1 else 1
        assert seen == half_graph(s)
        assert cost == (h-1)*s//4 + 3*s//2
    print('Dyadic factors and exact factor-respecting cost through s=256: OK')


def square_cycles(A, B):
    assert len(A) == len(B) and len(A) % 2 == 0
    b = len(A)
    order = [0] + list(range(b-1, 0, -1))
    return [tuple(v for i in order for v in (A[i], B[(i+shift) % b]))
            for shift in range(0, b, 2)]



def biclique_partition(A, B):
    A, B = list(A), list(B)
    a, b = len(A), len(B)
    cycles, singles, square_mass = [], [], 0
    while A and B:
        r = min(len(A), len(B))
        if len(A) <= len(B):
            X, Y = A, B[:r]
            B = B[r:]
        else:
            X, Y = A[:r], B
            A = A[r:]
        order = [0] + list(range(r-1, 0, -1))
        cycles += [tuple(v for i in order for v in (X[i], Y[(i+shift) % r]))
                   for shift in range(0, r-1, 2)]
        if r % 2:
            singles += [edge(X[i], Y[(i+r-1) % r]) for i in range(r)]
        square_mass += r
    assert square_mass == a+b-gcd(a, b)
    assert 2*(len(cycles)+len(singles)) <= 3*square_mass
    return cycles, singles


def test_sparse_quotient_blowups():
    rng = Random(184451)
    checked = 0
    for forest in (True, False):
        for trial in range(40):
            q = 12 + trial % 13
            sizes = [rng.choice((1, 2, 3, 5, 8, 13, 21)) for _ in range(q)]
            bags, top = [], 0
            for size in sizes:
                bags.append(list(range(top, top+size)))
                top += size
            if forest:
                base = {(rng.randrange(v), v) for v in range(1, q) if rng.randrange(6)}
            else:
                base = {(u, v) for u, v in combinations(range(q), 2) if rng.randrange(5) == 0}
            incoming = [[] for _ in range(q)]
            for u, v in base:
                if (sizes[u], -u) >= (sizes[v], -v):
                    incoming[u].append(v)
                else:
                    incoming[v].append(u)
            cycles, singles = [], []
            for v in range(q):
                B = [x for u in incoming[v] for x in bags[u]]
                if B:
                    cc, ss = biclique_partition(bags[v], B)
                    cycles += cc
                    singles += ss
            actual = {edge(x, y) for u, v in base for x in bags[u] for y in bags[v]}
            check_partition(actual, cycles, singles)
            W = sum(min(sizes[u], sizes[v]) for u, v in base)
            assert 2*(len(cycles)+len(singles)) <= 3*(top+W)
            layer_sum = sum(sum(sizes[u] >= j and sizes[v] >= j for u, v in base)
                            for j in range(1, max(sizes)+1))
            assert W == layer_sum
            if forest:
                assert W <= top-max(sizes)
                assert 2*(len(cycles)+len(singles)) <= 3*(2*top-max(sizes))
            checked += 1
    print(checked, 'arbitrary-size quotient blowup partitions, including 40 forests: OK')

def test_parity_star():
    for t in (2, 4, 6, 8, 10, 12):
        q = t*t
        a, b = 3*q+1, 3*t
        A, B = list(range(a)), list(range(a, a+b))
        groups = [A[:q+1], A[q+1:2*q], A[2*q:]]


        assert list(map(len, groups)) == [q+1, q-1, q+1]
        single = [edge(v, B[j]) for j, group in enumerate(groups) for v in group]
        local_cycles = [(B[0], groups[1][i], B[2], groups[0][i], B[1], groups[2][i])
                        for i in range(q-1)]
        local_cycles += [(B[1], groups[0][q-1], B[2], groups[0][q]),
                         (B[0], groups[2][q-1], B[1], groups[2][q])]
        local_edges = {edge(x, y) for x in A for y in B[:3]}
        check_partition(local_edges, local_cycles, single)
        assert len(single) + len(local_cycles) == 4*q+2 == a+(a+2)//3
        cycles = []
        for j in range(t):
            cycles += square_cycles(A[j*b:(j+1)*b], B)
        singles = [edge(A[-1], y) for y in B]
        full = {edge(x, y) for x in A for y in B}
        check_partition(full, cycles, singles)
        assert len(cycles) + len(singles) == 3*t*t//2+3*t == b+(a-1)//2
        assert t*(4*q+2) == 4*t**3+2*t
    print('Six exact local-vs-global parity-star partitions: OK')


def cube_cycles(d):
    assert d % 2 == 0
    size, mask = 1 << d, (1 << d)-1
    out = []
    for x in range(size):
        if x.bit_count() % 2:
            continue
        y = x ^ mask
        if x > y:
            continue
        p = [x ^ ((1 << j)-1) for j in range(d)]
        q = [y ^ ((1 << j)-1) for j in range(d)]
        out.append(tuple(p+q))
    return out


def walecki(s):
    assert s >= 3 and s % 2 == 1
    k = (s-1)//2
    out = []
    for i in range(k):
        c = [2*k, i]
        for j in range(1, k):
            c.extend(((i-j) % (2*k), (i+j) % (2*k)))
        c.append((i-k) % (2*k))
        out.append(tuple(c))
    return out


def test_cube_product():
    rng = Random(18477)
    for d in (4, 6, 8):
        s, size = d+1, 1 << d
        n = s*size
        cc = cube_cycles(d)
        assert len(cc) == size//4 and all(len(c) == 2*d for c in cc)
        cube = {edge(x, x ^ (1 << j)) for x in range(size) for j in range(d)}
        check_partition(cube, cc)
        kc = walecki(s)
        clique = {edge(i, j) for i, j in combinations(range(s), 2)}
        check_partition(clique, kc)
        ground = {edge(x*s+i, y*s+i) for x, y in cube for i in range(s)}
        ground |= {edge(x*s+i, x*s+j) for x in range(size) for i, j in clique}
        cycles = [tuple(x*s+i for x in c) for i in range(s) for c in cc]
        cycles += [tuple(x*s+i for i in c) for x in range(size) for c in kc]
        check_partition(ground, cycles)
        assert len(cycles) == size*(s-1)//2 + s*size//4
        assert 4*len(cycles) < 3*n
        nb = [0]*n
        for u, v in ground:
            nb[u] |= 1 << v
            nb[v] |= 1 << u
        assert all(bits.bit_count() == 2*d for bits in nb)
        pairs = list(combinations(range(n), 2)) if n <= 512 else [
            tuple(sorted(rng.sample(range(n), 2))) for _ in range(60000)]
        max_common = 0
        for u, v in pairs:
            common = (nb[u] & nb[v]).bit_count()
            adjacent = (nb[u] >> v) & 1
            dist = 4*d-2*common-2*adjacent
            assert common <= d-1 and dist >= 2*d
            max_common = max(max_common, common)
        assert (nb[0] & nb[1]).bit_count() == d-1
        matching = [(x*s+2*j, x*s+2*j+1) for x in range(size) for j in range(d//2)]
        matching += [(x*s+d, (x^3)*s+d) for x in range(size) if x < (x^3)]
        assert len(matching) == n//2 and len({v for e in matching for v in e}) == n
        D = sum(4*d-2*(nb[u] & nb[v]).bit_count()-2*((nb[u] >> v) & 1)
                for u, v in matching)
        assert d*n <= D < (d+1)*n
        print('Product d=%d: n=%d, cycles=%d, D/n=%.4f, checked max codegree=%d'
              % (d, n, len(cycles), D/n, max_common))


def main():
    test_blocks_and_lifts()
    test_planted_pairings()
    test_half_graphs()
    test_dyadic()
    test_sparse_quotient_blowups()
    test_parity_star()
    test_cube_product()
    print('All certificate checks passed.')


if __name__ == '__main__':
    main()
