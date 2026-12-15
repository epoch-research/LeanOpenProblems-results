#!/usr/bin/env python3
"""Finite certificates for FactorSwitchGlobal184Research.md.

Only the standard library is used.  The parametric theorems are proved in
that note; these checks independently trace permutations, actual edge
ownership, globally completed switches, and exact small palette optima.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm
import argparse
import random
import sys
import time


def construction_parameters(t):
    assert t >= 4
    L = lcm(*(2**j - 1 for j in range(1, t)))
    p = 12 * L + 1
    slopes = [2**j for j in range(t)]
    assert p > 100 and p % 12 == 1
    assert all((p - 1) % (6 * (2**j - 1)) == 0 for j in range(1, t))
    assert all(gcd(6 * (a - b), p) == 1 for a, b in combinations(slopes, 2))
    return p, slopes


def oriented_triangle_factor(p, a):
    """Return the outgoing permutation of factor a on 3p vertices."""
    n = 3 * p
    sigma = [-1] * n
    flipped = {(-2 * a) % p, a % p}
    assert len(flipped) == 2
    for x in range(p):
        A, B, C = x, p + (x + a) % p, 2*p + (x + 3*a) % p
        if x in flipped:
            sigma[A], sigma[C], sigma[B] = C, B, A
        else:
            sigma[A], sigma[B], sigma[C] = B, C, A
    assert -1 not in sigma
    assert is_permutation(sigma)
    return sigma


def is_permutation(perm):
    n = len(perm)
    seen = bytearray(n)
    for y in perm:
        if not 0 <= y < n or seen[y]:
            return False
        seen[y] = 1
    return True


def cycle_lengths(perm):
    n = len(perm)
    seen = bytearray(n)
    result = []
    for root in range(n):
        if seen[root]:
            continue
        x, length = root, 0
        while not seen[x]:
            seen[x] = 1
            x = perm[x]
            length += 1
        assert x == root
        result.append(length)
    return result


def inverse(perm):
    out = [-1] * len(perm)
    for x, y in enumerate(perm):
        assert out[y] == -1
        out[y] = x
    return out


def full_relative_cycle(sigma, tau, inv_sigma=None):
    """Prove the pair union is one bipartite cycle by traversing sigma^-1 tau."""
    inv = inverse(sigma) if inv_sigma is None else inv_sigma
    n = len(sigma)
    x = 0
    for j in range(1, n + 1):
        x = inv[tau[x]]
        if x == 0:
            return j == n
    return False


def undirected_key(n, u, v):
    assert u != v
    return min(u, v) * n + max(u, v)


def check_graph_and_hamilton(p, slopes, sigmas):
    """Check simplicity, exact degrees, and every edge of the Hamilton escape."""
    n = 3*p
    owned = set()
    degree = [0] * n
    for sigma in sigmas:
        lengths = cycle_lengths(sigma)
        assert len(lengths) == p and set(lengths) == {3}
        for u, v in enumerate(sigma):
            key = undirected_key(n, u, v)
            assert key not in owned, ('repeated unoriented edge', u, v)
            owned.add(key)
            degree[u] += 1
            degree[v] += 1
    assert len(owned) == 3*p*len(slopes)
    assert set(degree) == {2*len(slopes)}

    def consume(u, v):
        key = undirected_key(n, u, v)
        assert key in owned, ('missing Hamilton edge', u, v)
        owned.remove(key)

    for i, a in enumerate(slopes):
        b = slopes[(i + 1) % len(slopes)]
        step = (3*(a - b)) % p
        assert gcd(step, p) == 1
        # This checks the full orbit, not just the gcd certificate.
        pos = 0
        for j in range(1, p + 1):
            pos = (pos + step) % p
            if pos == 0:
                assert j == p
        for x in range(p):
            A, B, C = x, p+(x+a) % p, 2*p+(x+3*a) % p
            Anew = (x + 3*a - 3*b) % p
            consume(A, B)
            consume(B, C)
            consume(C, Anew)
    assert not owned


def compact_relative(p, a, b, fa, fb):
    """Count sigma_a^-1 sigma_b using only marked points, independently of n.

    The all-positive relative permutation is translation by d,2d,-3d on
    the three sheets.  Multiplying by the two sets of reversed triangles
    affects at most 12 points.  The returned data are the successor orders
    and the finite permutation on marked points.
    """
    d = (b-a) % p
    shifts = (d, 2*d % p, -3*d % p)
    assert all(gcd(s, p) == 1 for s in shifts)

    def tri_cycles(slope, starts):
        out = {}
        for x in starts:
            vs = ((0, x % p), (1, (x+slope) % p),
                  (2, (x+3*slope) % p))
            for i, v in enumerate(vs):
                assert v not in out
                out[v] = vs[(i+1) % 3]
        return out

    alpha = tri_cycles(a, fa)
    alpha_inv = {v: u for u, v in alpha.items()}
    beta = tri_cycles(b, fb)

    def P(v):
        i, x = v
        return i, (x + shifts[i]) % p

    def Pinv(v):
        i, x = v
        return i, (x - shifts[i]) % p

    support = set(beta) | {Pinv(v) for v in alpha}
    if not support:
        return 3, [], {}
    # gamma = P^-1 alpha^-1 P beta, and relative = P gamma.
    gamma = {}
    for v in support:
        w = beta.get(v, v)
        w = P(w)
        w = alpha_inv.get(w, w)
        gamma[v] = Pinv(w)
    assert set(gamma.values()) == support
    successor = {}
    orders = []
    untouched = 0
    for i in range(3):
        invshift = pow(shifts[i], -1, p)
        vals = sorted((v for v in support if v[0] == i),
                      key=lambda v: v[1]*invshift % p)
        orders.append(vals)
        if not vals:
            untouched += 1
            continue
        for j, v in enumerate(vals):
            successor[v] = vals[(j+1) % len(vals)]
    reduced = {v: successor[gamma[v]] for v in support}
    assert set(reduced.values()) == support
    seen = set()
    num = untouched
    for v in support:
        if v in seen:
            continue
        num += 1
        w = v
        while w not in seen:
            seen.add(w)
            w = reduced[w]
        assert w == v
    return num, orders, reduced


def check_symbolic_order_cases():
    """Check the stated q=1,3,>=7 orders, including huge integer parameters."""
    cases = 0
    for m in range(1, 81):
        q, r = 2**m - 1, 2**m
        for h in (2, 3, 7, 101):
            p = 6*q*h + 1
            num, orders, reduced = compact_relative(
                p, 1, r, {(-2) % p, 1}, {(-2*r) % p, r % p})
            assert num == 1
            A = [(-q-2, -2*q-1, 3*q+1),
                 (1-q, 2-2*q, 3*q+4)]
            B = [(-2*q-2, -q-1, q+1),
                 (q+1, 2*q+2, 4*q+4)]
            labels = {}
            for name, triples in [('A', A), ('B', B)]:
                for j, triple in enumerate(triples, 1):
                    for i, x in enumerate(triple):
                        labels.setdefault((i, x % p), set()).add(f'{name}{j}')
            got = [[frozenset(labels[v]) for v in row] for row in orders]
            if q == 1:
                expected = [['A2','B2','B1','A1'],
                            ['A2','B2','A1','B1'],
                            ['A2','A1','B2','B1']]
                expected = [[frozenset([x]) for x in row] for row in expected]
            elif q == 3:
                expected = [[{'B1'},{'A1'},{'A2'},{'B2'}],
                            [{'A1'},{'A2','B1'},{'B2'}],
                            [{'A1'},{'A2'},{'B1'},{'B2'}]]
                expected = [[frozenset(x) for x in row] for row in expected]
            else:
                expected = [['B1','A1','A2','B2'],
                            ['A1','B1','A2','B2'],
                            ['A1','A2','B1','B2']]
                expected = [[frozenset([x]) for x in row] for row in expected]
            assert got == expected, (q, h, got, expected)
            cases += 1
    # Independently compare the 12-point calculation with full permutations.
    direct = 0
    for m in range(1, 8):
        q, r = 2**m - 1, 2**m
        for h in (2, 3, 7):
            p = 6*q*h + 1
            aa = oriented_triangle_factor(p, 1)
            bb = oriented_triangle_factor(p, r)
            num, _, _ = compact_relative(p, 1, r, {(-2) % p, 1},
                                         {(-2*r) % p, r % p})
            assert num == 1 and full_relative_cycle(aa, bb)
            direct += 1
    print(f'  marked-point orders: {cases} huge-parameter cases; '
          f'{direct} direct permutation cross-checks')


def factor_two_regular_bipartite(adj):
    """Split a labelled 2-regular bipartite graph into two matchings."""
    n = len(adj)
    adj = [row[:] for row in adj]
    right = [[] for _ in range(n)]
    for u, row in enumerate(adj):
        assert len(row) == 2 and row[0] != row[1]
        for v in row:
            right[v].append(u)
    assert all(len(row) == 2 for row in right)
    seen = bytearray(n)
    f0, f1 = [-1]*n, [-1]*n
    components = []
    for root in range(n):
        if seen[root]:
            continue
        u, size = root, 0
        while not seen[u]:
            seen[u] = 1
            size += 1
            v0, v1 = adj[u]
            f0[u], f1[u] = v0, v1
            aa, bb = right[v1]
            nxt = bb if aa == u else aa
            assert nxt != u
            if not seen[nxt]:
                if adj[nxt][0] != v1:
                    adj[nxt].reverse()
                assert adj[nxt][0] == v1
            else:
                assert nxt == root and f0[root] == v1
            u = nxt
        components.append(size)
    assert is_permutation(f0) and is_permutation(f1)
    return f0, f1, components


def hopcroft_karp(adj):
    """Perfect matching in a finite regular bipartite graph, verified below."""
    n = len(adj)
    sys.setrecursionlimit(max(10000, n+100))
    left = [-1] * n
    right = [-1] * n
    dist = [-1] * n
    cardinality = 0

    def dfs(u):
        for v in adj[u]:
            mate = right[v]
            if mate < 0 or (dist[mate] == dist[u]+1 and dfs(mate)):
                left[u], right[v] = v, u
                return True
        dist[u] = -1
        return False

    while cardinality < n:
        Q = deque()
        for u in range(n):
            if left[u] < 0:
                dist[u] = 0
                Q.append(u)
            else:
                dist[u] = -1
        reaches_free = False
        while Q:
            u = Q.popleft()
            for v in adj[u]:
                mate = right[v]
                if mate < 0:
                    reaches_free = True
                elif dist[mate] < 0:
                    dist[mate] = dist[u]+1
                    Q.append(mate)
        assert reaches_free, ('no perfect matching', cardinality, n)
        augmented = 0
        for u in range(n):
            if left[u] < 0 and dfs(u):
                augmented += 1
        assert augmented
        cardinality += augmented
    assert is_permutation(left)
    assert all(left[u] in adj[u] for u in range(n))
    return left


def check_factor_partition(old, new):
    n = len(old[0])
    assert len(old) == len(new)
    for f in new:
        assert is_permutation(f)
        lengths = cycle_lengths(f)
        assert min(lengths) >= 3
    for u in range(n):
        assert sorted(f[u] for f in old) == sorted(f[u] for f in new)


def min_recolored_after_renaming(old, new):
    """Minimize changed edge colors over all global names of the final factors."""
    q, n = len(old), len(old[0])
    overlap = [[0]*q for _ in range(q)]
    for i in range(q):
        for j in range(q):
            overlap[i][j] = sum(old[i][u] == new[j][u] for u in range(n))
    best = max(sum(overlap[i][perm[i]] for i in range(q))
               for perm in permutations(range(q)))
    return q*n-best


def check_three_color_escape(p, sigmas):
    n = 3*p
    old = sigmas[:3]
    modified = old[1][:]
    m = (p-19)//3
    for j in range(m):
        x = 10+3*j
        assert x+2 <= p-10
        # A_x, A_{x+1}, A_{x+2}; replace middle-slope edges by
        # one slope-4 edge and two slope-1 edges with the same targets.
        assert old[1][x:x+3] == [p+x+2, p+x+3, p+x+4]
        assert old[2][x] == p+x+4
        assert old[0][x+1:x+3] == [p+x+2, p+x+3]
        modified[x:x+3] = [p+x+4, p+x+2, p+x+3]
    assert is_permutation(modified)
    lengths = cycle_lengths(modified)
    assert len(lengths) == p-2*m
    assert Counter(lengths) == {3: p-3*m, 9: m}
    residual = []
    for u in range(n):
        vals = [s[u] for s in old]
        assert len(set(vals)) == 3 and modified[u] in vals
        vals.remove(modified[u])
        residual.append(vals)
    f0, f1, _ = factor_two_regular_bipartite(residual)
    new = [f0, modified, f1]
    check_factor_partition(old, new)
    counts = [len(cycle_lengths(f)) for f in new]
    assert sum(counts) <= 3*p-2*m
    changes = min_recolored_after_renaming(old, new)
    assert changes >= 2*m
    return m, counts, changes


def four_color_good_factor(p):
    """The three layer matchings in the explicit four-color construction."""
    maps = []
    for base, delta, starts in ((2, 1, (-5, 2)),
                                (4, 2, (-6, 4)),
                                (-12, -6, (4, 22))):
        exceptions = {}
        for x in starts:
            for row, add in ((x, 4*delta),
                             (x+delta, delta),
                             (x+2*delta, delta)):
                row %= p
                assert row not in exceptions
                exceptions[row] = add
        maps.append([(x + exceptions.get(x, base)) % p for x in range(p)])
        assert is_permutation(maps[-1])
    f0, f1, f2 = maps
    out = [p+f0[x] for x in range(p)]
    out += [2*p+f1[x] for x in range(p)]
    out += f2
    assert is_permutation(out)
    monodromy = [f2[f1[f0[x]]] for x in range(p)]
    exceptions = [x for x in range(p) if monodromy[x] != (x-6) % p]
    assert len(exceptions) <= 18
    assert len(cycle_lengths(out)) == len(cycle_lengths(monodromy)) <= 18
    return out, len(exceptions)


def check_four_color_escape(p, sigmas):
    n = 3*p
    old = sigmas[:4]
    good, exceptional = four_color_good_factor(p)
    residual = []
    for u in range(n):
        vals = [s[u] for s in old]
        assert len(set(vals)) == 4 and good[u] in vals, (u, good[u], vals)
        vals.remove(good[u])
        residual.append(vals)
    h = hopcroft_karp(residual)
    second = []
    for u, vals in enumerate(residual):
        row = vals[:]
        row.remove(h[u])
        second.append(row)
    j, k, _ = factor_two_regular_bipartite(second)
    new = [good, h, j, k]
    check_factor_partition(old, new)
    counts = [len(cycle_lengths(f)) for f in new]
    assert counts[0] <= 18 and sum(counts) <= 3*p+18
    changes = min_recolored_after_renaming(old, new)
    assert changes >= p-18
    return exceptional, counts, changes


# ---------- Exact palette-specific optimization on small graphs ----------

def norm_edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edge_set(c):
    assert len(c) >= 3 and len(set(c)) == len(c)
    return {norm_edge(c[i], c[(i+1) % len(c)]) for i in range(len(c))}


def enumerate_cycles(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out = []
    for root in range(n):
        path = [root]
        used = {root}

        def dfs(u):
            for v in adj[u]:
                if v == root:
                    if len(path) >= 3 and path[1] < path[-1]:
                        out.append(tuple(path))
                elif v > root and v not in used:
                    used.add(v)
                    path.append(v)
                    dfs(v)
                    path.pop()
                    used.remove(v)
        dfs(root)
    return out


def exact_nu_q(n, edges, q):
    """Exact enumeration, not a relaxation; the palette has exactly q slots."""
    edges = sorted(edges)
    edict = {e: i for i, e in enumerate(edges)}
    cycles = enumerate_cycles(n, edges)
    by_v = [[] for _ in range(n)]
    for c in cycles:
        em = sum(1 << edict[e] for e in cycle_edge_set(c))
        vm = sum(1 << v for v in c)
        for v in c:
            by_v[v].append((vm, em))
    candidates = {}

    def gen(vfree, em, cost):
        if not vfree:
            candidates[em] = cost
            return
        bit = vfree & -vfree
        v = bit.bit_length()-1
        gen(vfree ^ bit, em, cost)
        for vm, cm in by_v[v]:
            if vm & vfree == vm:
                gen(vfree ^ vm, em | cm, cost+1)
    gen((1 << n)-1, 0, 0)
    by_e = [[] for _ in edges]
    for em, cost in candidates.items():
        bits = em
        while bits:
            bit = bits & -bits
            by_e[bit.bit_length()-1].append((em, cost))
            bits ^= bit
    infinity = len(edges)+1

    @lru_cache(None)
    def solve(rem, slots):
        if rem == 0:
            return 0
        if slots == 0:
            return infinity
        e = (rem & -rem).bit_length()-1
        ans = infinity
        for em, cost in by_e[e]:
            if em & rem == em:
                ans = min(ans, cost + solve(rem ^ em, slots-1))
        return ans
    result = solve((1 << len(edges))-1, q)
    assert result < infinity, (n, len(edges), q)
    return result


def check_edge_factors(n, graph_edges, factors):
    assert Counter(e for factor in factors for e in factor) == Counter(graph_edges)
    counts = []
    for factor in factors:
        degree = Counter(v for e in factor for v in e)
        assert all(degree[v] in (0, 2) for v in range(n))
        adj = {v: set() for v in range(n)}
        for u, v in factor:
            adj[u].add(v)
            adj[v].add(u)
        unseen = {v for v in range(n) if adj[v]}
        c = 0
        while unseen:
            c += 1
            stack = [unseen.pop()]
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v in unseen:
                        unseen.remove(v)
                        stack.append(v)
        counts.append(c)
    return counts


def spanning_cycle_lengths(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(row) == 2 for row in adj)
    seen = bytearray(n)
    lengths = []
    for root in range(n):
        if seen[root]:
            continue
        stack, size = [root], 0
        while stack:
            u = stack.pop()
            if seen[u]:
                continue
            seen[u] = 1
            size += 1
            stack.extend(v for v in adj[u] if not seen[v])
        lengths.append(size)
    return sorted(lengths)


def triangle_pair_switch(adj, vertex_ids=None):
    """Realize the Hall switch in L(X), verifying every actual graph edge.

    adj describes a simple cubic bipartite incidence graph X with m vertices
    on each side.  The line-graph vertices are its 3m labelled edges.  An
    optional edge-to-vertex bijection permits checking an external labelling.
    """
    m, n = len(adj), 3*len(adj)
    right = [[] for _ in range(m)]
    keys = []
    for u, row in enumerate(adj):
        assert len(row) == len(set(row)) == 3
        for v in row:
            assert 0 <= v < m
            right[v].append(u)
            keys.append((u, v))
    assert all(len(row) == 3 for row in right)
    if vertex_ids is None:
        vertex_ids = {e: i for i, e in enumerate(keys)}
    assert set(vertex_ids) == set(keys)
    assert set(vertex_ids.values()) == set(range(n))

    red, blue = set(), set()
    for u, row in enumerate(adj):
        red |= cycle_edge_set([vertex_ids[u, v] for v in row])
    for v, col in enumerate(right):
        blue |= cycle_edge_set([vertex_ids[u, v] for u in col])
    assert len(red) == len(blue) == n and red.isdisjoint(blue)
    assert check_edge_factors(n, red | blue, [red, blue]) == [m, m]

    match = hopcroft_karp(adj)
    rest = [[v for v in row if v != match[u]] for u, row in enumerate(adj)]
    _, _, lengths = factor_two_regular_bipartite(rest)
    assert sum(lengths) == m and min(lengths) >= 2
    red_switch = {norm_edge(*(vertex_ids[u, v] for v in row))
                  for u, row in enumerate(rest)}
    blue_switch = set()
    for v, col in enumerate(right):
        vertices = [vertex_ids[u, v] for u in col if match[u] != v]
        assert len(vertices) == 2
        blue_switch.add(norm_edge(*vertices))
    assert len(red_switch) == len(blue_switch) == m
    assert red_switch <= red and blue_switch <= blue
    red_new = (red-red_switch) | blue_switch
    blue_new = (blue-blue_switch) | red_switch
    assert check_edge_factors(n, red | blue, [red_new, blue_new]) == [len(lengths)]*2
    predicted = sorted(3*s for s in lengths)
    assert spanning_cycle_lengths(n, red_new) == predicted
    assert spanning_cycle_lengths(n, blue_new) == predicted
    assert len(red & red_new) == len(blue & blue_new) == 2*m
    assert len(red & blue_new) == len(blue & red_new) == m
    assert 6*m-max(len(red & red_new)+len(blue & blue_new),
                    len(red & blue_new)+len(blue & red_new)) == 2*m
    changed = red_switch | blue_switch
    assert len(changed) == 2*m
    degree = Counter(v for e in changed for v in e)
    assert all(degree[vertex_ids[u, v]] == (0 if v == match[u] else 2)
               for u, v in keys)
    return red, blue, red_new, blue_new, lengths


def incidence_girth(adj):
    m = len(adj)
    graph = [[] for _ in range(2*m)]
    for u, row in enumerate(adj):
        for v in row:
            graph[u].append(m+v)
            graph[m+v].append(u)
    girth = 2*m+1
    for root in range(2*m):
        dist, parent = [-1]*(2*m), [-1]*(2*m)
        dist[root] = 0
        Q = deque([root])
        while Q:
            u = Q.popleft()
            for v in graph[u]:
                if dist[v] < 0:
                    dist[v], parent[v] = dist[u]+1, u
                    Q.append(v)
                elif parent[u] != v and parent[v] != u:
                    girth = min(girth, dist[u]+dist[v]+1)
    assert girth <= 2*m and girth % 2 == 0
    return girth


def exact_two_color_switch_size(n, red, blue, upper_bound):
    """Enumerate every edge set up to the claimed minimum, not just cycles."""
    edges = [(u, v, 1) for u, v in sorted(red)]
    edges += [(u, v, -1) for u, v in sorted(blue)]
    for size in range(1, upper_bound+1):
        for choices in combinations(edges, size):
            balance = [0]*n
            for u, v, sign in choices:
                balance[u] += sign
                balance[v] += sign
            if not any(balance):
                # Switching exactly these edges gives degree 2 in both colors.
                return size
    raise AssertionError('no switch found within the certified girth')


def cubic_bipartite_matrices(m):
    """All labelled simple 3-regular bipartite graphs on m+m vertices."""
    choices = list(combinations(range(m), 3))
    degree, rows = [0]*m, []

    def extend(i):
        if i == m:
            yield tuple(rows)
            return
        for row in choices:
            if any(degree[v] == 3 for v in row):
                continue
            for v in row:
                degree[v] += 1
            if all(d + (m-i-1) >= 3 for d in degree):
                rows.append(row)
                yield from extend(i+1)
                rows.pop()
            for v in row:
                degree[v] -= 1
    yield from extend(0)


def check_parallel_triangle_switch():
    total = 0
    for m, expected in ((3, 1), (4, 24), (5, 2040)):
        count = 0
        for adj in cubic_bipartite_matrices(m):
            _, _, _, _, lengths = triangle_pair_switch(adj)
            assert 2*len(lengths) <= m
            count += 1
        assert count == expected
        total += count

    # Two sharp-structure examples; brute force all possible changed-edge sets
    # below the girth, including sets that are not alternating simple cycles.
    square = [[(i+1)%4, i, (i+2)%4] for i in range(4)]
    fano = [[i, (i+1)%7, (i+3)%7] for i in range(7)]
    for adj, girth, expected_lengths in ((square, 4, [2, 2]),
                                          (fano, 6, [7])):
        red, blue, _, _, lengths = triangle_pair_switch(adj)
        assert sorted(lengths) == expected_lengths
        assert incidence_girth(adj) == girth
        assert exact_two_color_switch_size(3*len(adj), red, blue, girth) == girth

    # Large structural families: disjoint cubes give all 4-cycles in Z,
    # while disjoint K3,3's give all 6-cycles in Z.  Note K3,3 itself has
    # girth 4; the 6-cycle statement concerns this chosen 2-factor.
    for block_size, blocks, shift, expected_s in ((4, 2500, 2, 2),
                                                    (3, 3333, 2, 3)):
        adj = []
        for b in range(blocks):
            base = b*block_size
            for i in range(block_size):
                if block_size == 4:
                    adj.append([base+(i+1)%4, base+i, base+(i+shift)%4])
                else:
                    adj.append([base+i, base+(i+1)%3, base+(i+2)%3])
        _, _, _, _, lengths = triangle_pair_switch(adj)
        assert set(lengths) == {expected_s}
        assert len(lengths) == blocks*(2 if block_size == 4 else 1)

    # Connected cubic incidences of girth 6 whose selected 2-factor consists
    # entirely of hexagons, attaining 2m/g.  Every block pair has at most
    # one external matching edge, so a 4-cycle cannot use two such edges.
    for blocks in (7, 3333):
        def vertex(b, i):
            return 3*(b % blocks)+i
        adj = [[vertex(b+i+1, i), vertex(b, i), vertex(b, (i-1)%3)]
               for b in range(blocks) for i in range(3)]
        _, _, _, _, lengths = triangle_pair_switch(adj)
        assert sorted(lengths) == [3]*blocks
        if blocks == 7:
            assert incidence_girth(adj) == 6

    # Connected, non-affine incidence graphs with randomized row order.
    rng = random.Random(184)
    for m in (7, 31, 257, 3000, 10000):
        p = list(range(m))
        for _ in range(100000):
            rng.shuffle(p)
            if all(p[i] not in (i, (i+1)%m) for i in range(m)):
                break
        else:
            raise AssertionError('failed to generate a third matching')
        col = list(range(m))
        rng.shuffle(col)
        adj = [[col[i], col[(i+1)%m], col[p[i]]] for i in range(m)]
        for row in adj:
            rng.shuffle(row)
        _, _, _, _, lengths = triangle_pair_switch(adj)
        assert 2*len(lengths) <= m
    print(f'  universal parallel switch: {total} labelled cubic incidences; '
          'exact girth support for cube and Fano; 30,000-vertex certificates')


def support_cycle_lengths(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(row) in (0, 2) for row in adj)
    seen, lengths = set(), []
    for root in range(n):
        if not adj[root] or root in seen:
            continue
        stack, size = [root], 0
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            size += 1
            stack.extend(v for v in adj[u] if v not in seen)
        lengths.append(size)
    return sorted(lengths)


def square_pair_switch(red_cycles, blue_cycles):
    m, n = len(red_cycles), 4*len(red_cycles)
    assert len(blue_cycles) == m
    for factors in (red_cycles, blue_cycles):
        assert all(len(c) == 4 and len(set(c)) == 4 for c in factors)
        assert sorted(v for c in factors for v in c) == list(range(n))
    red = set().union(*(cycle_edge_set(c) for c in red_cycles))
    blue = set().union(*(cycle_edge_set(c) for c in blue_cycles))
    assert len(red) == len(blue) == n and red.isdisjoint(blue)

    # The union of the opposite matchings is an even-cycle multigraph.
    opposite = [[] for _ in range(n)]
    for factors in (red_cycles, blue_cycles):
        for a, b, c, d in factors:
            for u, v in ((a, c), (b, d)):
                opposite[u].append(v)
                opposite[v].append(u)
    assert all(len(row) == 2 for row in opposite)
    bit = [-1]*n
    for root in range(n):
        if bit[root] >= 0:
            continue
        bit[root] = 0
        Q = deque([root])
        while Q:
            u = Q.popleft()
            for v in opposite[u]:
                if bit[v] < 0:
                    bit[v] = 1-bit[u]
                    Q.append(v)
                assert bit[v] == 1-bit[u]
    assert bit.count(0) == 2*m

    def selected(cycles, old):
        out = set()
        for c in cycles:
            v = [x for x in c if bit[x] == 0]
            assert len(v) == 2
            e = norm_edge(*v)
            assert e in old
            out.add(e)
        assert len(out) == m
        return out
    red_switch, blue_switch = selected(red_cycles, red), selected(blue_cycles, blue)
    D = red_switch | blue_switch
    deg = Counter(v for e in D for v in e)
    assert len(D) == 2*m and all(deg[v] == (2 if bit[v] == 0 else 0)
                                 for v in range(n))
    switched_lengths = support_cycle_lengths(n, D)
    assert min(switched_lengths) >= 4 and all(l % 2 == 0 for l in switched_lengths)
    b = len(switched_lengths)
    red_new = (red-red_switch) | blue_switch
    blue_new = (blue-blue_switch) | red_switch
    assert check_edge_factors(n, red | blue, [red_new, blue_new]) == [b, b]
    assert spanning_cycle_lengths(n, red_new) == [2*l for l in switched_lengths]
    assert spanning_cycle_lengths(n, blue_new) == [2*l for l in switched_lengths]
    assert len(red & red_new) == len(blue & blue_new) == 3*m
    assert len(red & blue_new) == len(blue & red_new) == m
    assert 8*m-max(len(red & red_new)+len(blue & blue_new),
                    len(red & blue_new)+len(blue & red_new)) == 2*m
    assert 2*b <= m
    return red, blue, red_new, blue_new, switched_lengths


def square_partitions(vertices):
    """Enumerate undirected C4-factors of a labelled vertex set."""
    if not vertices:
        yield []
        return
    root = min(vertices)
    for others in combinations(sorted(set(vertices)-{root}), 3):
        a, b, c = others
        remaining = set(vertices)-{root, a, b, c}
        for cycle in ((root, a, b, c), (root, a, c, b), (root, b, a, c)):
            for rest in square_partitions(remaining):
                yield [cycle]+rest


def check_parallel_square_switch():
    red_cycles = [(0, 1, 2, 3), (4, 5, 6, 7)]
    red = set().union(*(cycle_edge_set(c) for c in red_cycles))
    total = 0
    for blue_cycles in square_partitions(set(range(8))):
        blue = set().union(*(cycle_edge_set(c) for c in blue_cycles))
        if red.isdisjoint(blue):
            square_pair_switch(red_cycles, blue_cycles)
            total += 1
    assert total == 34

    # Non-affine random square partitions, including large connected examples
    # when the randomly sampled union happens to be connected.
    rng = random.Random(1844)
    for m in (2, 3, 7, 31, 257, 3000):
        n = 4*m
        R = [list(range(4*i, 4*i+4)) for i in range(m)]
        red = set().union(*(cycle_edge_set(c) for c in R))
        for _ in range(100000):
            v = list(range(n))
            rng.shuffle(v)
            B = [v[4*i:4*i+4] for i in range(m)]
            blue = set().union(*(cycle_edge_set(c) for c in B))
            if red.isdisjoint(blue):
                break
        else:
            raise AssertionError('failed to sample edge-disjoint squares')
        square_pair_switch(R, B)

    # Complete bipartite graphs: compare the square-switch bound with an
    # independent Hamilton decomposition using adjacent matching offsets.
    for t in (2, 3, 5, 20, 100):
        n, m = 4*t, t
        factors = [[(i, 2*t+(i+a)%(2*t), i+t,
                     2*t+(i+t+a)%(2*t)) for i in range(t)] for a in range(t)]
        old = [set().union(*(cycle_edge_set(c) for c in F)) for F in factors]
        graph = set().union(*old)
        assert len(graph) == 4*t*t and sum(map(len, old)) == len(graph)
        assert check_edge_factors(n, graph, old) == [m]*t
        new = old[:]
        for i in range(0, t-1, 2):
            r, b, rr, bb, _ = square_pair_switch(factors[i], factors[i+1])
            assert r == old[i] and b == old[i+1]
            new[i], new[i+1] = rr, bb
        assert sum(check_edge_factors(n, graph, new)) <= m*((t+1)//2)
        ham = []
        for a in range(t):
            factor = {norm_edge(i, 2*t+(i+offset)%(2*t))
                      for i in range(2*t) for offset in (2*a, 2*a+1)}
            ham.append(factor)
        assert check_edge_factors(n, graph, ham) == [1]*t
        assert all(spanning_cycle_lengths(n, f) == [n] for f in ham)
    print(f'  universal square switch: {total} exhaustive 8-vertex pairs; '
          '12,000-vertex random factors; K_200,200 Hamilton decomposition')


def check_long_cycle_selector_barriers():
    examples = [
        (5, [[15,24,10,12,9], [8,22,14,20,6], [5,29,16,11,25],
             [1,13,2,28,19], [4,18,7,17,26], [23,21,27,0,3]],
         [15625,2400,600,100,6,1,0]),
        (6, [[12,9,14,7,3,0], [15,8,11,16,6,17], [2,5,10,13,1,4]],
         [216,40,4,0]),
    ]
    for ell, B, expected in examples:
        m, n = len(B), ell*len(B)
        R = [list(range(ell*i, ell*(i+1))) for i in range(m)]
        assert sorted(v for c in B for v in c) == list(range(n))
        red = set().union(*(cycle_edge_set(c) for c in R))
        blue = set().union(*(cycle_edge_set(c) for c in B))
        assert len(red) == len(blue) == n and red.isdisjoint(blue)
        assert check_edge_factors(n, red | blue, [red, blue]) == [m, m]
        verify_four_edge_connectivity(n, red | blue)

        def vertices(z):
            return {ell*i+j for i, x in enumerate(z) for j in (x, (x+1)%ell)}
        def valid(z, cycle):
            U = vertices(z)
            positions = [i for i, v in enumerate(cycle) if v in U]
            return (len(positions) == 2 and
                    positions[1]-positions[0] in (1, ell-1))
        choices = list(product(range(ell), repeat=m))
        counts = [len(choices)]
        for i, cycle in enumerate(B):
            choices = [z for z in choices if valid(z, cycle)]
            counts.append(len(choices))
            if ell == 5 and i == 4:
                assert choices == [(2,1,0,1,4,2)]
            if ell == 6 and i == 1:
                assert choices == [(1,1,2), (1,2,2), (4,1,2), (4,2,2)]
        assert counts == expected and not choices
    print('  C5/C6 one-edge-per-component obstructions: exhaustive '
          '15,625 and 216 choices, both 4-edge-connected')


def affine_f3_triangle_factors(d):
    """K_(3^d) factored into the parallel affine-line triangle factors."""
    vectors = list(product(range(3), repeat=d))
    n, index = len(vectors), {v: i for i, v in enumerate(vectors)}
    directions = [a for a in vectors if any(a) and
                  a < tuple((-x) % 3 for x in a)]
    assert len(directions) == (n-1)//2
    factors = []
    for a in directions:
        seen = set()
        triangles = []
        for x in vectors:
            if index[x] in seen:
                continue
            line = [index[tuple((x[i]+j*a[i]) % 3 for i in range(d))]
                    for j in range(3)]
            assert len(set(line)) == 3 and not seen.intersection(line)
            seen.update(line)
            triangles.append(tuple(line))
        assert len(seen) == n and len(triangles) == n//3
        factors.append(triangles)
    return vectors, directions, factors


def orient_spanning_factor(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(row) == 2 for row in adj)
    out, seen = [-1]*n, bytearray(n)
    for root in range(n):
        if seen[root]:
            continue
        u, prev = root, -1
        while True:
            assert not seen[u]
            seen[u] = 1
            a, b = adj[u]
            v = a if a != prev else b
            out[u] = v
            if v == root:
                break
            prev, u = u, v
    assert is_permutation(out)
    return out


def arbitrary_directed_pair_refactor(n, red, blue, rng):
    """An actual degree-preserving pair move used to exercise depth bounds."""
    a, b = orient_spanning_factor(n, red), orient_spanning_factor(n, blue)
    ai = inverse(a)
    relative = [ai[b[u]] for u in range(n)]
    assert is_permutation(relative)
    seen, orbits = bytearray(n), []
    for root in range(n):
        if seen[root]:
            continue
        x, orbit = root, []
        while not seen[x]:
            seen[x] = 1
            orbit.append(x)
            x = relative[x]
        assert x == root
        orbits.append(orbit)
    rng.shuffle(orbits)
    chosen = 1+rng.randrange(len(orbits)-1) if len(orbits) > 1 else 0
    for orbit in orbits[:chosen]:
        for u in orbit:
            a[u], b[u] = b[u], a[u]
    assert is_permutation(a) and is_permutation(b)
    newred = {norm_edge(u, v) for u, v in enumerate(a)}
    newblue = {norm_edge(u, v) for u, v in enumerate(b)}
    assert len(newred) == len(newblue) == n and newred.isdisjoint(newblue)
    assert check_edge_factors(n, red | blue, [newred, newblue])
    return newred, newblue, bool(chosen)


def rank_over_f3(rows, d):
    rows = [list(row) for row in rows]
    rank = 0
    for col in range(d):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        if rows[rank][col] == 2:
            rows[rank] = [(2*x) % 3 for x in rows[rank]]
        for i in range(rank+1, len(rows)):
            c = rows[i][col]
            if c:
                rows[i] = [(x-c*y) % 3 for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def check_affine_mixing_depth():
    results = []
    for d in (2, 3, 4, 5, 6):
        vectors, directions, original = affine_f3_triangle_factors(d)
        n, t = len(vectors), len(original)
        old = [set().union(*(cycle_edge_set(c) for c in factor))
               for factor in original]
        owner = {}
        for i, factor in enumerate(old):
            assert len(factor) == n
            for e in factor:
                assert e not in owner
                owner[e] = i
        graph = set(owner)
        assert len(graph) == n*(n-1)//2 == t*n
        assert check_edge_factors(n, graph, old) == [n//3]*t

        # Arbitrary choice of pair indices; the Hall switch attains the exact
        # one-round lower bound on every pair of affine directions.
        order = list(range(t))
        random.Random(184+d).shuffle(order)
        after = old[:]
        for k in range(0, t-1, 2):
            i, j = order[k:k+2]
            blue_line = [-1]*n
            for row, cycle in enumerate(original[j]):
                for v in cycle:
                    blue_line[v] = row
            adj, ids = [], {}
            for row, cycle in enumerate(original[i]):
                adj.append([blue_line[v] for v in cycle])
                for v in cycle:
                    ids[row, blue_line[v]] = v
            red, blue, rr, bb, lengths = triangle_pair_switch(adj, ids)
            assert red == old[i] and blue == old[j]
            assert len(lengths) == n//9 and set(lengths) == {3}
            after[i], after[j] = rr, bb
        counts = check_edge_factors(n, graph, after)
        expected = (2*n//9)*(t//2)+(n//3)*(t % 2)
        assert sum(counts) == expected

        # Walecki's Hamilton decomposition proves the true optimum is t.
        ham = []
        for j in range(t):
            cycle = [n-1, j]
            for k in range(1, t):
                cycle.extend(((j-k)%(2*t), (j+k)%(2*t)))
            cycle.append((j-t)%(2*t))
            assert len(cycle) == n and len(set(cycle)) == n
            ham.append(cycle_edge_set(cycle))
        assert check_edge_factors(n, graph, ham) == [1]*t
        assert all(spanning_cycle_lengths(n, f) == [n] for f in ham)
        results.append((d, n, t, expected))

        # Exercise actual adaptive h-color rounds, not a relaxation: inside a
        # block, directed pair moves are composed, while the whole block's
        # original-edge ancestry is tracked and its F_3 span is checked.
        if d == 5:
            for h in (2, 3, 4):
                rng = random.Random(1000+h)
                factors = old[:]
                ancestry = [{i} for i in range(t)]
                for r in range(1, 4):
                    order = list(range(t))
                    rng.shuffle(order)
                    for p in range(0, t, h):
                        block = order[p:p+h]
                        parents = set().union(*(ancestry[i] for i in block))
                        for u, v in zip(block, block[1:]):
                            factors[u], factors[v], _ = arbitrary_directed_pair_refactor(
                                n, factors[u], factors[v], rng)
                        for i in block:
                            ancestry[i] = parents.copy()
                    counts = check_edge_factors(n, graph, factors)
                    assert sum(counts) >= t*3**max(d-h**r, 0)
                    for factor, parents, count in zip(factors, ancestry, counts):
                        assert len(parents) <= h**r
                        assert {owner[e] for e in factor} <= parents
                        rank = rank_over_f3([directions[i] for i in parents], d)
                        assert rank <= min(d, h**r)
                        assert count >= 3**(d-rank)
                        assert max(spanning_cycle_lengths(n, factor)) <= 3**rank
    print(f'  affine switch-depth: d=2..6, exact one-round minima '
          f'{results}; adaptive h=2,3,4 rounds and Walecki checked')


def reduced_words(d, length):
    alphabet = list(range(1, d+1)) + list(range(-d, 0))
    current = [()]
    words = []
    for _ in range(length):
        current = [w+(a,) for w in current for a in alphabet
                   if not w or a != -w[-1]]
        words.extend(current)
    return words


def verify_free_ball_paths(d, length):
    """Build and check the finite permutation quotient from the proof."""
    words = reduced_words(d, length)
    n = sum(len(w)+1 for w in words)
    maps = [[-1]*n for _ in range(d)]
    targets = [bytearray(n) for _ in range(d)]
    starts, start = [], 0
    for w in words:
        starts.append(start)
        for j, symbol in enumerate(w):
            u, v = start+j, start+j+1
            source, dest = (u, v) if symbol > 0 else (v, u)
            k = abs(symbol)-1
            assert maps[k][source] == -1 and not targets[k][dest]
            maps[k][source] = dest
            targets[k][dest] = 1
        start += len(w)+1
    assert start == n
    for k in range(d):
        unused = iter(v for v in range(n) if not targets[k][v])
        for u in range(n):
            if maps[k][u] == -1:
                maps[k][u] = next(unused)
        assert next(unused, None) is None
        assert is_permutation(maps[k])
    inverses = [inverse(p) for p in maps]
    for w, start in zip(words, starts):
        x = start
        for j, symbol in enumerate(w):
            x = maps[symbol-1][x] if symbol > 0 else inverses[-symbol-1][x]
            assert x == start+j+1
        assert x != start
    return len(words), n


def check_group_girth_words():
    """Cross-check the reduced-word argument for all short label patterns."""
    def sequences(length, prefix=()):
        if len(prefix) == length:
            yield prefix
            return
        for symbol in range(3):
            if not prefix or symbol != prefix[-1]:
                yield from sequences(length, prefix+(symbol,))
    patterns = {s: list(sequences(2*s)) for s in range(1, 7)}
    count = 0
    for t in range(2, 8):
        def aa(i):
            return () if i == 0 else (i,)
        def bb(i):
            return () if i == 0 else (t-1+i,)
        def invword(w):
            return tuple(-x for x in reversed(w))
        for i, j in combinations(range(t), 2):
            u, v = aa(i)+invword(aa(j)), bb(i)+invword(bb(j))
            assert u and v
            labels = ((), u, v)
            for s in range(1, t):
                for seq in patterns[s]:
                    stack, raw_len = [], 0
                    for k, symbol in enumerate(seq):
                        w = labels[symbol]
                        if k % 2:
                            w = invword(w)
                        raw_len += len(w)
                        for letter in w:
                            if stack and stack[-1] == -letter:
                                stack.pop()
                            else:
                                stack.append(letter)
                    assert stack and raw_len <= 4*s < 4*t
                    count += 1
    print(f'  free-group girth argument: {count} nonbacktracking label words checked')


def check_free_ball_quotients():
    results = [verify_free_ball_paths(d, length) for d, length in ((2, 8), (4, 5))]
    assert results == [(13120, 111536), (22408, 130720)]
    print('  finite free-ball quotients: 35,528 reduced words; '
          '242,256 path vertices and completed permutations')


def permutation_product(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def permutation_inverse(a):
    out = [0]*len(a)
    for i, x in enumerate(a):
        out[x] = i
    return tuple(out)


def check_group_pair_radius_three(u, v):
    """Prove girth >= 8 for a three-label group incidence graph."""
    one = tuple(range(len(u)))
    labels = (one, u, v)
    assert len(set(labels)) == 3
    inverse_labels = tuple(permutation_inverse(a) for a in labels)
    seen = [{one}, set()]
    Q = deque([(one, -1, 0)])
    while Q:
        x, last, depth = Q.popleft()
        if depth == 3:
            continue
        for j in range(3):
            if j == last:
                continue
            step = labels[j] if depth % 2 == 0 else inverse_labels[j]
            y = permutation_product(x, step)
            side = (depth+1) % 2
            assert y not in seen[side], ('short incidence cycle', depth+1)
            seen[side].add(y)
            Q.append((y, j, depth+1))
    assert (len(seen[0]), len(seen[1])) == (7, 15)


def is_connected_simple_graph(n, edges, removed=None):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        if u != removed and v != removed:
            adj[u].append(v)
            adj[v].append(u)
    root = 0 if removed != 0 else 1
    seen, stack = {root}, [root]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n-(removed is not None)


def check_high_girth_group_example():
    # Independently found small quotient satisfying the t=4 girth condition;
    # it need not satisfy the stronger generic free-ball hypothesis.
    A = [(0,1,2,3,4,5,6), (6,5,4,2,0,1,3),
         (2,4,6,0,5,3,1), (2,0,5,1,6,4,3)]
    B = [(0,1,2,3,4,5,6), (4,2,0,3,1,6,5),
         (5,2,6,4,3,1,0), (5,4,2,0,3,6,1)]
    one = A[0]
    assert B[0] == one and all(is_permutation(x) for x in A+B)
    elements, index = [one], {one: 0}
    for x in elements:
        for gen in A[1:]+B[1:]:
            y = permutation_product(x, gen)
            if y not in index:
                index[y] = len(elements)
                elements.append(y)
    m, n = len(elements), 3*len(elements)
    assert m == 5040  # the full symmetric group S_7

    old = []
    for a, b in zip(A, B):
        edges = set()
        for i, x in enumerate(elements):
            tri = (i, m+index[permutation_product(x, a)],
                   2*m+index[permutation_product(x, b)])
            edges |= cycle_edge_set(tri)
        assert len(edges) == 3*m
        old.append(edges)
    all_edges = set()
    for factor in old:
        assert all_edges.isdisjoint(factor)
        all_edges |= factor
    assert check_edge_factors(n, all_edges, old) == [m]*4
    assert is_connected_simple_graph(n, all_edges)

    final, good_counts = [None]*4, []
    for i, j in combinations(range(4), 2):
        u = permutation_product(A[i], permutation_inverse(A[j]))
        v = permutation_product(B[i], permutation_inverse(B[j]))
        check_group_pair_radius_three(u, v)
        labels = (one, u, v)
        adj, ids = [], {}
        for xidx, x in enumerate(elements):
            row = [index[permutation_product(x, s)] for s in labels]
            adj.append(row)
            verts = (xidx, m+index[permutation_product(x, A[i])],
                     2*m+index[permutation_product(x, B[i])])
            for yidx, vertex in zip(row, verts):
                ids[xidx, yidx] = vertex
        red, blue, newred, newblue, lengths = triangle_pair_switch(adj, ids)
        assert red == old[i] and blue == old[j]
        assert min(lengths) >= 4 and len(lengths) <= m//4
        if (i, j) in ((0, 1), (2, 3)):
            final[i], final[j] = newred, newblue
            good_counts.extend((len(lengths), len(lengths)))
    assert check_edge_factors(n, all_edges, final) == good_counts
    assert sum(good_counts) <= m
    best = max(sum(len(old[i] & final[perm[i]]) for i in range(4))
               for perm in permutations(range(4)))
    assert len(all_edges)-best == 4*m
    print(f'  S7 group example: t=4, {n} vertices, six girths >=8, '
          f'final cycles={good_counts}, renamed changes={4*m}')


def nonham_star_incidence():
    """Two centers and three K3,3-minus-one-edge lobes."""
    adj = [[] for _ in range(10)]
    for j in range(3):
        L = [1+3*j+i for i in range(3)]
        R = L[:]
        for u in L:
            for v in R:
                if (u, v) != (L[0], R[0]):
                    adj[u].append(v)
        adj[0].append(R[0])
        adj[L[0]].append(0)
    assert all(len(row) == 3 and len(set(row)) == 3 for row in adj)
    assert all(sum(v in row for row in adj) == 3 for v in range(10))
    return adj


def all_bipartite_perfect_matchings(adj):
    m = len(adj)
    match = [-1]*m

    def extend(used):
        if all(v >= 0 for v in match):
            yield match[:]
            return
        u = min((i for i in range(m) if match[i] < 0),
                key=lambda i: sum(not (used >> v & 1) for v in adj[i]))
        for v in adj[u]:
            if not (used >> v & 1):
                match[u] = v
                yield from extend(used | (1 << v))
                match[u] = -1
    yield from extend(0)


def nonham_replaced_incidence(r):
    assert r >= 3
    star = nonham_star_incidence()
    m = 11*r
    adj = [[] for _ in range(m)]
    for i in range(r):
        adj[i].extend([(i+1)%r, (i+2)%r])
        base = r+10*i
        for u, row in enumerate(star):
            for v in row:
                if (u, v) != (2, 2):
                    adj[base+u].append(base+v)
        adj[i].append(base+2)
        adj[base+2].append(i)
    return adj


def verify_four_edge_connectivity(n, edges):
    """Unit-capacity undirected max-flow checks from root to every vertex."""
    base = [dict() for _ in range(n)]
    for u, v in edges:
        assert v not in base[u]
        base[u][v] = base[v][u] = 1
    assert all(len(row) == 4 for row in base)
    for sink in range(1, n):
        capacity = [row.copy() for row in base]
        for _ in range(4):
            parent = [-1]*n
            parent[0] = 0
            Q = deque([0])
            while Q and parent[sink] < 0:
                u = Q.popleft()
                for v, c in capacity[u].items():
                    if c > 0 and parent[v] < 0:
                        parent[v] = u
                        Q.append(v)
            assert parent[sink] >= 0
            v = sink
            while v:
                u = parent[v]
                capacity[u][v] -= 1
                capacity[v][u] += 1
                v = u
    assert all(is_connected_simple_graph(n, edges, removed=v) for v in range(n))


def check_nonhamiltonian_incidence_barrier():
    star = nonham_star_incidence()
    assert all(v in star[u] for u, v in ((2,2),(2,3),(3,2),(3,3)))
    hist = Counter()
    for match in all_bipartite_perfect_matchings(star):
        remainder = [[v for v in row if v != match[u]]
                     for u, row in enumerate(star)]
        _, _, lengths = factor_two_regular_bipartite(remainder)
        hist[len(lengths)] += 1
    assert hist == {2: 96}
    seen_counts = []
    for r in (3, 10, 100, 500):
        adj = nonham_replaced_incidence(r)
        red, blue, _, _, lengths = triangle_pair_switch(adj)
        assert len(lengths) >= r
        assert is_connected_simple_graph(33*r, red | blue)
        if r == 3:
            verify_four_edge_connectivity(33*r, red | blue)
        seen_counts.append(len(lengths))
    print(f'  nonhamiltonian incidence barrier: 96 exact base 2-factors; '
          f'r=3,10,100,500 cycle counts={seen_counts}; 4-edge core checked')


def K5_factors(start):
    red = [start+x for x in (0, 1, 2, 3, 4)]
    blue = [start+x for x in (0, 2, 4, 1, 3)]
    return cycle_edge_set(red), cycle_edge_set(blue)


def check_cut_examples():
    # Two K5s joined by a 2-edge cut; cap each side with a private dummy.
    a0, a1 = K5_factors(0)
    b0, b1 = K5_factors(5)
    p0, p1 = norm_edge(0, 1), norm_edge(5, 6)
    G = (a0 | a1 | b0 | b1) - {p0, p1}
    G |= {norm_edge(0, 5), norm_edge(1, 6)}
    J = (a0 | a1) - {p0}
    J |= {norm_edge(0, 5), norm_edge(1, 5)}
    # New side is isomorphic to J; enumerate all actual factors.
    left2, left3 = exact_nu_q(6, J, 2), exact_nu_q(6, J, 3)
    total2, total3 = exact_nu_q(10, G, 2), exact_nu_q(10, G, 3)
    assert (left2, left3) == (2, 2)
    assert total2 == 2*left2-1 == 3
    assert total3 == 2*left3-1 == 3

    # Two triangles meet at one articulation; exact palette additivity.
    C1 = cycle_edge_set((0, 1, 2))
    C2 = cycle_edge_set((0, 3, 4))
    assert exact_nu_q(5, C1 | C2, 2) == 2
    assert exact_nu_q(3, cycle_edge_set((0, 1, 2)), 2) == 1

    # Three triangles with pairwise distinct intersection vertices cannot be
    # relabeled into two factors, although a different 2-factorization exists.
    tri = [(0, 1, 3), (0, 2, 4), (1, 2, 5)]
    parts = [cycle_edge_set(c) for c in tri]
    assert all(set(tri[i]) & set(tri[j]) for i, j in combinations(range(3), 2))
    H = set().union(*parts)
    assert exact_nu_q(6, H, 2) == 2
    assert exact_nu_q(6, H, 3) == 2
    assert check_edge_factors(6, H, [cycle_edge_set((0, 1, 2)),
                                     cycle_edge_set((0, 3, 1, 5, 2, 4))]) == [1, 1]
    print('  exact palette DPs: two caps + 2-cut, articulation, 3-cycle conflict')


def check_exhaustive_separator_identities():
    """All 1,024 even labelled six-vertex graphs; q and q+1 palettes."""
    @lru_cache(None)
    def exact(n, edges, q):
        return exact_nu_q(n, set(edges), q)

    def even_graph(mask):
        # Edges on 1,...,5 are arbitrary; parity uniquely determines edges
        # incident to 0, so every labelled even graph occurs exactly once.
        edges, degree = set(), [0]*6
        for i, (u, v) in enumerate(combinations(range(1, 6), 2)):
            if mask >> i & 1:
                edges.add((u, v))
                degree[u] += 1
                degree[v] += 1
        for v in range(1, 6):
            if degree[v] % 2:
                edges.add((0, v))
        return edges

    def induced(vs, edges):
        vs = sorted(vs)
        ix = {v: i for i, v in enumerate(vs)}
        es = tuple(sorted(norm_edge(ix[u], ix[v]) for u, v in edges
                          if u in ix and v in ix))
        return len(vs), es

    def cap(vs, edges, cut):
        vs = sorted(vs)
        ix = {v: i for i, v in enumerate(vs)}
        es = {norm_edge(ix[u], ix[v]) for u, v in edges
              if u in ix and v in ix}
        for u, v in cut:
            terminal = u if u in ix else v
            es.add(norm_edge(ix[terminal], len(vs)))
        return len(vs)+1, tuple(sorted(es))

    cut_graphs = cut_count = art_graphs = art_count = 0
    all_vertices = set(range(6))
    for mask in range(1 << 10):
        edges = even_graph(mask)
        if not edges:
            continue
        degree = Counter(v for edge in edges for v in edge)
        k = max(degree.values())//2
        es = tuple(sorted(edges))
        results = {q: exact(6, es, q) for q in (k, k+1)}
        has_cut = False
        # The side containing 0 is chosen, eliminating complementary copies.
        for bits in range(1 << 6):
            if not bits & 1:
                continue
            S = {i for i in range(6) if bits >> i & 1}
            T = all_vertices-S
            if min(len(S), len(T)) < 2:
                continue
            cut = [(u, v) for u, v in edges if (u in S) != (v in S)]
            if len(cut) != 2:
                continue
            left_ends = {u if u in S else v for u, v in cut}
            right_ends = {u if u in T else v for u, v in cut}
            if len(left_ends) != 2 or len(right_ends) != 2:
                continue
            a, b = cap(S, edges, cut), cap(T, edges, cut)
            for q in (k, k+1):
                assert results[q] == exact(a[0], a[1], q)+exact(b[0], b[1], q)-1
            has_cut = True
            cut_count += 1
        cut_graphs += has_cut

        has_art = False
        for root in range(6):
            rest = [v for v in range(6) if v != root]
            for bits in range(1 << 4):
                S = {rest[0]} | {rest[i] for i in range(1, 5)
                                 if bits >> (i-1) & 1}
                T = set(rest)-S
                if min(len(S), len(T)) < 2:
                    continue
                if any((u in S and v in T) or (u in T and v in S)
                       for u, v in edges):
                    continue
                a = induced(S | {root}, edges)
                b = induced(T | {root}, edges)
                if not a[1] or not b[1]:
                    continue
                for q in (k, k+1):
                    assert results[q] == exact(a[0], a[1], q)+exact(b[0], b[1], q)
                has_art = True
                art_count += 1
        art_graphs += has_art
    assert (cut_graphs, cut_count) == (537, 2160)
    assert (art_graphs, art_count) == (280, 420)
    print(f'  exhaustive 6-vertex separators: {cut_count} two-cuts, '
          f'{art_count} articulation splits, each for two palette sizes')


def check_k5_cut_chains():
    # Splice red Hamilton cycles across disjoint 2-edge cuts; the blue factor
    # stays a union of one K5 cycle per block.  Ownership is checked literally.
    for blocks in (1, 2, 5, 20, 100):
        red, blue = set(), set()
        for i in range(blocks):
            r, b = K5_factors(5*i)
            red |= r
            blue |= b
        for i in range(blocks-1):
            # Each internal block has two disjoint port edges.
            a, b = 5*i+2, 5*i+3
            c, d = 5*(i+1), 5*(i+1)+1
            red.remove(norm_edge(a, b))
            red.remove(norm_edge(c, d))
            red.add(norm_edge(a, c))
            red.add(norm_edge(b, d))
        G = red | blue
        counts = check_edge_factors(5*blocks, G, [red, blue])
        assert len(G) == 10*blocks
        assert counts == [1, blocks], (blocks, counts)
        assert sum(counts) == 2*blocks-(blocks-1)
        # r=blocks-1 splits give total leaf order n+2r.
        leaf_sizes = [5+(i > 0)+(i < blocks-1) for i in range(blocks)]
        assert sum(leaf_sizes) == 5*blocks+2*(blocks-1)
        assert sum(x-2 for x in leaf_sizes) == 5*blocks-2
    print('  explicit 2-cut chains through 100 K5 blocks, exact ownership and support')


def check_parallel_cores():
    # 2r labelled parallel edges become one direct edge and 2r-1 private
    # two-edge paths. Pair them to form r actual simple cycles.
    for r in (2, 3, 5, 10, 50):
        multiplicity = 2*r
        n = multiplicity+1
        paths = [[0, 1]] + [[0, v, 1] for v in range(2, n)]
        assert len(paths) == multiplicity
        factors = []
        for i in range(r):
            p, q = paths[2*i], paths[2*i+1]
            es = {norm_edge(x, y) for path in (p, q)
                  for x, y in zip(path, path[1:])}
            factors.append(es)
        G = set().union(*factors)
        assert check_edge_factors(n, G, factors) == [1]*r
        assert n == 2+(multiplicity-1)
        # Every factor can contain at most one component through hub 0;
        # deg(0)/2 = r forces r components, so this certificate is optimal.
        assert sum(0 in e for e in G) == 2*r
        if r <= 5:
            # Check the restricted leaf condition, not just the factor count.
            for bits in range(1, (1 << n)-1):
                cut = sum(((bits >> u) & 1) != ((bits >> v) & 1) for u, v in G)
                if cut == 2:
                    assert min(bits.bit_count(), n-bits.bit_count()) == 1
            for removed in range(n):
                remaining = set(range(n))-{removed}
                seen, stack = set(), [next(iter(remaining))]
                while stack:
                    u = stack.pop()
                    if u in seen:
                        continue
                    seen.add(u)
                    stack.extend(v if u == w else w for v, w in G
                                 if u in (v, w) and (v if u == w else w) != removed)
                assert seen == remaining
    print('  parallel cores: exact digon lifts up to 100 parallel edges')


def check_even_subgraph_nonmonotonicity():
    # Two distinct affine triangle factors at modulus 7.  One alone forces
    # seven cycles, but their union has a two-Hamilton-factorization.
    p, slopes = 7, [0, 1]
    sigmas = [None, oriented_triangle_factor(p, 1)]
    # slope 0 makes the two prescribed flip indices coincide, so take any
    # orientation of its triangles; orientation is irrelevant in this check.
    sigmas[0] = [0]*(3*p)
    for x in range(p):
        sigmas[0][x] = p+x
        sigmas[0][p+x] = 2*p+x
        sigmas[0][2*p+x] = x
    assert len(cycle_lengths(sigmas[0])) == p
    check_graph_and_hamilton(p, slopes, sigmas)
    # H is a disjoint union of p triangles, so nu_q(H)=p for every q>=1.
    # The whole graph has exactly two Hamilton factors and 6p edges on 3p
    # vertices, so nu_2(G)=2.  This is a strict, unbounded deletion effect.
    print('  even edge-deletion: nu_2(H)=7 > nu_2(G)=2 on the same 21 vertices')


def run_family(t, full_edges=True, switches=True):
    p, slopes = construction_parameters(t)
    start = time.time()
    sigmas = [oriented_triangle_factor(p, a) for a in slopes]
    if full_edges:
        check_graph_and_hamilton(p, slopes, sigmas)
    inverses = [inverse(s) for s in sigmas]
    pair_count = 0
    for i, j in combinations(range(t), 2):
        assert full_relative_cycle(sigmas[i], sigmas[j], inverses[i]), (t, i, j)
        pair_count += 1
    print(f'  t={t}, modulus={p}, vertices={3*p}, edges={3*p*t}: '
          f'{pair_count} globally rigid color pairs', flush=True)
    if switches:
        m, counts, changes = check_three_color_escape(p, sigmas)
        print(f'    3 colors: {m} merges, factor cycles={counts}, '
              f'minimum renamed changes={changes}', flush=True)
        exceptional, counts4, changes4 = check_four_color_escape(p, sigmas)
        print(f'    4 colors: monodromy exceptions={exceptional}, '
              f'factor cycles={counts4}, minimum renamed changes={changes4}',
              flush=True)
    print(f'    elapsed {time.time()-start:.2f}s', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--large', action='store_true',
                        help='also trace 2.46 million graph edges at t=7')
    args = parser.parse_args()
    print('FactorSwitchGlobal184 independent checks')
    check_symbolic_order_cases()
    check_parallel_triangle_switch()
    check_parallel_square_switch()
    check_long_cycle_selector_barriers()
    check_affine_mixing_depth()
    check_group_girth_words()
    check_free_ball_quotients()
    check_high_girth_group_example()
    check_nonhamiltonian_incidence_barrier()
    check_cut_examples()
    check_exhaustive_separator_identities()
    check_k5_cut_chains()
    check_parallel_cores()
    check_even_subgraph_nonmonotonicity()
    for t in (4, 5, 6):
        run_family(t)
    if args.large:
        run_family(7, full_edges=True, switches=False)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
