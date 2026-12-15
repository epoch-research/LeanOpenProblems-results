#!/usr/bin/env python3
"""Exact finite checks for TwoFactor184Research.md (not a proof of Erdős 184).

The all-order statements are proved in the note; in particular no inference
from a finite search or a solver's failure is used as an infinite theorem.
Only the standard library and existing finite cube/torus certificates are used.
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random
import Amplification184Verify as amp


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    ans = {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
    assert len(ans) == len(c)
    return ans


def paths_edges(p):
    assert len(p) == len(set(p))
    return {edge(a, b) for a, b in zip(p, p[1:])}


def components(vertices, edges):
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen, out = set(), []
    for v in vertices:
        if v not in seen and adj[v]:
            q = [v]
            seen.add(v)
            comp = set()
            while q:
                u = q.pop()
                comp.add(u)
                for w in adj[u] - seen:
                    seen.add(w)
                    q.append(w)
            out.append(comp)
    return out


def check_factors(vertices, edges, factors, regular=False):
    vertices, edges = set(vertices), set(edges)
    assert Counter(e for f in factors for e in f) == {e: 1 for e in edges}
    counts = []
    for f in factors:
        deg = Counter(v for e in f for v in e)
        assert all(deg[v] in (0, 2) for v in vertices)
        if regular:
            assert all(deg[v] == 2 for v in vertices)
        cs = components(vertices, f)
        assert all(len(c) >= 3 for c in cs)
        assert sum(len(c) for c in cs) == len(f)
        counts.append(len(cs))
    return counts


def anchored_even_graph(n, mask):
    es = set()
    for j, (a, b) in enumerate(combinations(range(1, n), 2)):
        if mask >> j & 1:
            for e in (edge(0, a), edge(0, b), edge(a, b)):
                if e in es:
                    es.remove(e)
                else:
                    es.add(e)
    return es


PERMANENT_STATES = 0


def permutation_cycles(perm):
    seen, cycles = set(), []
    for x in range(len(perm)):
        if x not in seen:
            cycle, y = [], x
            while y not in seen:
                seen.add(y)
                cycle.append(y)
                y = perm[y]
            assert y == x
            cycles.append(cycle)
    return cycles


def permanent_moment_matching(n, arcs, remaining, j):
    """Exhaust weighted perfect matchings, choosing fewest nonloop cycles."""
    global PERMANENT_STATES
    A = [[0]*n for _ in range(n)]
    by_pair = {}
    for e in remaining:
        u, v = arcs[e]
        A[u][v] += 1
        by_pair.setdefault((u,v), []).append(e)
    assert all(sum(A[u]) == j for u in range(n))
    assert all(sum(A[u][v] for u in range(n)) == j for v in range(n))
    assert all(A[u][v] <= 1 for u in range(n) for v in range(n) if u != v)
    per, moment, best, best_perm = 0, 0, n+1, None
    for sigma in permutations(range(n)):
        multiplicity = prod(A[u][sigma[u]] for u in range(n))
        if not multiplicity:
            continue
        cycles = permutation_cycles(sigma)
        assert all(len(c) != 2 for c in cycles)
        nontrivial = sum(len(c) > 1 for c in cycles)
        per += multiplicity
        moment += multiplicity*n**nontrivial
        if nontrivial < best:
            best, best_perm = nontrivial, sigma
    assert best_perm is not None
    assert per*n**n >= factorial(n)*j**n  # van der Waerden, exact integers
    assert moment <= factorial(n)*4**n
    assert moment*j**n <= per*(4*n)**n
    assert n**best*j**n <= (4*n)**n
    chosen = {by_pair[u,best_perm[u]][0] for u in range(n)}
    assert len(chosen) == n
    PERMANENT_STATES += 1
    return chosen


def regularize_and_factor(n, edges):
    """Euler orientation + bipartite matching, with labelled loops."""
    deg = Counter(v for e in edges for v in e)
    assert all(deg[v] % 2 == 0 for v in range(n))
    k = max(deg.values(), default=0) // 2
    objects = [(u, v, (u, v)) for u, v in sorted(edges)]
    for v in range(n):
        objects.extend((v, v, None) for _ in range(k - deg[v] // 2))
    adj = [[] for _ in range(n)]
    for i, (u, v, _) in enumerate(objects):
        adj[u].append(i)
        adj[v].append(i)  # loops intentionally have two incidences
    used = [False] * len(objects)
    arcs = [None] * len(objects)
    for root in range(n):
        stack = [root]
        while stack:
            u = stack[-1]
            while adj[u] and used[adj[u][-1]]:
                adj[u].pop()
            if not adj[u]:
                stack.pop()
                continue
            j = adj[u].pop()
            if used[j]:
                continue
            used[j] = True
            a, b, _ = objects[j]
            v = b if u == a else a
            arcs[j] = (u, v)
            stack.append(v)
    assert all(used)
    assert all(sum(u == v for u, _ in arcs) == k for v in range(n))
    assert all(sum(w == v for _, w in arcs) == k for v in range(n))
    remaining = set(range(len(objects)))
    by_tail = [[] for _ in range(n)]
    for i, (u, v) in enumerate(arcs):
        by_tail[u].append(i)
    factors = []
    for j in range(k, 0, -1):
        if n <= 6:
            chosen = permanent_moment_matching(n, arcs, remaining, j)
        else:
            mr = {}
            def augment(u, seen):
                for i in by_tail[u]:
                    if i not in remaining:
                        continue
                    v = arcs[i][1]
                    if v in seen:
                        continue
                    seen.add(v)
                    if v not in mr or augment(mr[v][0], seen):
                        mr[v] = (u, i)
                        return True
                return False
            assert all(augment(u, set()) for u in range(n))
            chosen = {i for _, i in mr.values()}
        assert len(chosen) == n
        remaining -= chosen
        factors.append({objects[i][2] for i in chosen if objects[i][2] is not None})
    assert not remaining
    check_factors(range(n), edges, factors)
    return factors


def verify_regularization():
    count = 0
    for n in range(1, 7):
        dim = (n-1) * (n-2) // 2 if n >= 2 else 0
        for mask in range(1 << dim):
            regularize_and_factor(n, anchored_even_graph(n, mask))
            count += 1
    rng = Random(802184)
    for n in (7, 8, 10, 16):
        dim = (n-1) * (n-2) // 2
        for _ in range(40):
            regularize_and_factor(n, anchored_even_graph(n, rng.getrandbits(dim)))
            count += 1
    print(f'Loop regularization: {count} even graphs; all edges and all factor degrees checked.')
    print(f'Permanent bound: {PERMANENT_STATES} residual loop-matrix states exhaustively checked.')


def vertex(part, x, p):
    return part * p + (x % p)


def affine_tri(p, a, x):
    return (vertex(0, x, p), vertex(1, x+a, p), vertex(2, x+3*a, p))


def affine_factors(p, slopes):
    factors, triangles = [], []
    for a in slopes:
        cycles = [affine_tri(p, a, x) for x in range(p)]
        fs = [cycle_edges(c) for c in cycles]
        assert len(set.union(*fs)) == 3*p
        factors.append(set.union(*fs))
        triangles.extend(cycles)
    graph = set.union(*factors)
    assert len(graph) == 3*p*len(slopes)
    assert check_factors(range(3*p), graph, factors, regular=True) == [p]*len(slopes)
    return graph, factors, triangles


def affine_exchange(p, slopes):
    """Whole CA-matching successor exchange; prime p and >=2 slopes."""
    factors, cycles = [], []
    for j, a in enumerate(slopes):
        b = slopes[(j+1) % len(slopes)]
        x, cyc = 0, []
        for _ in range(p):
            cyc.extend(affine_tri(p, a, x))
            x = (x + 3*(a-b)) % p
        assert x == 0 and len(cyc) == len(set(cyc)) == 3*p
        factors.append(cycle_edges(cyc))
        cycles.append(cyc)
    return factors, cycles


def incidence_girth(p, slopes):
    triangles = [affine_tri(p, a, x) for a in slopes for x in range(p)]
    n = 3*p + len(triangles)
    adj = [[] for _ in range(n)]
    for j, tri in enumerate(triangles):
        for v in tri:
            adj[v].append(3*p+j)
            adj[3*p+j].append(v)
    best = n+1
    for root in range(3*p, n):
        dist = [-1]*n
        parent = [-1]*n
        dist[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            if 2*dist[u] >= best:
                continue
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v], parent[v] = dist[u]+1, u
                    q.append(v)
                elif parent[u] != v and parent[v] != u:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def verify_affine():
    for p in (7, 11, 17, 31, 101):
        slopes = list(range(p))
        graph, original, _ = affine_factors(p, slopes)
        assert len(graph) == 3*p*p
        # Each two-factor incidence neighborhood has differences {0,d,3d};
        # ordered nonzero differences must all differ.
        for d in range(1, p):
            ds = [d, 2*d % p, 3*d % p, -d % p, -2*d % p, -3*d % p]
            assert len(set(ds)) == 6
        if p <= 17:
            # Independently reconstruct the component-incidence graph.
            for a, b in combinations(slopes, 2):
                blue = {v: x for x in range(p) for v in affine_tri(p, b, x)}
                rows = [{blue[v] for v in affine_tri(p, a, x)} for x in range(p)]
                assert all(len(row) == 3 for row in rows)
                assert all(len(rows[x] & rows[y]) <= 1
                           for x, y in combinations(range(p), 2))
        out, _ = affine_exchange(p, slopes)
        assert check_factors(range(3*p), graph, out, regular=True) == [1]*p
        old = {e: i for i, f in enumerate(original) for e in f}
        new = {e: i for i, f in enumerate(out) for e in f}
        changed = sum(old[e] != new[e] for e in graph)
        assert changed == p*p and changed >= p*p-p
        print(f'Affine p={p}: {p*p} triangles -> {p} Hamilton factors; '
              f'{changed} recolored edges, no 4-edge switch.')

    # A six-edge alternating cycle really improves the two factors.
    p, slopes = 7, [0, 1]
    graph, fs, _ = affine_factors(p, slopes)
    seq = [vertex(0,0,p), vertex(1,1,p), vertex(2,1,p),
           vertex(0,5,p), vertex(1,5,p), vertex(2,0,p)]
    alt = [edge(seq[j], seq[(j+1) % 6]) for j in range(6)]
    assert len(set(seq)) == 6
    col = [{e: i for i, f in enumerate(fs) for e in f}[e] for e in alt]
    assert col == [1,0,1,0,1,0]
    after = [set(f) for f in fs]
    for e, color in zip(alt, col):
        after[color].remove(e)
        after[1-color].add(e)
    assert check_factors(range(3*p), graph, after, regular=True) == [5,5]
    assert incidence_girth(p, slopes) == 12  # no Berge cycle of length <=5
    print('Two 7-sheet factors: incidence girth 12; 6-edge switch changes 14 cycles to 10.')

    for p, slopes in ((61, [0,1,35,50]), (401, [0,1,124,138,157,236])):
        graph, fs, triangles = affine_factors(p, slopes)
        girth = incidence_girth(p, slopes)
        assert girth == 10
        out, _ = affine_exchange(p, slopes)
        assert check_factors(range(3*p), graph, out, regular=True) == [1]*len(slopes)
        assert len(triangles) == p*len(slopes)
        print(f'High-girth finite certificate p={p}, t={len(slopes)}: '
              f'incidence girth {girth}, {len(triangles)} triangles, optimum {len(slopes)}.')


def shortest_incidence_cycle(triangles1, triangles2):
    """Turn the shortest component-intersection cycle into a graph cycle."""
    m = len(triangles1)
    assert len(triangles2) == m
    red = {v: j for j, tri in enumerate(triangles1) for v in tri}
    blue = {v: j + m for j, tri in enumerate(triangles2) for v in tri}
    assert len(red) == len(blue) == 3*m and red.keys() == blue.keys()
    adj, labels = [set() for _ in range(2*m)], {}
    for v in red:
        a, b = red[v], blue[v]
        assert (a, b) not in labels  # a simple graph: no common triangle edge
        labels[a,b] = labels[b,a] = v
        adj[a].add(b)
        adj[b].add(a)
    assert all(len(row) == 3 for row in adj)
    best = None
    for a in range(2*m):
        for b in adj[a]:
            if a > b:
                continue
            parent, queue = {a: None}, deque([a])
            while queue and b not in parent:
                x = queue.popleft()
                for y in adj[x]:
                    if (x == a and y == b) or (x == b and y == a):
                        continue
                    if y not in parent:
                        parent[y] = x
                        queue.append(y)
            if b in parent:
                path, x = [], b
                while x is not None:
                    path.append(x)
                    x = parent[x]
                path.reverse()
                if best is None or len(path) < len(best):
                    best = path
    assert best is not None and len(best) % 2 == 0
    assert len(best) <= 2*((m+1).bit_length()-1)
    return [labels[best[j], best[(j+1) % len(best)]] for j in range(len(best))]


def verify_triangle_merge():
    rng, checked = Random(414184), 0
    for m in (7, 11, 21, 50):
        for _ in range(10):
            while True:
                f, g = list(range(m)), list(range(m))
                rng.shuffle(f)
                rng.shuffle(g)
                if all(f[x] != x and g[x] != x and f[x] != g[x] for x in range(m)):
                    break
            red = [(x,m+x,2*m+x) for x in range(m)]
            blue = [(x,m+f[x],2*m+g[x]) for x in range(m)]
            old = [set().union(*(cycle_edges(c) for c in red)),
                   set().union(*(cycle_edges(c) for c in blue))]
            assert not old[0] & old[1]
            graph = old[0] | old[1]
            assert check_factors(range(3*m), graph, old, regular=True) == [m,m]
            cyc = shortest_incidence_cycle(red, blue)
            alt = [edge(cyc[j], cyc[(j+1) % len(cyc)]) for j in range(len(cyc))]
            colors = [int(e in old[1]) for e in alt]
            assert all(colors[j] != colors[(j+1) % len(colors)] for j in range(len(colors)))
            after = [set(old[0]), set(old[1])]
            for e, c in zip(alt, colors):
                after[c].remove(e)
                after[1-c].add(e)
            assert check_factors(range(3*m), graph, after, regular=True) == [
                m-len(cyc)//2+1, m-len(cyc)//2+1]
            checked += 1
    print(f'Triangle merge: {checked} cubic-incidence switches, Moore bounds, '
          'and exact component decreases checked.')


def verify_short_recolor_lemma():
    """Exhaust the possible <=5-edge changed supports and color signatures."""
    shapes = {
        'triangle': [(0,1), (1,2), (2,0)],
        'quadrilateral': [(0,1), (1,2), (2,3), (3,0)],
        'pentagon': [(0,1), (1,2), (2,3), (3,4), (4,0)],
        'diamond': [(0,1), (0,2), (1,2), (0,3), (1,3)],
    }
    # At most five initial colors occur on five changed edges; every new
    # color has to occur initially because its vertexwise degree is preserved.
    for name, edges in shapes.items():
        by_signature = {}
        n = 1 + max(v for e in edges for v in e)
        for coloring in product(range(5), repeat=len(edges)):
            signature = tuple(tuple(sorted(coloring[j]
                                          for j, e in enumerate(edges) if v in e))
                              for v in range(n))
            by_signature.setdefault(signature, []).append(coloring)
        valid = 0
        for group in by_signature.values():
            for before in group:
                for after in group:
                    if all(a != b for a, b in zip(before, after)):
                        valid += 1
                        assert name == 'quadrilateral'
                        assert before[0] == before[2] and before[1] == before[3]
                        assert len(set(before)) == 2
        assert valid == (20 if name == 'quadrilateral' else 0)
    print('Short recolor lemma: <=5 changed edges give only two-color alternating C4.')


def verify_perm_generating_function():
    for m in range(1, 9):
        total, weighted = 0, [0]*(m+1)
        for perm in permutations(range(m)):
            cycles = permutation_cycles(perm)
            fixed = sum(len(c) == 1 for c in cycles)
            nontrivial = len(cycles)-fixed
            total += 2**len(cycles)
            for j in range(1, m+1):
                weighted[j] += j**fixed*m**nontrivial
        assert total == factorial(m)*(m+1)
        for j in range(1, m+1):
            # Recurrence for the cycle containing one distinguished element.
            recurrence = [1]+[0]*m
            for s in range(1, m+1):
                recurrence[s] = j*recurrence[s-1] + sum(
                    comb(s-1, ell-1)*factorial(ell-1)*m*recurrence[s-ell]
                    for ell in range(2, s+1))
            assert weighted[j] == recurrence[m] <= factorial(m)*4**m
    print('Permutation moments: fixed-point cycle index and sum 2^(#cycles) verified through m=8.')


def verify_matroid_extension():
    vertices = range(5)
    graph = {edge(u, v) for u, v in combinations(vertices, 2)}
    p = paths_edges([0,1,2,3,4])
    q = paths_edges([1,3,0,4,2])
    assert not p & q
    rest = graph - p - q
    assert rest == {(0,2),(1,4)}
    assert len(p) == len(q) == 4 and len(rest) == 2
    for mask in range(4):
        factors = [set(p), set(q)]
        for j, e in enumerate(sorted(rest)):
            factors[(mask >> j) & 1].add(e)
        degrees = [Counter(v for e in f for v in e) for f in factors]
        assert any(degrees[i][v] > 2 for i in range(2) for v in vertices)
    c = cycle_edges([0,1,2,3,4])
    d = cycle_edges([0,2,4,1,3])
    assert not c & d and c | d == graph
    check_factors(vertices, graph, [c,d], regular=True)
    print('K5 matroid barrier: two spanning paths, two leftover edges, no fixed extension; two Hamilton factors exist.')


def local_regular_lobe(p):
    """K_(p+1) minus one factor, then shorten the a=1 Hamilton cycle."""
    assert p >= 5 and p % 2
    hub = p
    def matching(i):
        m = {edge(hub, i)}
        for x in range(1, (p+1)//2):
            m.add(edge((i+x) % p, (i-x) % p))
        assert len(m) == (p+1)//2
        return m
    pairs = []
    for a in range(1, (p+1)//2):
        f = matching(a) | matching(-a % p)
        assert len(f) == p+1
        assert check_factors(range(p+1), f, [f], regular=True) == [1]
        pairs.append(f)
    h = set.union(*pairs)
    assert not (h & matching(0))
    assert h | matching(0) == {edge(a,b) for a,b in combinations(range(p+1),2)}
    short = (pairs[0] - {edge(hub,1), edge(hub,p-1)}) | {edge(1,p-1)}
    assert all(hub not in e for e in short)
    assert check_factors(range(p+1), short, [short]) == [1]
    assert len(short) == p
    local = [short] + pairs[1:]
    hnew = set.union(*local)
    assert len(hnew) == len(h)-1
    deg = Counter(v for e in hnew for v in e)
    assert deg[hub] == p-3 and all(deg[v] == p-1 for v in range(p))
    return hub, local, hnew


def verify_flower():
    for p in (5, 7, 11, 17, 31):
        r, k = p-1, (p-1)//2
        hub, local, local_e = local_regular_lobe(p)
        n = 1+r*(p+1)
        assert n == p*p
        offset = lambda j, v: 1+j*(p+1)+v
        centers = [offset(j,hub) for j in range(r)]
        factors = [set() for _ in range(k)]
        graph = set()
        for j in range(r):
            own = j//2
            other_colors = [c for c in range(k) if c != own]
            assignment = [own] + other_colors
            for c, f in zip(assignment, local):
                lifted = {edge(offset(j,u),offset(j,v)) for u,v in f}
                assert not (graph & lifted)
                graph |= lifted
                factors[c] |= lifted
        for i in range(k):
            tri = {edge(0, centers[2*i]), edge(0, centers[2*i+1]),
                   edge(centers[2*i], centers[2*i+1])}
            assert not graph & tri
            graph |= tri
            factors[i] |= tri
        assert all(d == r for d in Counter(v for e in graph for v in e).values())
        assert len(graph) == n*r//2
        counts = check_factors(range(n), graph, factors, regular=True)
        assert counts == [r+1]*k
        # Removing the center leaves k components; in each the two lobes
        # have exactly one mutual edge, so every center cycle is its triangle.
        g0 = {e for e in graph if 0 not in e}
        comps = components(range(1,n), g0)
        assert len(comps) == k
        for i in range(k):
            A = {offset(2*i,v) for v in range(p+1)}
            B = {offset(2*i+1,v) for v in range(p+1)}
            assert A | B in comps
            cross = {e for e in g0 if (e[0] in A and e[1] in B) or
                                        (e[0] in B and e[1] in A)}
            assert cross == {edge(centers[2*i],centers[2*i+1])}
        assert sum(counts) == k*(r+1) == p*(p-1)//2
        print(f'Regular flower p={p}: n={n}, degree={r}, exact optimum={sum(counts)}, '
              f'forced center load={k}/3, triangle degree-weight=3/{r}.')


def balanced_caps(m):
    assert m >= 2 and m % 2 == 0
    if m == 2:
        return [2]
    h = m.bit_length()-1
    h -= h % 2
    q, r = divmod(m, h)
    assert h >= 2 and r % 2 == 0
    assert q*(h-1) >= (1 << (h-1))-1
    return [h]*q + ([r] if r else [])


def cube_factors(dim, gens):
    groups, _ = amp.matroid_exchange_partition(gens, balanced_caps(len(gens)))
    n = 1 << dim
    factors = []
    for group in groups:
        t = len(group)
        assert t in (2,4,6)
        templates = amp.hamilton_cube_cycles(t)
        span = amp.xor_span(group)
        unseen = set(range(n))
        local_f = [set() for _ in range(t//2)]
        while unseen:
            representative = min(unseen)
            orbit = {representative ^ z for z in span}
            assert orbit <= unseen
            unseen -= orbit
            for j, c in enumerate(templates):
                local_f[j] |= cycle_edges([representative ^ span[z] for z in c])
        factors += local_f
    return groups, factors


def verify_cube_factors():
    rng = Random(44184)
    total = 0
    for dim in (3,4,5,6):
        n = 1 << dim
        pool = list(range(1,n))
        tests = [pool[:-1]]
        for _ in range(30):
            rng.shuffle(pool)
            m = 2*rng.randrange(1, len(pool)//2+1)
            tests.append(pool[:m])
        for gens in tests:
            groups, factors = cube_factors(dim, gens)
            graph = {edge(v, v ^ s) for v in range(n) for s in gens}
            assert len(factors) == len(gens)//2
            counts = check_factors(range(n), graph, factors, regular=True)
            expected = sum((n*len(g))//(2**(len(g)+1)) for g in groups)
            assert sum(counts) == expected and 4*expected <= 9*n
            total += 1
    print(f'Binary Cayley: {total} explicit balanced matroid-group factorizations checked edge by edge.')


def prime_factors(p, dim, generators):
    """Use the old matroid/torus certificates, grouped as full 2-factors."""
    m, n = len(generators), p**dim
    t, ell, rest = amp.prime_capacity_parameters(p, m)
    groups, _ = amp.matroid_exchange_prime(
        generators, [t]*ell + ([rest] if rest else []), p)
    vertices = {amp.base_digits(x, p, dim) for x in range(n)}
    factors = []
    for group in groups:
        q, span = len(group), [(0,)*dim]
        for g in group:
            span = [tuple((x[j] + c*g[j]) % p for j in range(dim))
                    for c in range(p) for x in span]
        assert len(set(span)) == p**q
        templates = amp.odd_torus_cycles(p, q)
        assert len(templates) == q
        local = [set() for _ in range(q)]
        unseen = set(vertices)
        while unseen:
            representative = min(unseen)
            orbit = {amp.vector_add_p(representative, x, p) for x in span}
            assert orbit <= unseen
            unseen -= orbit
            for j, template in enumerate(templates):
                cyc = [amp.base_number(amp.vector_add_p(representative, span[z], p), p)
                       for z in template]
                local[j] |= cycle_edges(cyc)
        factors.extend(local)
    return groups, factors


def verify_prime_factors():
    rng = Random(184803)
    total = 0
    for p, dim in ((3,3), (5,2), (7,2), (3,4)):
        pool = amp.prime_directions(p, dim)
        tests = [pool[:19] if dim == 4 else pool[:]]
        if dim != 4:
            for _ in range(30):
                sample = pool[:]
                rng.shuffle(sample)
                tests.append(sample[:rng.randrange(1, len(sample)+1)])
        for generators in tests:
            groups, factors = prime_factors(p, dim, generators)
            n = p**dim
            graph = {edge(x, amp.base_number(amp.vector_add_p(
                        amp.base_digits(x, p, dim), g, p), p))
                     for x in range(n) for g in generators}
            assert len(graph) == n*len(generators)
            assert len(factors) == len(generators)
            counts = check_factors(range(n), graph, factors, regular=True)
            expected = sum(n*len(g)//p**len(g) for g in groups)
            assert sum(counts) == expected <= n
            total += 1
    print(f'Odd-prime Cayley: {total} explicit matroid-group factorizations checked edge by edge.')


def main():
    verify_regularization()
    verify_affine()
    verify_triangle_merge()
    verify_short_recolor_lemma()
    verify_perm_generating_function()
    verify_matroid_extension()
    verify_flower()
    verify_cube_factors()
    verify_prime_factors()
    print('All finite checks passed; infinite statements are proved separately in the note.')


if __name__ == '__main__':
    main()
