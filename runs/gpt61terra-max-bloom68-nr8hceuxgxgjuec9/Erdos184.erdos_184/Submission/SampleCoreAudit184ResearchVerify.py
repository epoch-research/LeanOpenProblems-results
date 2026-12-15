#!/usr/bin/env python3
"""Independent exact finite audits for SampleCoreAudit184Research.md.

Only the Python standard library is required.  The local-defect and pruning
parameters in the exhaustive tests are TOY parameters, not the asymptotic
constants in Theorem A.  The K4 and K5 probability tests separately use the
actual stated Theorem A parameters and deliberately lie below its d0.

All edge counts, toy inequalities, probabilities, pruning-order searches, and
cycle-partition dynamic programs are exact integers or fractions.  These
finite tests do not prove the asymptotic statements or Bilu--Linial.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb


def edge_list(n):
    return list(combinations(range(n), 2))


def submasks(mask):
    cur = mask
    while True:
        yield cur
        if cur == 0:
            break
        cur = (cur - 1) & mask


def adjacency(n, edges, mask):
    adj = [0] * n
    for i, (u, v) in enumerate(edges):
        if (mask >> i) & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def component_masks(adj, S):
    unseen, out = S, []
    while unseen:
        seed = unseen & -unseen
        component = seed
        while True:
            expanded = component
            x = component
            while x:
                bit = x & -x
                v = bit.bit_length() - 1
                expanded |= adj[v] & S
                x ^= bit
            if expanded == component:
                break
            component = expanded
        out.append(component)
        unseen &= ~component
    return out


def connected_nonbipartite(adj, S):
    if not S or len(component_masks(adj, S)) != 1:
        return False
    color = {}
    root = (S & -S).bit_length() - 1
    color[root] = 0
    stack = [root]
    while stack:
        v = stack.pop()
        for w in range(len(adj)):
            if (S >> w) & 1 and (adj[v] >> w) & 1:
                if w in color:
                    if color[w] == color[v]:
                        return True
                else:
                    color[w] = 1 - color[v]
                    stack.append(w)
    return False


def precompute(n, edges, host):
    adj = adjacency(n, edges, host)
    allv = (1 << n) - 1
    internal = [0] * (1 << n)
    cut = [0] * (1 << n)
    comps = [[] for _ in range(1 << n)]
    connected = [False] * (1 << n)
    for S in range(1, 1 << n):
        for i, (u, v) in enumerate(edges):
            if (host >> i) & 1:
                x, y = (S >> u) & 1, (S >> v) & 1
                if x and y:
                    internal[S] |= 1 << i
                if x != y:
                    cut[S] |= 1 << i
        comps[S] = component_masks(adj, S)
        connected[S] = len(comps[S]) == 1
    assert allv == (1 << n) - 1
    return adj, internal, cut, comps, connected


def defects(n, sample, internal, cut, connected, un=3, ud=8, kn=1, kd=2):
    """q=1/2, cut error un/ud, density threshold (kn/kd)*s^(3/2)."""
    zc = zs = 0
    for S in range(1, 1 << n):
        if not connected[S]:
            continue
        s = S.bit_count()
        if s <= n // 2:
            cg = cut[S].bit_count()
            cr = (cut[S] & sample).bit_count()
            if ud * abs(2 * cr - cg) > un * cg:
                zc |= S
        er = (internal[S] & sample).bit_count()
        if (kd * er) ** 2 > kn ** 2 * s ** 3:
            zs |= S
    return zc, zs


def exhaustive_all_hosts():
    c = Counter()
    for n in range(1, 6):
        edges = edge_list(n)
        full = (1 << n) - 1
        for host in range(1 << len(edges)):
            adj, internal, cut, comps, connected = precompute(n, edges, host)
            d = max(map(int.bit_count, adj))
            # Rooted connected sets versus the exact d-slot-tree count.
            for v in range(n):
                for s in range(1, n + 1):
                    count = sum(connected[S] for S in range(1, 1 << n)
                                if S.bit_count() == s and (S >> v) & 1)
                    trees = comb(d * s, s - 1) // s if d * s >= s - 1 else 0
                    assert count <= trees, (n, host, v, s, count, trees)
                    c['rooted_tree_count_checks'] += 1
            for sample in submasks(host):
                c['host_sample_pairs'] += 1
                zc, zs = defects(n, sample, internal, cut, connected)
                z = zc | zs
                if zc:
                    c['cut_exception_pairs'] += 1
                if zs:
                    c['density_exception_pairs'] += 1
                # DegreeSample's inside-Zs alteration, using only sampled edges.
                repaired = sample & ~internal[zs]
                for U in range(1, 1 << n):
                    eu = (repaired & internal[U]).bit_count()
                    assert (2 * eu) ** 2 <= U.bit_count() ** 3
                    c['inside_deletion_all_set_checks'] += 1
                for U in submasks(full ^ z):
                    if not U:
                        continue
                    s = U.bit_count()
                    eu = (sample & internal[U]).bit_count()
                    assert (2 * eu) ** 2 <= s ** 3
                    c['raw_good_set_density_checks'] += 1
                    if s <= n // 2:
                        cg, cr = cut[U].bit_count(), (sample & cut[U]).bit_count()
                        assert 8 * abs(2 * cr - cg) <= 3 * cg
                        seen = 0
                        for C in comps[U]:
                            assert not (seen & cut[C])
                            seen |= cut[C]
                        assert seen == cut[U]
                        assert sum((sample & cut[C]).bit_count() for C in comps[U]) == cr
                        if len(comps[U]) > 1:
                            c['disconnected_component_checks'] += 1
                        c['good_set_cut_checks'] += 1
    assert c['host_sample_pairs'] == 59809
    assert c['cut_exception_pairs'] and c['density_exception_pairs']
    assert c['disconnected_component_checks']
    return c


def host_from_edges(n, present):
    edges = edge_list(n)
    present = {tuple(sorted(e)) for e in present}
    return edges, sum(1 << i for i, e in enumerate(edges) if e in present)


def regular_fixtures():
    yield 'C4', 4, list(combinations(range(4), 2)), {
        (0, 1), (1, 2), (2, 3), (0, 3)}, Q(1)
    yield 'K4', 4, list(combinations(range(4), 2)), set(combinations(range(4), 2)), Q(1, 3)
    yield 'K5', 5, list(combinations(range(5), 2)), set(combinations(range(5), 2)), Q(1, 4)
    prism = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    prism |= {(0, 3), (1, 4), (2, 5)}
    yield 'prism', 6, list(combinations(range(6), 2)), prism, Q(2, 3)
    yield 'K3,3', 6, list(combinations(range(6), 2)), {
        (u, v) for u in range(3) for v in range(3, 6)}, Q(1)
    yield 'octahedral', 6, list(combinations(range(6), 2)), {
        e for e in combinations(range(6), 2) if e not in {(0, 1), (2, 3), (4, 5)}}, Q(1, 2)
    # One explicit nontrivial cascade; this fixture is not exhaustive in R.
    yield 'K8-witness', 8, edge_list(8), set(edge_list(8)), Q(1, 7)


def regular_pruning_and_inverse_inputs():
    c = Counter()
    alpha, u = Q(2, 5), Q(1, 2)
    for name, n, edges, present, rho in regular_fixtures():
        host = sum(1 << i for i, e in enumerate(edges) if e in present)
        adj, internal, cut, comps, connected = precompute(n, edges, host)
        d = adj[0].bit_count()
        assert d and all(x.bit_count() == d for x in adj)
        k = Q(d, 2)
        full = (1 << n) - 1
        # The cited fixture radii are exact (see the accompanying audit).
        for S in range(1, 1 << n):
            s = S.bit_count()
            assert 2 * internal[S].bit_count() <= d * (Q(s * s, n) + rho * s)
        samples = (103364034,) if name == 'K8-witness' else submasks(host)
        for sample in samples:
            c['regular_samples'] += 1
            radj = adjacency(n, edges, sample)
            zc, zs = defects(n, sample, internal, cut, connected, 1, 2, 1, 1)
            z = zc | zs
            for S in submasks(full ^ z):
                if not S or S.bit_count() > n // 2:
                    continue
                s = S.bit_count()
                er = (sample & internal[S]).bit_count()
                assert 2 * er <= k * (Q(s * s, n) + rho * s) + 2 * u * k * s
                c['raw_internal_mixing_checks'] += 1

            # Explore ALL legal deletion orders, not just a single greedy order.
            seen, stack, terminals = {0}, [0], set()
            while stack:
                T = stack.pop()
                cross_tz = ((sample & internal[T | z]).bit_count()
                            - (sample & internal[T]).bit_count()
                            - (sample & internal[z]).bit_count())
                inside_t = (sample & internal[T]).bit_count()
                assert 5 * (cross_tz + inside_t) >= d * T.bit_count()
                assert cross_tz <= d * z.bit_count()
                c['legal_pruning_prefixes'] += 1
                eligible = [v for v in range(n) if not ((T | z) >> v) & 1
                            and 5 * (radj[v] & (T | z)).bit_count() >= d]
                if not eligible:
                    terminals.add(T)
                for v in eligible:
                    nxt = T | (1 << v)
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
            assert len(terminals) == 1, (name, sample, terminals)
            T = terminals.pop()
            F, W = z | T, full ^ (z | T)
            if T and W:
                c['nonempty_cascade_and_core'] += 1
            if z and W:
                c['nonempty_exception_and_core'] += 1
            for v in range(n):
                if (W >> v) & 1:
                    deg = (radj[v] & W).bit_count()
                    assert 20 * deg >= d  # (1-alpha-u)k = d/20
                    assert 4 * deg <= 3 * d  # (1+u)k = 3d/4
            if not W:
                c['empty_toy_core'] += 1
                continue
            m = W.bit_count()
            # The exact finite form uses |F|/n, even if toy F is not <= n/d.
            beta = rho + u + alpha + Q(F.bit_count(), n)
            for S in submasks(W):
                s = S.bit_count()
                if not s:
                    continue
                e_s = (sample & internal[S]).bit_count()
                assert e_s ** 2 <= s ** 3
                cross = ((sample & internal[W]).bit_count() - e_s
                         - (sample & internal[W ^ S]).bit_count())
                assert abs(cross - k * s * (1 - Q(s, m))) <= beta * k * min(s, m - s)
                quad = 2 * e_s - k * Q(s * s, m)
                assert abs(quad) <= 2 * beta * k * s
                c['core_cut_and_quadratic_checks'] += 1
            for X in submasks(W):
                if not X:
                    continue
                for Y in submasks(W ^ X):
                    if not Y:
                        continue
                    x, y = X.bit_count(), Y.bit_count()
                    cross = ((sample & internal[X | Y]).bit_count()
                             - (sample & internal[X]).bit_count()
                             - (sample & internal[Y]).bit_count())
                    disc = Q(cross) - k * Q(x * y, m)
                    assert abs(disc) <= 2 * beta * k * (x + y)
                    assert abs(disc) <= 3 * k * min(x, y)
                    assert disc * disc <= 12 * beta * k * k * x * y
                    c['disjoint_inverse_mixing_inputs'] += 1
    assert c['nonempty_cascade_and_core'] and c['nonempty_exception_and_core']
    assert c['disjoint_inverse_mixing_inputs']
    return c


def real_parameter_small_graphs():
    # K5, d=4, delta=eta=1/2: degrees must be 1 or 2; a core
    # must have at least four vertices.  Connected nonbipartite then means C5.
    n = 5
    edges = edge_list(n)
    full = (1 << n) - 1
    good = []
    for sample in range(1 << len(edges)):
        adj = adjacency(n, edges, sample)
        for W in range(1, 1 << n):
            if W.bit_count() < 4:
                continue
            if not all((adj[v] & W).bit_count() in (1, 2)
                       for v in range(n) if (W >> v) & 1):
                continue
            if connected_nonbipartite(adj, W):
                good.append((sample, W))
    assert len(good) == 12 and all(W == full for _, W in good)
    assert all(sample.bit_count() == 5 for sample, _ in good)
    assert Q(len(good), 1 << len(edges)) == Q(3, 256)
    # K4, d=3, eta=1/2, delta=log_3 2: degrees must be exactly 1.
    n = 4
    edges = edge_list(n)
    good4 = []
    for sample in range(1 << len(edges)):
        adj = adjacency(n, edges, sample)
        for W in range(1, 1 << n):
            if W.bit_count() < 3:
                continue
            if not all((adj[v] & W).bit_count() == 1
                       for v in range(n) if (W >> v) & 1):
                continue
            if connected_nonbipartite(adj, W):
                good4.append((sample, W))
    assert not good4
    return Q(3, 256), len(good4)


def tau_exact(n, present):
    edges, mask = host_from_edges(n, present)
    edge_id = {e: i for i, e in enumerate(edges)}
    cycles = set()
    for size in range(3, n + 1):
        for vertices in combinations(range(n), size):
            first = vertices[0]
            for rest in permutations(vertices[1:]):
                order = (first,) + rest
                cmask = 0
                for i in range(size):
                    a, b = sorted((order[i], order[(i + 1) % size]))
                    cmask |= 1 << edge_id[(a, b)]
                if not (cmask & ~mask):
                    cycles.add(cmask)
    by_bit = [[] for _ in edges]
    for cycle in cycles:
        for i in range(len(edges)):
            if (cycle >> i) & 1:
                by_bit[i].append(cycle)

    @lru_cache(None)
    def solve(left):
        if not left:
            return 0
        bit = left & -left
        i = bit.bit_length() - 1
        best = 1 + solve(left ^ bit)
        for cycle in by_bit[i]:
            if cycle & left == cycle:
                best = min(best, 1 + solve(left ^ cycle))
        return best
    return solve(mask)


def shortcut_counterexamples():
    # Two samples of the strong-spectral host K6 have every degree exactly qd.
    n = 6
    edges = edge_list(n)
    triangles = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    bip = {(u, v) for u in range(3) for v in range(3, 6)}
    for present, degree, should_connect in ((triangles, 2, False), (bip, 3, True)):
        mask = sum(1 << i for i, e in enumerate(edges) if e in present)
        adj = adjacency(n, edges, mask)
        assert all(x.bit_count() == degree for x in adj)
        assert (len(component_masks(adj, (1 << n) - 1)) == 1) == should_connect
        assert not connected_nonbipartite(adj, (1 << n) - 1)
        if should_connect:
            # For K3,3 in K6, even DegreeSample's factor-two cut bounds
            # hold everywhere for q=3/5, but the normalized eigenvalue -1 remains.
            for S in range(1, (1 << n) - 1):
                s = S.bit_count()
                cg = s * (n - s)
                cr = sum((adj[v] & (((1 << n) - 1) ^ S)).bit_count()
                         for v in range(n) if (S >> v) & 1)
                assert Q(3, 10) * cg <= cr <= Q(6, 5) * cg
    # Their positive sample probabilities, respectively q=2/5 and q=3/5.
    prob = Q(2, 5) ** 6 * Q(3, 5) ** 9
    assert prob > 0
    # Density-bad triangle: Pr(v exceptional)=1/8, but the expected degree
    # on this event is 1/4, not q*d*Pr(exceptional)=1/8.
    e3 = edge_list(3)
    host = (1 << len(e3)) - 1
    _, internal, cut, _, connected = precompute(3, e3, host)
    exception_count = degree_sum = 0
    for sample in range(1 << len(e3)):
        _, zs = defects(3, sample, internal, cut, connected)
        if zs & 1:
            exception_count += 1
            degree_sum += adjacency(3, e3, sample)[0].bit_count()
    assert Q(exception_count, 8) == Q(1, 8)
    assert Q(degree_sum, 8) == Q(1, 4)
    assert Q(degree_sum, 8) > Q(1, 2) * 2 * Q(exception_count, 8)
    # tau is not monotone under taking edge/vertex subgraphs.
    t5 = tau_exact(5, set(combinations(range(5), 2)))
    t4 = tau_exact(4, set(combinations(range(4), 2)))
    assert (t5, t4) == (2, 3)
    # Exact independent-isolation calculation on the non-bipartite prism.
    prism = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    prism |= {(0, 3), (1, 4), (2, 5)}
    edges, host = host_from_edges(6, prism)
    isolated = 0
    total = 0
    for sample in submasks(host):
        adj = adjacency(6, edges, sample)
        isolated += int(not adj[0] or not adj[4])
        total += 1
    assert Q(isolated, total) == 1 - Q(7, 8) ** 2 == Q(15, 64)
    return prob, Q(15, 64), (t5, t4)


def edge_budget_exact():
    # Five antipodal demands on C10. Every simple connector has length 5,
    # so 10 reservoir edges give the upper bound 2. Exhaust all choices.
    cycle_edges = [tuple(sorted((v, (v + 1) % 10))) for v in range(10)]
    edge_id = {e: i for i, e in enumerate(cycle_edges)}
    options = []
    for v in range(5):
        paths = []
        for direction in (-1, 1):
            mask = 0
            for t in range(5):
                x = (v + direction * t) % 10
                y = (v + direction * (t + 1)) % 10
                mask |= 1 << edge_id[tuple(sorted((x, y)))]
            assert mask.bit_count() == 5
            paths.append(mask)
        options.append(paths)

    @lru_cache(None)
    def solve(i, used):
        if i == len(options):
            return 0
        best = solve(i + 1, used)
        for path in options[i]:
            if not path & used:
                best = max(best, 1 + solve(i + 1, used | path))
        return best
    routed = solve(0, 0)
    assert routed == 1 and routed <= 10 // 5
    return routed


def all_cycle_source_partitions():
    """Exhaust every reservoir and source partition of C10.

    C10 is only a finite parity/capacity illustration, not a strong-spectral
    asymptotic example. Every simple source path is a proper contiguous arc.
    """
    n = 10
    full = (1 << n) - 1  # cycle edge i joins i to i+1 modulo n
    paths = set()
    for start in range(n):
        path = 0
        for length in range(1, n):
            path |= 1 << ((start + length - 1) % n)
            paths.add(path)
    by_bit = [[] for _ in range(n)]
    for path in paths:
        for i in range(n):
            if (path >> i) & 1:
                by_bit[i].append(path)
    total = 0
    parity_nontrivial = 0
    nonclosable = 0
    for reservoir in range(1 << n):
        source = full ^ reservoir
        odd = 0
        for v in range(n):
            degree = ((source >> v) & 1) + ((source >> ((v - 1) % n)) & 1)
            odd += degree & 1

        def explore(left, pieces):
            nonlocal total, parity_nontrivial, nonclosable
            if not left:
                total += 1
                assert 2 * len(pieces) >= odd
                if odd:
                    parity_nontrivial += 1
                # The only other simple path between endpoints of P is the
                # complementary arc. It lies in R exactly when H subset P.
                individually_closeable = sum(1 for P in pieces if not ((full ^ P) & ~reservoir))
                assert individually_closeable <= 1  # |E(C10)|/g = 1
                if len(pieces) > individually_closeable:
                    nonclosable += 1
                return
            first = (left & -left).bit_length() - 1
            for path in by_bit[first]:
                if path & left == path:
                    explore(left ^ path, pieces + (path,))

        explore(source, ())
        # When R is empty, H=C10 also has the one-cycle, zero-path partition.
        if not reservoir:
            assert odd == 0
            total += 1
    assert parity_nontrivial and nonclosable
    return total, parity_nontrivial, nonclosable


def raw_isolate_quantifier_exact():
    # d=1 gives q=1 for every delta>0: an actual matching is retained.
    matching = [(0, 1), (2, 3)]
    degree = [0] * 4
    for u, v in matching:
        degree[u] += 1
        degree[v] += 1
    assert all(x == 1 for x in degree)
    assert (1 - Q(1)) ** 1 == 0  # isolate probability, not strictly positive

    # For C6, q=2/3=d^(-delta) with 0<delta=log_2(3/2)<1.
    # The selected even vertices have pairwise disjoint incident-edge sets.
    q = Q(2, 3)
    cycle = [(i, (i + 1) % 6) for i in range(6)]
    no_selected_isolate = no_isolate = Q(0)
    for sample in range(1 << 6):
        degrees = [0] * 6
        for j, (u, v) in enumerate(cycle):
            if (sample >> j) & 1:
                degrees[u] += 1
                degrees[v] += 1
        p = q ** sample.bit_count() * (1 - q) ** (6 - sample.bit_count())
        if all(degrees[v] for v in (0, 2, 4)):
            no_selected_isolate += p
        if all(degrees):
            no_isolate += p
    assert no_selected_isolate == (1 - (1 - q) ** 2) ** 3 == Q(512, 729)
    assert no_isolate == Q(416, 729) < no_selected_isolate
    return no_isolate, no_selected_isolate


def determinant_exact(matrix):
    """Determinant over fractions, via Gaussian elimination."""
    matrix = [row[:] for row in matrix]
    result = Q(1)
    for j in range(len(matrix)):
        pivot = next((i for i in range(j, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            matrix[pivot], matrix[j] = matrix[j], matrix[pivot]
            result = -result
        value = matrix[j][j]
        result *= value
        for i in range(j + 1, len(matrix)):
            factor = matrix[i][j] / value
            for h in range(j + 1, len(matrix)):
                matrix[i][h] -= factor * matrix[j][h]
    return result


def nonregular_rank_one_exact():
    # H=K4 minus {2,3}, degrees 3,3,2,2; k=5/2, m=4.
    # E=D^(-1/2)(A-(k/m)J)D^(-1/2).  Check ||E||<=4/5
    # by exact principal minors of (4/5)D +/- (A-(5/8)J).
    n = 4
    A = [[Q(int(i != j and {i, j} != {2, 3})) for j in range(n)]
         for i in range(n)]
    D = [sum(row) for row in A]
    assert D == [3, 3, 2, 2]
    B = [[A[i][j] - Q(5, 8) for j in range(n)] for i in range(n)]
    minors = []
    for sign in (-1, 1):
        for size in range(1, n + 1):
            for S in combinations(range(n), size):
                mat = [[sign * B[i][j] + (Q(4, 5) * D[i] if i == j else 0)
                        for j in S] for i in S]
                minors.append(determinant_exact(mat))
    assert len(minors) == 30 and min(minors) > 0
    # The error norm really exceeds 3/4; it is not the normalized radius.
    bad = determinant_exact([[B[i][j] + (Q(3, 4) * D[i] if i == j else 0)
                              for j in range(n)] for i in range(n)])
    assert bad == Q(-15, 128)
    # Four distinct exact generalized eigenvalues give the full spectrum.
    eigenvalues = (Q(1), Q(0), Q(-1, 3), Q(-2, 3))
    for lam in eigenvalues:
        assert determinant_exact([[A[i][j] - (lam * D[i] if i == j else 0)
                                   for j in range(n)] for i in range(n)]) == 0
    assert max(map(abs, eigenvalues[1:])) == Q(2, 3) < Q(4, 5)
    return min(minors), bad, eigenvalues


def rook_moment_check():
    # K3 square K3: eigenvalues 4, 1 (multiplicity 4), -2 (multiplicity 4).
    # This is a genuine eta=1/2 example; compute trace A^4 using integers.
    n = 9
    A = [[int((i // 3 == j // 3) != (i % 3 == j % 3))
          for j in range(n)] for i in range(n)]
    assert all(sum(row) == 4 for row in A)
    A2 = [[sum(A[i][k] * A[k][j] for k in range(n)) for j in range(n)]
          for i in range(n)]
    trace4 = sum(A2[i][j] ** 2 for i in range(n) for j in range(n))
    assert trace4 == 4 ** 4 + 4 * 1 ** 4 + 4 * (-2) ** 4 == 324
    assert trace4 >= n * (2 * 4 ** 2 - 4)
    assert trace4 <= 4 ** 4 + (n - 1) * 4 ** 2
    assert n <= 4 * 5
    return trace4


def main():
    c1 = exhaustive_all_hosts()
    print('ALL HOST/SAMPLE EXACT TESTS:', dict(sorted(c1.items())))
    c2 = regular_pruning_and_inverse_inputs()
    print('REGULAR PRUNING/DISCREPANCY TESTS:', dict(sorted(c2.items())))
    k5, k4 = real_parameter_small_graphs()
    print('ACTUAL PARAMETERS (below d0): K5 success =', k5, '; K4 successes =', k4)
    prob, isolation, taus = shortcut_counterexamples()
    print('SHORTCUT COUNTEREXAMPLES: K6 sample probability =', prob,
          '; prism isolation probability =', isolation, '; tau(K5),tau(K4) =', taus)
    print('C10 antipodal pairs: exact maximum routed =', edge_budget_exact(), 'of 5')
    print('C10 source partitions: total, with odd source, with uncloseable paths =',
          all_cycle_source_partitions())
    print('RAW-ISOLATE QUANTIFIER: C6 no isolate, no selected isolate =',
          raw_isolate_quantifier_exact())
    print('NONREGULAR RANK-ONE EXACT: min minor, bad determinant, spectrum =',
          nonregular_rank_one_exact())
    print('ROOK GRAPH: exact trace(A^4) =', rook_moment_check())
    print('PASS: exact finite checks only; asymptotic theorem audited separately.')


if __name__ == '__main__':
    main()
