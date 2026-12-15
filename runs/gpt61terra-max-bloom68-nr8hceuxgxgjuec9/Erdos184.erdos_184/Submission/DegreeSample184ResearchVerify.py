#!/usr/bin/env python3
"""Finite checks for DegreeSample184Research.md (Python standard library).

The all-order probability, local-lemma, and routing claims are proved in the
note, not by these tests.  Small-parameter alteration tests deliberately use a
much smaller toy K so that nontrivial bad sets exist on five vertices.
Run from the project root: python3 Submission/DegreeSample184ResearchVerify.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, exp, lgamma, log
from random import Random


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & mask


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def induced_edge_masks(n, pairs):
    out = [0] * (1 << n)
    for S in range(1 << n):
        out[S] = sum(1 << i for i, (u, v) in enumerate(pairs)
                     if (S >> u) & 1 and (S >> v) & 1)
    return out


def graph_adj(n, pairs, mask):
    adj = [0] * n
    for i, (u, v) in enumerate(pairs):
        if (mask >> i) & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def connected(S, adj):
    if not S:
        return False
    reached = S & -S
    todo = reached
    while todo:
        bit = todo & -todo
        todo -= bit
        v = bit.bit_length() - 1
        new = adj[v] & S & ~reached
        reached |= new
        todo |= new
    return reached == S


def toy_bad(e, s):
    # Exact comparison: e > (1/2) s^(3/2).  No floating point at the boundary.
    return 4 * e * e > s * s * s


def all_cycles_masks(n, pairs):
    idx = {e: i for i, e in enumerate(pairs)}
    result = set()
    for length in range(3, n + 1):
        for vertices in combinations(range(n), length):
            first = vertices[0]
            for rest in permutations(vertices[1:]):
                if rest[0] > rest[-1]:
                    continue
                cyc = (first,) + rest
                mask = 0
                for i in range(length):
                    mask |= 1 << idx[edge(cyc[i], cyc[(i + 1) % length])]
                result.add(mask)
    return sorted(result)


def exact_tau_table(n, pairs):
    cycles = all_cycles_masks(n, pairs)
    by_edge = [[] for _ in pairs]
    for cm in cycles:
        for i in range(len(pairs)):
            if (cm >> i) & 1:
                by_edge[i].append(cm)
    tau = [0] * (1 << len(pairs))
    for M in range(1, len(tau)):
        least = M & -M
        i = least.bit_length() - 1
        best = 1 + tau[M ^ least]
        for cm in by_edge[i]:
            if M & cm == cm:
                best = min(best, 1 + tau[M ^ cm])
        tau[M] = best
    return tau


def check_all_small_alterations():
    instances = hered_checks = root_checks = cut_witness_hosts = 0
    nonempty_bad = nonempty_deleted = disconnected_bad = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        all_e = (1 << len(pairs)) - 1
        em = induced_edge_masks(n, pairs)
        sizes = [S.bit_count() for S in range(1 << n)]
        sparse = [all(not toy_bad((F & em[S]).bit_count(), sizes[S])
                      for S in range(1, 1 << n))
                  for F in range(1 << len(pairs))]
        tau = exact_tau_table(n, pairs)
        for G in range(1 << len(pairs)):
            adj = graph_adj(n, pairs, G)
            d = max(2, *(a.bit_count() for a in adj))
            conn = [S for S in range(1, 1 << n) if connected(S, adj)]
            for v in range(n):
                for s in range(1, n + 1):
                    count = sum(bool(S & (1 << v)) and sizes[S] == s for S in conn)
                    # The d-slot rooted-tree count, before the (ed)^(s-1) bound.
                    assert s * count <= comb(d * s, s - 1)
                    root_checks += 1
            possible = [S for S in conn if toy_bad((G & em[S]).bit_count(), sizes[S])]
            cut_witness = False
            for F in submasks(G):
                # For q=1/2, check all cuts q/2*|cut G|<=|cut F|<=2q*|cut G|.
                # This is a finite toy check, not the LLL theorem's hypothesis.
                if not cut_witness and sparse[F]:
                    full = (1 << n) - 1
                    cut_witness = all(
                        4 * (F & ~(em[S] | em[full ^ S])).bit_count()
                        >= (G & ~(em[S] | em[full ^ S])).bit_count()
                        for S in range(1, 1 << (n - 1)))
                Z = D_wit = 0
                for S in possible:
                    if toy_bad((F & em[S]).bit_count(), sizes[S]):
                        Z |= S
                        D_wit |= F & em[S]
                D_inside = F & em[Z]
                D_incident = F & (all_e ^ em[((1 << n) - 1) ^ Z])
                assert D_wit & ~D_inside == 0
                assert D_inside & ~D_incident == 0
                assert 2 * D_inside.bit_count() <= d * Z.bit_count()
                assert D_incident.bit_count() <= d * Z.bit_count()
                assert bool(Z) == (not sparse[F])
                R_wit, R_inside, R_incident = (F ^ D_wit, F ^ D_inside, F ^ D_incident)
                assert sparse[R_wit] and sparse[R_inside] and sparse[R_incident]
                assert ((F ^ R_inside) & ~em[Z]) == 0
                nonempty_bad += bool(Z)
                nonempty_deleted += bool(D_inside)
                for S in range(1, 1 << n):
                    if toy_bad((F & em[S]).bit_count(), sizes[S]) and not connected(S, adj):
                        disconnected_bad += 1
                        break
                # For every subgraph H of the RAW sample, independently test
                # hereditary sparseness of H-D and the true partition inequality.
                for H in submasks(F):
                    clean_H = H & ~D_inside
                    assert sparse[clean_H]
                    assert tau[H] <= tau[clean_H] + (H & D_inside).bit_count()
                    hered_checks += 1
                instances += 1
            assert cut_witness
            cut_witness_hosts += 1
        if n == 5:
            # tau is not edge-deletion monotone: K5 has two cycles, K4 needs 3 pieces.
            K5 = (1 << len(pairs)) - 1
            K4 = em[(1 << 4) - 1]
            assert tau[K5] == 2 and tau[K4] == 3
    # A bad disconnected set is reduced to a bad original connected component.
    n = 6
    pairs = list(combinations(range(n), 2))
    em = induced_edge_masks(n, pairs)
    G = F = em[31]  # K5 and one isolated vertex
    adj = graph_adj(n, pairs, G)
    assert toy_bad(F.bit_count(), 6) and not connected(63, adj)
    assert connected(31, adj) and toy_bad((F & em[31]).bit_count(), 5)
    assert nonempty_bad and nonempty_deleted
    print(f'Alteration: {instances:,} host/sample pairs through n=5; '
          f'{nonempty_bad:,} have bad connected sets; '
          f'{disconnected_bad:,} have a disconnected bad set')
    print(f'Rooted-set counts: {root_checks:,} exact d-ary-tree inequalities')
    print(f'Raw-reservoir inheritance/actual tau inequality: {hered_checks:,} subgraphs')
    print(f'Toy no-deletion/all-cut witnesses: {cut_witness_hosts:,} labelled hosts')
    print('Disconnected K5-plus-isolate witness and tau(K5)=2 < tau(K4)=3 checked')


def check_correlation_and_tails():
    # K3, q=1/2, toy K=1/2 and eps=1/2.  Badness requires all 3 edges.
    q = Fraction(1, 2)
    p_bad = q ** 3
    actual = 2 * p_bad
    false_independence = q * 2 * p_bad
    assert p_bad == Fraction(1, 8)
    assert actual == Fraction(1, 4) and false_independence == Fraction(1, 8)
    # Exact rational binomial-tail <= witness union bound, and binomial bound.
    checks = 0
    for m in range(1, 35):
        for q in (Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)):
            for k in range(1, m + 1):
                tail = sum(Fraction(comb(m, j)) * q ** j * (1 - q) ** (m - j)
                           for j in range(k, m + 1))
                union = comb(m, k) * q ** k
                assert tail <= union
                assert log(comb(m, k)) <= k * (1 + log(m / k)) + 1e-12
                checks += 1
    # Both cases s<=d and s>=d in the degree-uniform ratio calculation.
    ratio_checks = 0
    for delta in (0.1, 0.3, 0.5, 0.75, 0.9, 0.99):
        for eps in (delta / 4, delta / 2, delta * 0.9):
            K = 8 / (delta - eps)
            assert K > 1 and abs(K * (delta - eps) - 8) < 1e-12
            for d in (2, 3, 5, 17, 100, 10_000):
                for s in (1, 2, 3, d, d + 1, 2 * d, 100 * d):
                    lhs = min(s, d) / (s ** (1 - eps))
                    assert lhs <= d ** eps * (1 + 1e-12)
                    ratio_checks += 1
    # Nontrivial sizes for the ACTUAL K=8/(delta-eps): a full clique is bad,
    # and its binomial witness bound is far below d^(-8s).  This is numerical
    # log arithmetic, not an exhaustive graph or a proof of the tail bound.
    for delta, eps, s in ((0.95, 0.8, 500), (0.9, 0.45, 4000),
                          (0.99, 0.9, 2000)):
        d, m = s - 1, s * (s - 1) // 2
        K = 8 / (delta - eps)
        k = int(K * s ** (2 - eps)) + 1
        assert k <= m
        log_union = (lgamma(m + 1) - lgamma(k + 1) - lgamma(m - k + 1)
                     - delta * k * log(d))
        assert log_union < -8 * s * log(d)
    # Finite arithmetic for the epsilon>delta clique obstruction in the note:
    # delta=1/2, epsilon=3/4, K=2, C=3; Chernoff supplies the probability.
    for z in range(20, 61):
        d = 1 << z
        n = d + 1
        assert 2 * n ** 1.25 + 3 * n < d ** 1.5 / 4
    print(f'Exact binomial union bounds: {checks:,}; degree-scale ratios: {ratio_checks:,}; '
          '3 actual-constant log checks; 41 clique sharpness checks')
    print('Correlation witness: E[deg(v) 1_bad]=1/4, but q*d*Pr(bad)=1/8')


def check_lll_arithmetic_and_dependencies():
    # The note bounds 3*A <= 4*d^-5 and W(S)<=3|S|/8 by e<3.
    for d in range(2, 10_001):
        assert 3 * d ** 4 < 4 * (d ** 4 - 3)
        assert 32 * (d + 1) <= 3 * d ** 5
    assert 2 ** 3 > exp(0.75)
    event_pairs = event_checks = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        em = induced_edge_masks(n, pairs)
        all_v = (1 << n) - 1
        for G in range(1 << len(pairs)):
            adj = graph_adj(n, pairs, G)
            d = max(2, *(a.bit_count() for a in adj))
            events = []
            for S in range(1, 1 << n):
                if not connected(S, adj):
                    continue
                s = S.bit_count()
                if s >= 2:
                    events.append((S, G & em[S], Fraction(1, d ** (5 * s))))
                if s <= n // 2:
                    complement = all_v ^ S
                    cut = G & ~(em[S] | em[complement])
                    events.append((S, cut, Fraction(1, d ** (5 * s))))
                    events.append((S, cut, Fraction(1, d ** (5 * s))))
            for S, support, x in events:
                closed = S
                for v in range(n):
                    if (S >> v) & 1:
                        closed |= adj[v]
                weight = Fraction(0)
                for T, other, y in events:
                    if T & closed:
                        weight += y
                    if support & other:
                        assert T & closed
                    event_pairs += 1
                assert weight <= Fraction(4 * (d + 1) * S.bit_count(), d ** 5)
                assert weight <= Fraction(3 * S.bit_count(), 8)
                assert x <= Fraction(1, 32)
                event_checks += 1
    print(f'LLL: 9,999 exact constant checks, {event_checks:,} local dependency '
          f'bounds, {event_pairs:,} support pairs')


def check_cleaning_can_destroy_expansion():
    # Toy eps=1/2,K=1: a K7 with a very long attached path, all edges retained.
    # Every bad set is inside K7: for c<=7 clique and r>=1 tail vertices,
    # e<=C(c,2)+r <= (c+r)^(3/2); also K6 and K7 themselves are bad.
    n, s, d = 2000, 7, 7
    for c in range(8):
        for r in range(1, n - s + 1):
            assert (comb(c, 2) + r) ** 2 <= (c + r) ** 3
    for c in range(6):
        assert comb(c, 2) ** 2 <= c ** 3
    assert comb(6, 2) ** 2 > 6 ** 3 and comb(7, 2) ** 2 > 7 ** 3
    E = {edge(u, v) for u, v in combinations(range(s), 2)}
    E.add(edge(0, s))
    E.update(edge(v, v + 1) for v in range(s, n - 1))
    Z = set(range(s))
    inside = {e for e in E if e[0] in Z and e[1] in Z}
    incident = {e for e in E if e[0] in Z or e[1] in Z}
    assert len(inside) == 21 and len(incident) == 22
    assert len(incident) * d * d <= n
    assert all(any(v in e for e in E) for v in range(n))
    # Even the inside-only repair isolates vertices 1,...,6.
    assert all(not any(v in e for e in E - inside) for v in range(1, s))
    # E is connected: the clique meets the single tail at vertex 0.
    assert len(E) == comb(s, 2) + (n - s)
    print('Cleaning gap: K7+path has connected raw sample, 22<=n/d^2 deletions, '
          'yet inside-only repair isolates six vertices (toy constants)')


def cycle_edges(cyc):
    assert len(cyc) >= 3 and len(set(cyc)) == len(cyc)
    edges = [edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))]
    assert len(set(edges)) == len(edges)
    return edges


def walecki(m, offset=0):
    if m <= 1:
        return [], []
    cycles = []
    if m % 2:
        k = (m - 1) // 2
        mod = 2 * k
        for i in range(k):
            cyc = [mod, i]
            for j in range(1, k):
                cyc.extend(((i - j) % mod, (i + j) % mod))
            cyc.append((i - k) % mod)
            cycles.append([offset + v for v in cyc])
    else:
        k = m // 2
        mod = 2 * k - 1
        for i in range(k - 1):
            cyc = [mod, i]
            for j in range(1, k):
                cyc.extend(((i - j) % mod, (i + j) % mod))
            cycles.append([offset + v for v in cyc])
    all_edges = {edge(offset + u, offset + v) for u, v in combinations(range(m), 2)}
    used = Counter(e for cyc in cycles for e in cycle_edges(cyc))
    assert all(v == 1 for v in used.values()) and set(used) <= all_edges
    singles = sorted(all_edges - set(used))
    if m % 2:
        assert not singles
    else:
        assert len(singles) == m // 2
        assert len({v for e in singles for v in e}) == m
    return cycles, singles


def two_cliques(m, t):
    assert 0 < t <= m and t % 2 == 0
    A = {edge(u, v) for u, v in combinations(range(m), 2)}
    B = {edge(m + u, m + v) for u, v in combinations(range(m), 2)}
    matchings = [{edge(i, m + (i + j) % m) for i in range(m)} for j in range(t)]
    assert sum(map(len, matchings)) == len(set().union(*matchings))
    return A, B, matchings


def exact_expansion(n, E):
    adj = [0] * n
    for u, v in E:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = None
    full = (1 << n) - 1
    for S in range(1, 1 << n):
        s = S.bit_count()
        if s > n // 2:
            continue
        outside = full ^ S
        cut = sum((adj[v] & outside).bit_count() for v in range(n) if S >> v & 1)
        val = Fraction(cut, s)
        if best is None or val < best:
            best = val
    return best


def check_cut_bottleneck():
    for m in range(3, 31):
        for side in (0, m):
            walecki(m, side)
    for m, t in ((6, 2), (7, 2), (8, 2)):
        A, B, matchings = two_cliques(m, t)
        E = A | B | set().union(*matchings)
        assert exact_expansion(2 * m, E) == t
    for m, t in ((6, 2), (9, 2), (15, 4), (25, 8)):
        A, B, matchings = two_cliques(m, t)
        cross_cycles = []
        for j in range(0, t, 2):
            cyc = []
            for i in range(m):
                cyc.extend(((-i) % m, m + (j - i) % m))
            assert set(cycle_edges(cyc)) == matchings[j] | matchings[j + 1]
            cross_cycles.append(cyc)
        cA, sA = walecki(m, 0)
        cB, sB = walecki(m, m)
        counts = Counter(e for cyc in cA + cB + cross_cycles for e in cycle_edges(cyc))
        counts.update(sA + sB)
        E = A | B | set().union(*matchings)
        assert counts == Counter({e: 1 for e in E})
        assert len(cA) + len(cB) + len(cross_cycles) + len(sA) + len(sB) <= 2 * m + t // 2
    # A genuine independent edge sample, with its unretained M0 as source paths.
    m, t, delta = 400, 4, 0.5
    A, B, matchings = two_cliques(m, t)
    d = m - 1 + t
    q = d ** (-delta)
    rng = Random(18401)
    sample = {e for e in sorted(A | B | set().union(*matchings)) if rng.random() < q}
    r = len(sample & set().union(*matchings))
    source = matchings[0] - sample
    assert len(source) > r
    assert len({v for e in source for v in e}) == 2 * len(source)
    degrees = [0] * (2 * m)
    for u, v in sample:
        degrees[u] += 1
        degrees[v] += 1
    assert min(degrees) >= 4 and max(degrees) <= 2 * q * d
    # For the actual theorem constants, n^eps<=2K makes this entire small G sparse.
    eps, K = delta / 2, 16 / delta
    assert (2 * m) ** eps <= 2 * K
    print(f'Two-clique cut: exact h=t on 3 graphs; 4 explicit full partitions; '
          f'sampled cut has {r} edges for {len(source)} distinct-terminal source edges')


def hamming_edges(k, t):
    words = list(product(range(t), repeat=k))
    E = set()
    for x in words:
        for j in range(k):
            for a in range(x[j] + 1, t):
                y = x[:j] + (a,) + x[j + 1:]
                E.add(edge(x, y))
    assert len(E) == len(words) * k * (t - 1) // 2
    return words, E



def check_expansion_constructions():
    # Exhaustive cut checks for the spectral lower bound in the clique blow-up.
    lex_results = []
    for s, t, J in ((2, 2, 1), (3, 2, 2), (2, 3, 2), (3, 3, 1)):
        base = list(product(range(t), repeat=J))
        n = s * len(base)
        E = set()
        for i in range(len(base)):
            E.update(edge(s * i + a, s * i + b) for a, b in combinations(range(s), 2))
        for i, j in combinations(range(len(base)), 2):
            if sum(a != b for a, b in zip(base[i], base[j])) == 1:
                E.update(edge(s * i + a, s * j + b)
                         for a in range(s) for b in range(s))
        degree = [0] * n
        for u, v in E:
            degree[u] += 1
            degree[v] += 1
        d = s * J * (t - 1) + s - 1
        assert set(degree) == {d}
        h = exact_expansion(n, E)
        assert h >= Fraction(s * t, 2)
        lex_results.append((s, t, J, h))
    hamming_results = []
    for k, t in ((1, 4), (2, 4), (3, 2), (4, 2)):
        words, E = hamming_edges(k, t)
        ids = {x: i for i, x in enumerate(words)}
        h = exact_expansion(len(words), {edge(ids[u], ids[v]) for u, v in E})
        assert h == Fraction(t, 2)
        hamming_results.append((k, t, h))
    print(f'Exhaustive expansion checks: clique blow-ups {lex_results}; '
          f'even Hamming factors {hamming_results}')


def check_hamming_routing(k, t, L, seed):
    assert k % 2 == 1 and t % 2 == 0 and t // 2 > 2 * L
    r = t // 2
    words, E = hamming_edges(k, t)
    n = len(words)
    reps = [x for x in words if sum(a >= r for a in x) % 2 == 0]
    assert len(reps) == n // 2
    seen_candidates = set()
    groups_by_source = []
    terminals = []
    for x in reps:
        cur = x
        groups = []
        for j in range(k):
            a = x[j] % r
            lo = cur[:j] + (a,) + cur[j + 1:]
            hi = cur[:j] + (a + r,) + cur[j + 1:]
            options = [(lo, hi)]
            for i in range(1, L + 1):
                z = cur[:j] + ((a + i) % r,) + cur[j + 1:]
                options.append((lo, z, hi))
            target = hi if cur == lo else lo
            oriented = [opt if opt[0] == cur else tuple(reversed(opt)) for opt in options]
            assert all(opt[0] == cur and opt[-1] == target for opt in oriented)
            for opt in oriented:
                for e in (edge(opt[z], opt[z + 1]) for z in range(len(opt) - 1)):
                    assert e in E and e not in seen_candidates
                    seen_candidates.add(e)
            groups.append(oriented)
            cur = target
        opposite = tuple((a + r) % t for a in x)
        assert cur == opposite and sum(a != b for a, b in zip(x, cur)) == k
        groups_by_source.append(groups)
        terminals.extend((x, cur))
    assert len(set(terminals)) == n
    q = (k * (t - 1)) ** (-0.9)
    rng = Random(seed)
    R = {e for e in sorted(E) if rng.random() < q}
    P_all, Q_all = set(), set()
    sources = 0
    for groups in groups_by_source:
        choices = []
        for options in groups:
            available = [i for i, opt in enumerate(options)
                         if all(edge(opt[j], opt[j + 1]) not in R for j in range(len(opt) - 1))]
            if not available:
                break
            choices.append(available[0])
        if len(choices) != k:
            continue
        source, backup = [groups[0][choices[0]][0]], [groups[0][0][0]]
        for options, chosen in zip(groups, choices):
            source.extend(options[chosen][1:])
            other = next(i for i in range(len(options)) if i != chosen)
            backup.extend(options[other][1:])
        assert len(source) == len(set(source)) and len(backup) == len(set(backup))
        assert source[0] == backup[0] and source[-1] == backup[-1]
        pe = {edge(source[i], source[i + 1]) for i in range(len(source) - 1)}
        qe = {edge(backup[i], backup[i + 1]) for i in range(len(backup) - 1)}
        assert pe.isdisjoint(R) and pe.isdisjoint(P_all | Q_all)
        assert qe.isdisjoint(pe | P_all | Q_all)
        P_all |= pe
        Q_all |= qe
        sources += 1
    cap = len(R) // k
    assert sources > cap
    eps, K = 0.45, 16 / 0.9
    assert n ** eps <= 2 * K  # finite illustrative graphs are automatically sparse
    return n, sources, cap, len(seen_candidates)


def check_hamming():
    # Exact option failure probability q(2q-q^2)^L, by independent edge states.
    for L in (1, 2, 3):
        q = Fraction(1, 4)
        count = Fraction(0)
        m = 1 + 2 * L
        for mask in range(1 << m):
            if not (mask & 1):
                continue
            if all(mask & (3 << (1 + 2 * i)) for i in range(L)):
                a = mask.bit_count()
                count += q ** a * (1 - q) ** (m - a)
        assert count == q * (2 * q - q * q) ** L
    results = [check_hamming_routing(3, 6, 1, 18401),
               check_hamming_routing(3, 10, 2, 18402),
               check_hamming_routing(3, 12, 2, 18403)]
    print('Hamming source/backup tests (n, surviving sources, reservoir edge-budget cap, '
          f'distinct candidate edges): {results}')


def main():
    check_all_small_alterations()
    check_correlation_and_tails()
    check_lll_arithmetic_and_dependencies()
    check_cleaning_can_destroy_expansion()
    check_cut_bottleneck()
    check_expansion_constructions()
    check_hamming()
    print('PASS: finite checks only; no claim to prove Erdős 184')


if __name__ == '__main__':
    main()
