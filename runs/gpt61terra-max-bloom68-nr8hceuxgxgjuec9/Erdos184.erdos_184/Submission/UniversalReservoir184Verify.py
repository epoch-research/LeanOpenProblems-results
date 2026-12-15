#!/usr/bin/env python3
"""Finite checks for UniversalReservoir184Research.md; not an all-orders proof.

Exercises quota selection, exact capacity accounting in a tree of real
edge-disjoint reservoir interfaces, actual simple-cycle partitions, and
counterexamples to two tempting relaxations.  Run from the project root:

    python3 Submission/UniversalReservoir184Verify.py
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import isqrt
from random import Random

import networkx as nx

from Original184Verify import walecki
from Product184Verify import elementary_even_cube, cube_partition


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def path_edges(P):
    assert len(P) >= 2 and len(set(P)) == len(P), P
    E = {edge(x, y) for x, y in zip(P, P[1:])}
    assert len(E) == len(P)-1
    return E


def cycle_edges(C):
    assert len(C) >= 3 and len(set(C)) == len(C), C
    E = {edge(C[i], C[(i+1) % len(C)]) for i in range(len(C))}
    assert len(E) == len(C)
    return E


def set_capacity(cap, C, b):
    C = frozenset(C)
    if C:
        cap[C] = min(cap.get(C, b), b)


def laminar(cap):
    sets = list(cap)
    return all(not A & B or A <= B or B <= A
               for A, B in combinations(sets, 2))


def select(paths, cap, require_laminar=True, eligible=None):
    """Sequential quota selector; eligibility is optional and path-specific."""
    if require_laminar:
        assert laminar(cap)
    assert all(C and b >= 0 for C, b in cap.items())
    if eligible is None:
        eligible = [set(P) for P in paths]
    assert len(eligible) == len(paths)
    occupied, exceptional, used = set(), set(), Counter()
    for P, A in zip(paths, eligible):
        es = path_edges(P)
        assert not occupied & es
        occupied |= es
        exceptional |= {edge(x, y) for x, y in zip(P, P[1:]) if x not in A or y not in A}
        assert all(frozenset([v]) in cap for v in P)
    counts = {C: 0 for C in cap}
    retained, erased, tokens = [], set(), []

    def available(v, A):
        return v in A and all(counts[C] < b for C, b in cap.items() if v in C)

    def charge(v, A):
        assert available(v, A)
        tokens.append(v)
        used[v] += 1
        for C in cap:
            if v in C:
                counts[C] += 1
                assert counts[C] <= cap[C]

    for P, A in zip(paths, eligible):
        first = next((i for i, v in enumerate(P) if available(v, A)), None)
        if first is None:
            erased |= path_edges(P)
            continue
        charge(P[first], A)
        second = next((j for j in range(len(P)-1, first, -1)
                       if available(P[j], A)), None)
        if second is None:
            erased |= path_edges(P)
            continue
        charge(P[second], A)
        Q = tuple(P[first:second+1])
        retained.append(Q)
        erased |= path_edges(P) - path_edges(Q)

    saturated = [C for C in cap if counts[C] == cap[C]]
    S = set().union(*saturated) if saturated else set()
    regular_erased = erased-exceptional
    crossing = {e for e in regular_erased if (e[0] in S) != (e[1] in S)}
    assert all(x in S or y in S for x, y in regular_erased)
    assert len(crossing) <= 2*len(paths)
    assert len(tokens) <= 2*len(paths)
    assert all(counts[C] == sum(used[v] for v in C) <= cap[C] for C in cap)
    actual = Counter(v for Q in retained for v in (Q[0], Q[-1]))
    assert all(actual[v] <= used[v] for v in actual)
    seen = set(erased)
    for Q in retained:
        es = path_edges(Q)
        assert not seen & es
        seen |= es
    assert seen == occupied
    if require_laminar:
        maximal = [C for C in saturated if not any(C < D for D in saturated)]
        assert all(not A & B for A, B in combinations(maximal, 2))
        assert (set().union(*maximal) if maximal else set()) == S
        assert sum(cap[C] for C in maximal) <= len(tokens)
        for rho in (1, 2, 3):
            if all(b >= rho*len(C) for C, b in cap.items()):
                assert rho*len(S) <= len(tokens)
    else:
        vertices = set().union(*cap) if cap else set()
        overlap = max((sum(v in C for C in cap) for v in vertices), default=0)
        assert sum(cap[C] for C in saturated) <= overlap*len(tokens)
    return retained, erased, S, crossing, counts, tokens


def all_paths(n):
    ans = []
    for length in range(2, n+1):
        for P in permutations(range(n), length):
            if P[0] < P[-1]:
                ans.append(P)
    return ans


def selector_checks():
    total = 0
    # Exhaust ordered families of up to two paths on at most three vertices,
    # and all capacities in {0,1,2} on a nested/disjoint family.
    for n in (2, 3):
        base = all_paths(n)
        fams = [()] + [(P,) for P in base]
        fams += [(P, Q) for P in base for Q in base
                 if not path_edges(P) & path_edges(Q)]
        sets = [frozenset([i]) for i in range(n)]
        if n == 3:
            sets.append(frozenset([0, 1]))
        sets.append(frozenset(range(n)))
        sets = list(dict.fromkeys(sets))
        for bs in product(range(3), repeat=len(sets)):
            cap = dict(zip(sets, bs))
            for fam in fams:
                select(fam, cap)
                total += 1

    rng = Random(1849901)
    random_count = dummy = boundary_cases = 0
    for _ in range(7000):
        n = rng.randrange(4, 13)
        leaves = [{i} for i in range(n)]
        levels = list(leaves)
        current = list(leaves)
        while len(current) > 1:
            nxt = []
            for i in range(0, len(current), 2):
                C = current[i] | (current[i+1] if i+1 < len(current) else set())
                nxt.append(C)
                levels.append(C)
            current = nxt
        cap = {}
        for C in levels:
            set_capacity(cap, C, rng.randrange(0, 3*len(C)+3))
        P, used_e = [], set()
        for _j in range(3*n):
            seq = rng.sample(range(n), rng.randrange(2, min(n, 7)+1))
            es = path_edges(seq)
            if not es & used_e and rng.randrange(3):
                P.append(tuple(seq)); used_e |= es
            if len(P) >= n:
                break
        out = select(P, cap)
        dummy += len(out[5]) > 2*len(out[0])
        boundary_cases += bool(out[3])
        random_count += 1

    # Both vertices are initially available, but simultaneous charging is
    # invalid: the shared cluster has capacity one.
    cap = {frozenset([0]): 2, frozenset([1]): 2, frozenset([0, 1]): 1}
    out = select([(0, 1)], cap)
    assert not out[0] and out[1] == {(0, 1)} and len(out[5]) == 1
    assert dummy and boundary_cases
    print(f'Laminar selector: {total} exhaustive and {random_count} random instances; '
          f'{dummy} with a dummy token and {boundary_cases} with crossing erasures.')


def overlap_checks():
    cases = 0
    for K in (1, 3, 5, 9):
        k = K+2
        for D in (2, 3, 5):
            Q = list(range(k))
            groups = [list(range(k+i*K*k, k+(i+1)*K*k)) for i in range(D)]
            n = k+D*K*k
            cap = {}
            for v in Q:
                set_capacity(cap, [v], K+1)
            for group in groups:
                for v in group:
                    set_capacity(cap, [v], 1)
                set_capacity(cap, Q+group, (K+1)*k)
            paths = list(combinations(Q, 2))
            retained, erased, S, _, _, tokens = select(paths, cap, False)
            assert len(retained) == len(paths) and not erased
            assert len(S) == n and len(tokens) == (K+1)*k
            assert 2*len(paths) <= n
            assert all(b >= len(C) for C, b in cap.items())
            assert len(S)/len(tokens) == (1+D*K)/(K+1)
            cases += 1
    print(f'Overlapping quotas: {cases} exact constructions; a saturated core can '
          'be nearly the overlap multiplicity times the token budget.')


def combine_cycle_matching(C, e1, e2):
    """Replace one cycle and two disjoint non-cycle edges by two paths, if possible."""
    ce = cycle_edges(C)
    assert e1 not in ce and e2 not in ce and not set(e1) & set(e2)
    for u in e1:
        u2 = e1[0] if e1[1] == u else e1[1]
        for v in e2:
            v2 = e2[0] if e2[1] == v else e2[1]
            if u not in C or v not in C:
                continue
            i = C.index(u)
            C0 = list(C[i:]) + list(C[:i])
            j = C0.index(v)
            arc1 = C0[:j+1]
            arc2 = [u] + list(reversed(C0[j:]))
            for left, right in ((arc1, arc2), (arc2, arc1)):
                P = [u2] + left + [v2]
                if len(set(P)) != len(P):
                    continue
                assert not path_edges(P) & path_edges(right)
                assert path_edges(P) | path_edges(right) == ce | {e1, e2}
                return tuple(P), tuple(right)
    return None


def merge_cycles_and_matchings(cycles, matching):
    """Use two distinct matching edges per cycle, with backtracking."""
    matching = list(sorted(matching))
    def search(i, free, out):
        if i == len(cycles):
            return out, free
        for j, k in combinations(sorted(free), 2):
            pair = combine_cycle_matching(cycles[i], matching[j], matching[k])
            if pair is not None:
                z = search(i+1, free-{j, k}, out+list(pair))
                if z is not None:
                    return z
        return None
    result = search(0, set(range(len(matching))), [])
    assert result is not None
    paths, free = result
    paths += [matching[j] for j in sorted(free)]
    return paths


def clique_paths(N):
    assert N % 2 == 0
    paths = [tuple(C[1:]) for C in walecki(N+1)]
    target = set(combinations(range(N), 2))
    assert set().union(*(path_edges(P) for P in paths)) == target
    assert sum(len(path_edges(P)) for P in paths) == len(target)
    assert len(paths) == N//2
    return paths, []


def footprint_no_go_checks():
    """Endpoint quotas can destroy arbitrary H despite zero original cut demand."""
    tested = 0
    for m in (4, 6, 8, 10, 12):
        base, _ = clique_paths(m)
        p = len(base)
        A = list(range(m, m+p))
        Z = list(range(m+p, m+2*p))
        C = set(range(m)) | set(A)
        paths = [(A[i], Z[i])+tuple(P) for i, P in enumerate(base)]
        n = m+2*p
        assert p >= 2 and p <= n//2 and n <= 3*m
        assert all(P[0] in C and P[-1] in C and sum(v not in C for v in P) == 1
                   for P in paths)
        footprint = sum(bool(set(P) & C) and bool(set(P)-C) for P in paths)
        assert footprint == p > 1
        # Any possible nontrivial retained subpath has an endpoint in C.
        for P in paths:
            assert all(P[i] in C or P[j] in C
                       for i in range(len(P)) for j in range(i+1, len(P)))
        cap = {frozenset([v]): 1 for v in range(n)}
        set_capacity(cap, C, 1)
        kept, erased, S, _, _, _ = select(paths, cap)
        assert kept == [(A[0], Z[0])]
        H = set().union(*(path_edges(P) for P in base))
        assert H <= erased and len(erased-H) == 2*p-1
        graph = nx.Graph()
        graph.add_edges_from(erased)
        bridges = {edge(x, y) for x, y in nx.bridges(graph)}
        assert erased-H <= bridges
        assert len(S) == n
        # The paired-demand-aware selector avoids this particular obstruction.
        r = 1+(2*p-1).bit_length()
        cap2 = {frozenset([v]): r for v in range(n)}
        kept2, erased2, _, _, _, _ = select(paths, cap2, eligible=[C]*p)
        Z = {edge(x, y) for P in paths for x, y in zip(P, P[1:])
             if x not in C or y not in C}
        assert len(Z) == 2*p and len(kept2) == p and not erased2
        tested += 1
    print(f'Footprint no-go: {tested} clique examples; aggregate quota erases H, '
          'but pair-aware eligibility retains all paths.')


def cube_paths(d):
    N = 1 << d
    cs, ss = cube_partition(d)
    if d % 2:
        paths = merge_cycles_and_matchings(cs, ss)
    else:
        paths = []
        for C in cs:
            paths.append(tuple(C))
            paths.append(edge(C[-1], C[0]))
    expected = {edge(v, v^(1 << j)) for v in range(N) for j in range(d)}
    assert set().union(*(path_edges(P) for P in paths)) == expected
    assert sum(len(path_edges(P)) for P in paths) == len(expected)
    assert len(paths) <= N//2
    return paths, []


def hamming_paths():
    # K_4 square K_4 = Q_4 plus the two independent xor-3 matchings.
    base = elementary_even_cube(4)
    extra = []
    for x in (0, 1):
        for y in (0, 1):
            v = x+(y << 2)
            extra.append([v, v^3, v^3^12, v^12])
    old = base + extra[2:]
    paths = []
    for C in extra[:2]:
        paths += [tuple(C), edge(C[-1], C[0])]
    expected = {edge(v, v^z) for v in range(16) for z in (1, 2, 3, 4, 8, 12)}
    actual = set().union(*(path_edges(P) for P in paths),
                         *(cycle_edges(C) for C in old))
    assert actual == expected
    assert sum(len(path_edges(P)) for P in paths) + sum(len(cycle_edges(C)) for C in old) == len(expected)
    assert len(paths)+len(old) == 8
    return paths, old


def hierarchical_paths():
    # K_4 square Q_2: four K_4 leaf cells and two matching levels.
    cs = elementary_even_cube(4)
    matching = {edge(v, v^3) for v in range(16)}
    paths = merge_cycles_and_matchings(cs, matching)
    expected = {edge(v, v^z) for v in range(16) for z in (1, 2, 3, 4, 8)}
    assert set().union(*(path_edges(P) for P in paths)) == expected
    assert sum(len(path_edges(P)) for P in paths) == len(expected)
    assert len(paths) == 8
    return paths, []


def eligible_selector_checks():
    """Random path-specific eligibility combined with arbitrary laminar quotas."""
    rng = Random(18476413)
    rejected = exceptional_cases = 0
    for _ in range(6000):
        n = rng.randrange(3, 14)
        levels = [{i} for i in range(n)]
        current = list(levels)
        while len(current) > 1:
            current = [current[i] | (current[i+1] if i+1 < len(current) else set())
                       for i in range(0, len(current), 2)]
            levels.extend(current)
        cap = {}
        for C in levels:
            set_capacity(cap, C, rng.randrange(0, 3*len(C)+3))
        paths, occupied = [], set()
        for _j in range(3*n):
            seq = tuple(rng.sample(range(n), rng.randrange(2, min(n, 7)+1)))
            es = path_edges(seq)
            if not es & occupied and rng.randrange(3):
                paths.append(seq)
                occupied |= es
            if len(paths) >= n:
                break
        eligible = [{v for v in P if rng.randrange(2)} for P in paths]
        kept, erased, S, crossing, _, _ = select(paths, cap, eligible=eligible)
        original_of = {e: i for i, P in enumerate(paths) for e in path_edges(P)}
        for Q in kept:
            indexes = {original_of[e] for e in path_edges(Q)}
            assert len(indexes) == 1
            A = eligible[next(iter(indexes))]
            assert Q[0] in A and Q[-1] in A
        Z = {edge(x, y) for P, A in zip(paths, eligible)
             for x, y in zip(P, P[1:]) if x not in A or y not in A}
        regular = erased-Z
        core = {e for e in regular if e[0] in S and e[1] in S}
        assert regular == core | crossing and not core & crossing
        rejected += len(kept) < len(paths)
        exceptional_cases += bool(erased & Z)
    print('Path-specific eligibility: 6000 random laminar-quota cases; '
          f'{rejected} reject a path and {exceptional_cases} erase excursion edges.')


def arbitrary_cut_checks():
    """Demand monotonicity for overlapping, nonlaminar cut families."""
    rng = Random(18410399)
    erased_excursion_cases = 0
    for _ in range(5000):
        n = rng.randrange(4, 13)
        cuts = [{0, 1}, {1, 2}]
        cuts += [{v for v in range(n) if rng.randrange(2)}
                 for _j in range(rng.randrange(0, 7))]
        assert not laminar({frozenset(C): 1 for C in cuts if C})
        paths, occupied = [], set()
        for _j in range(3*n):
            P = tuple(rng.sample(range(n), rng.randrange(2, min(n, 7)+1)))
            es = path_edges(P)
            if not es & occupied and rng.randrange(3):
                paths.append(P)
                occupied |= es
            if len(paths) >= n:
                break
        elig = []
        for P in paths:
            x, y = P[0], P[-1]
            A = {v for v in range(n) if all(
                 ((x in C) != (y in C)) or ((v in C) == (x in C)) for C in cuts)}
            assert x in A and y in A
            elig.append(A)
        r_log = 1+(2*len(paths)-1).bit_length() if paths else 1
        r = r_log if rng.randrange(4) == 0 else rng.choice((1, 2, 3))
        cap = {frozenset([v]): r for v in range(n)}
        # Extra nested quotas keep their required density, independent of cuts.
        set_capacity(cap, range(n), r*n)
        set_capacity(cap, range(n//2), r*(n//2))
        kept, erased, S, crossing, _, _ = select(paths, cap, eligible=elig)
        assert r*len(S) <= 2*len(paths)
        source = {e: i for i, P in enumerate(paths) for e in path_edges(P)}
        for Q in kept:
            ids = {source[e] for e in path_edges(Q)}
            assert len(ids) == 1
            P = paths[next(iter(ids))]
            for C in cuts:
                assert not ((Q[0] in C) != (Q[-1] in C)) or \
                       ((P[0] in C) != (P[-1] in C))
        for C in cuts:
            before = sum((P[0] in C) != (P[-1] in C) for P in paths)
            after = sum((Q[0] in C) != (Q[-1] in C) for Q in kept)
            assert after <= before
        Z = {edge(x, y) for P, A in zip(paths, elig)
             for x, y in zip(P, P[1:]) if x not in A or y not in A}
        erased_excursion_cases += bool(erased & Z)
    print('Arbitrary overlapping cuts: 5000 randomized monotone-demand cases; '
          f'{erased_excursion_cases} erase excursion edges.')


def tree_demand_checks():
    """Test all 64 critical-cut subsets on the requested hard graph families."""
    T = nx.DiGraph([(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)])
    U = T.to_undirected()
    families = [
        ('clique', 16, clique_paths(16)[0]),
        ('hypercube', 32, cube_paths(5)[0]),
        ('Hamming', 16, hamming_paths()[0]),
        ('hierarchy', 16, hierarchical_paths()[0]),
        ('star', 32, [(0, v) for v in range(1, 17)]),
    ]
    total = 0
    for name, n, paths in families:
        size = n//4
        X = {t: [] for t in T}
        for i, t in enumerate((3, 4, 5, 6)):
            X[t] = list(range(i*size, (i+1)*size))
        home = {x: t for t in X for x in X[t]}
        below = {t: (set(nx.descendants(T, t)) | {t}) for t in range(1, 7)}
        cap = {frozenset([v]): 2 for v in range(n)}
        allcrit_Z = allcrit_erased = None
        for mask in range(64):
            critical = {t for t in range(1, 7) if mask & (1 << (t-1))}
            elig = []
            for P in paths:
                s0, t0 = home[P[0]], home[P[-1]]
                allowed_nodes = set(T)
                for child in critical:
                    same = (s0 in below[child]) == (t0 in below[child])
                    if same:
                        allowed_nodes &= (below[child] if s0 in below[child]
                                          else set(T)-below[child])
                route = set(nx.shortest_path(U, s0, t0))
                assert route <= allowed_nodes
                if len(critical) == 6:
                    assert route == allowed_nodes
                elig.append({x for v in allowed_nodes for x in X[v]})
            Z = {edge(x, y) for P, A in zip(paths, elig)
                 for x, y in zip(P, P[1:]) if x not in A or y not in A}
            kept, erased, S, crossing, _, _ = select(paths, cap, eligible=elig)
            source = {e: i for i, P in enumerate(paths) for e in path_edges(P)}
            for Q in kept:
                ids = {source[e] for e in path_edges(Q)}
                assert len(ids) == 1
                i = next(iter(ids))
                assert Q[0] in elig[i] and Q[-1] in elig[i]
                for child in critical:
                    old = ((home[paths[i][0]] in below[child]) !=
                           (home[paths[i][-1]] in below[child]))
                    new = ((home[Q[0]] in below[child]) !=
                           (home[Q[-1]] in below[child]))
                    assert not new or old
            assert len(crossing) <= 2*len(paths)
            if len(critical) == 6:
                allcrit_Z, allcrit_erased = len(Z), len(erased & Z)
            total += 1
        if name == 'clique':
            assert allcrit_Z >= 8*len(paths) and allcrit_erased == 0
        print(f'Tree-cut demand {name}: 64 critical subsets, '
              f'all-critical |Z|={allcrit_Z}, |D_Z|={allcrit_erased}.')
    assert total == 320


def tree_subtree(T, root, child):
    return set(nx.descendants(T, child)) | {child}


def balanced_edges(A, B, q, allowed=None):
    """A cardinality-q bipartite subgraph with quarter-degree bounds."""
    source, sink = 'source', 'sink'
    J = nx.DiGraph()
    for a in A:
        J.add_edge(source, a, capacity=len(B)//4)
    for b in B:
        J.add_edge(b, sink, capacity=len(A)//4)
    for a in A:
        for b in B:
            if allowed is None or edge(a, b) in allowed:
                J.add_edge(a, b, capacity=1)
    value, flow = nx.maximum_flow(J, source, sink)
    assert value >= q, (len(A), len(B), q, value)
    es = [edge(a, b) for a in A for b in B if flow[a].get(b, 0)]
    es = set(es[:q])
    assert len(es) == q
    deg = Counter(v for e in es for v in e)
    assert all(deg[a] <= len(B)//4 for a in A)
    assert all(deg[b] <= len(A)//4 for b in B)
    return es


def local_faults(A, B, E):
    """Adversarial-looking deterministic deletions, at most 1/8 at each end."""
    capacity = {v: len(B)//8 for v in A} | {v: len(A)//8 for v in B}
    deg, removed = Counter(), set()
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            e = edge(a, b)
            if ((i+3*j) % 7 == 0 and e in E and
                    deg[a] < capacity[a] and deg[b] < capacity[b]):
                removed.add(e); deg[a] += 1; deg[b] += 1
    R = E-removed
    rd = Counter(v for e in R for v in e)
    assert all(8*rd[a] >= 7*len(B) for a in A)
    assert all(8*rd[b] >= 7*len(A) for b in B)
    return R, len(removed)



def stress_switches_and_interfaces():
    rng = Random(1843321)
    cases = repeated_hubs = 0
    for a in (8, 12, 16, 24):
        for d in (1, 2, 4, 7, 12):
            A = list(range(a))
            B = list(range(a, a+8*d))
            full = {edge(x, y) for x in A for y in B}
            allowed, _ = local_faults(A, B, full)
            for kind in (0, 1):
                if kind == 0:
                    degree = min(d, a-1)
                    J = nx.random_regular_graph(degree, a, seed=rng.randrange(10**9))
                    demands = list(J.edges())
                else:
                    demands = [(x, x+1) for x in range(0, a, 2) for _ in range(d)]
                rng.shuffle(demands)
                usage, hub = set(), Counter()
                T = a//2
                for x, y in demands:
                    z = next(z for z in B if hub[z] <= T-2 and
                             edge(x, z) in allowed and edge(y, z) in allowed and
                             edge(x, z) not in usage and edge(y, z) not in usage)
                    usage.add(edge(x, z)); usage.add(edge(y, z)); hub[z] += 2
                assert len(usage) == 2*len(demands)
                degrees = Counter(v for e in usage for v in e)
                assert all(degrees[x] <= d for x in A)
                assert all(degrees[z] <= T for z in B)
                residue = allowed-usage
                rd = Counter(v for e in residue for v in e)
                assert all(4*rd[x] >= 3*len(B) for x in A)
                assert all(8*rd[z] >= 3*len(A) for z in B)
                repeated_hubs += any(hub[z] >= 4 for z in B)
                cases += 1
    assert repeated_hubs > 0

    # Independently exercise the elementary greedy interface-selection proof.
    interface_cases = 0
    for a in range(8, 25, 2):
        for b in range(8, 25, 2):
            A, B = list(range(a)), list(range(a, a+b))
            full = {edge(x, y) for x in A for y in B}
            allowed, _ = local_faults(A, B, full)
            q = a*b//32
            used, deg = set(), Counter()
            for _ in range(q):
                candidates = [e for e in allowed-used
                              if deg[e[0]] < b//4 and deg[e[1]] < a//4]
                assert candidates
                e = rng.choice(candidates)
                used.add(e); deg[e[0]] += 1; deg[e[1]] += 1
            assert len(used) == q
            interface_cases += 1
    print(f'Local crossbar: {cases} near-saturated, faulted multigraph-demand tests; '
          f'{repeated_hubs} reuse a hub.  Greedy interface selection: {interface_cases} cases.')


def long_cycle(adj):
    """A longest DFS back-edge cycle; return a simple vertex sequence or None."""
    visited = set()
    best = None
    for start in adj:
        if start in visited or not adj[start]:
            continue
        visited.add(start)
        stack = [(start, iter(adj[start]))]
        pos = {start: 0}
        while stack:
            v, it = stack[-1]
            try:
                w = next(it)
            except StopIteration:
                del pos[v]
                stack.pop()
                continue
            if w not in visited:
                visited.add(w)
                pos[w] = len(stack)
                stack.append((w, iter(adj[w])))
            elif w in pos:
                i = pos[w]
                if len(stack)-i >= 3 and (best is None or len(stack)-i > len(best)):
                    best = [x for x, _ in stack[i:]]
    return best


def greedy_partition(E):
    """Construct actual cycles and singleton edges, not an optimality claim."""
    adj = defaultdict(set)
    for x, y in E:
        adj[x].add(y); adj[y].add(x)
    remaining = len(E)
    bound = 2*len(adj)
    cycles = []
    while remaining > bound:
        C = long_cycle(adj)
        if C is None:
            break
        for x, y in cycle_edges(C):
            assert y in adj[x] and x in adj[y]
            adj[x].remove(y); adj[y].remove(x)
            remaining -= 1
        cycles.append(C)
    singles = {edge(x, y) for x in adj for y in adj[x] if x < y}
    assert len(singles) == remaining
    seen = set(singles)
    for C in cycles:
        es = cycle_edges(C)
        assert not es & seen
        seen |= es
    assert seen == E
    return cycles, singles


def actual_partition(expected, cycles, singles):
    seen = set()
    for C in cycles:
        es = cycle_edges(C)
        assert not es & seen
        seen |= es
    for e in singles:
        assert e not in seen
        seen.add(e)
    assert seen == expected, (len(seen), len(expected), len(seen ^ expected))


def quadratic_excursion_checks():
    """Dense actual D_Z after v's log-capacity has been exhausted."""
    outcomes = []
    for p in (16, 32, 64, 128):
        H, _ = clique_paths(2*p)
        assert len(H) == p and len({x for P in H for x in (P[0], P[-1])}) == 2*p
        v = 2*p
        private = list(range(2*p+1, 3*p+1))
        C = {v} | set(private)
        paths = [(v,)+tuple(P)+(private[i],) for i, P in enumerate(H)]
        n = 3*p+1
        r = 1+(2*p-1).bit_length()
        cap = {frozenset([x]): r for x in range(n)}
        kept, erased, S, crossing, _, _ = select(paths, cap, eligible=[C]*p)
        Z = set().union(*(path_edges(P) for P in paths))
        assert len(kept) == r and len(S) == 1 and v in S
        assert erased <= Z and len(erased) == (p-r)*(2*p+1)
        B = set(range(2*p))
        dense = {e for e in erased if e[0] in B and e[1] in B}
        attachments = erased-dense
        assert len(attachments) == 2*(p-r)
        J = nx.Graph()
        J.add_nodes_from(B)
        J.add_edges_from(dense)
        assert min(dict(J.degree()).values()) >= 2*p-1-2*r
        cycles, singles = greedy_partition(dense)
        actual_partition(erased, cycles, singles | attachments)
        outcomes.append((p, len(erased), len(cycles)+len(singles)+len(attachments)))
    print('Quadratic erased-excursion family (p, erased edges, actual pieces):', outcomes)


def test_network(name, N, paths, old_cycles, force_cluster_quota=False, faults=False,
                 opposite=False, footprint=False, paired=False):
    r = 5 if paired else 2
    T = nx.DiGraph([(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)])
    UT = T.to_undirected()
    nodes, leaves = list(range(7)), [3, 4, 5, 6]
    assert N % 4 == 0 and len(paths)+len(old_cycles) <= N//2
    group_size = N//4
    X = {t: [] for t in nodes}
    if opposite:
        left, right = [P[0] for P in paths], [P[-1] for P in paths]
        assert len(left) == len(right) == N//2
        assert len(set(left+right)) == N
        X[3], X[4] = left[:group_size], left[group_size:]
        X[5], X[6] = right[:group_size], right[group_size:]
    else:
        for i, t in enumerate(leaves):
            X[t] = list(range(i*group_size, (i+1)*group_size))
    home = {x: t for t in nodes for x in X[t]}
    assert len(home) == N

    cap = {frozenset([v]): r for v in range(N)}
    if force_cluster_quota:
        W1 = {x for t in tree_subtree(T, 0, 1) for x in X[t]}
        set_capacity(cap, W1, 2)
    eligible = None
    exceptional = set()
    if paired:
        assert not force_cluster_quota and not footprint
        assert r >= 1+(2*len(paths)-1).bit_length()
        eligible = []
        for P in paths:
            route = nx.shortest_path(UT, home[P[0]], home[P[-1]])
            A_i = {x for t in route for x in X[t]}
            eligible.append(A_i)
            exceptional |= {edge(x, y) for x, y in zip(P, P[1:])
                            if x not in A_i or y not in A_i}
    kept, erased, S, crossing, counts, tokens = select(paths, cap, eligible=eligible)
    assert len(crossing) <= 2*len(paths)
    p = len(kept)

    next_vertex = N
    A, B = {}, {}
    for t in nodes:
        a = 8*r if paired else 20
        h = 8*r+1 if paired else 12*a+1
        A[t] = list(range(next_vertex, next_vertex+a)); next_vertex += a
        B[t] = list(range(next_vertex, next_vertex+h)); next_vertex += h
    attach_blocks, crossbars = {}, {}
    fault_count = 0
    for t in nodes:
        attach_blocks[t] = {edge(x, a) for x in X[t] for a in A[t]}
        crossbars[t] = {edge(a, b) for a in A[t] for b in B[t]}
        if faults and X[t]:
            attach_blocks[t], z = local_faults(X[t], A[t], attach_blocks[t])
            fault_count += z
        if faults:
            crossbars[t], z = local_faults(A[t], B[t], crossbars[t])
            fault_count += z
    F, interfaces, thin = {}, {}, set()
    qcap = len(paths)
    footprints, original_demand = {}, {}
    for child in range(1, 7):
        below = tree_subtree(T, 0, child)
        C = {x for t in below for x in X[t]}
        footprints[child] = sum(bool(set(P) & C) and bool(set(P)-C) for P in paths)
        original_demand[child] = sum((P[0] in C) != (P[-1] in C) for P in paths)
        parent = next(T.predecessors(child))
        required = (original_demand[child] if paired else
                    (footprints[child] if footprint else qcap))
        if parent == 0:
            supply = balanced_edges(A[child], A[parent], 2*required if faults else required)
            if faults:
                deleted = set(sorted(supply)[:required])
                supply -= deleted; fault_count += len(deleted)
            interfaces[child] = set(supply); F[child] = set(supply); thin.add(child)
        else:
            interfaces[child] = {edge(a, b) for a in A[child] for b in A[parent]}
            if faults:
                interfaces[child], z = local_faults(A[child], A[parent], interfaces[child])
                fault_count += z
            F[child] = balanced_edges(A[child], A[parent], required, interfaces[child])
    allF = set().union(*F.values())
    assert sum(map(len, F.values())) == len(allF)
    Fdeg = Counter(v for e in allF for v in e)
    ell = {t: ((2*r*len(X[t])+len(A[t])-1)//len(A[t]) if X[t] else 0)
           for t in nodes}
    dt = {t: ell[t]+max((Fdeg[v] for v in A[t]), default=0) for t in nodes}
    assert all(len(B[t]) >= 8*dt[t] for t in nodes)
    assert all(len(A[t]) >= 8 for t in nodes)
    for t in leaves:
        M = min(2*len(paths), r*len(X[t]))
        assert 8*r <= len(A[t])
        assert 4*ell[t] <= len(X[t])
        initial = Counter(v for e in attach_blocks[t] for v in e)
        assert all(initial[x] >= r+(M-1)//ell[t] for x in X[t])

    # Fresh attachment edges, with bounded load per port.
    used_attach, port_load = set(), Counter()
    terminal = {}
    for i, P in enumerate(kept):
        for side, x in enumerate((P[0], P[-1])):
            t = home[x]
            a = next(a for a in A[t]
                     if port_load[a] < ell[t] and edge(x, a) in attach_blocks[t]
                     and edge(x, a) not in used_attach)
            terminal[i, side] = a
            port_load[a] += 1
            used_attach.add(edge(x, a))
    assert all(port_load[a] <= ell[t] for t in nodes for a in A[t])

    # Every tree edge has its own physical interface, used at most once.
    tree_routes, link, qedge = {}, {}, Counter()
    remaining_F = {t: iter(sorted(F[t])) for t in F}
    for i, P in enumerate(kept):
        route = nx.shortest_path(UT, home[P[0]], home[P[-1]])
        tree_routes[i] = route
        for t, u in zip(route, route[1:]):
            child = t if T.has_edge(u, t) else u
            qedge[child] += 1
            try:
                es = next(remaining_F[child])
            except StopIteration:
                raise AssertionError(('interface capacity exceeded', child, qedge[child]))
            link[i, child] = es
    assert all(qedge[t] <= len(F[t]) for t in F)
    assert all(qedge[t] <= footprints[t] for t in F)
    if footprint:
        assert any(0 < qedge[t] <= len(F[t]) < len(paths) for t in F)
        assert any(footprints[t] == len(F[t]) == qedge[t] == 0 for t in F)
    if paired:
        assert all(qedge[t] <= original_demand[t] for t in F)
        assert any(footprints[t] > len(F[t]) for t in F)
        assert any(qedge[t] > 0 for t in F)
        assert erased & exceptional
    if opposite:
        assert qedge[1] == qedge[2] == p == len(paths)
    used_interface = set(link.values())
    assert len(used_interface) == len(link)

    # Set up local pairs of physical ports; a loop needs no switch edge.
    pairs = defaultdict(list)
    for i, P in enumerate(kept):
        route = tree_routes[i]
        for j, t in enumerate(route):
            if j == 0:
                a = terminal[i, 0]
            else:
                prev = route[j-1]
                child = t if T.has_edge(prev, t) else prev
                a = next(v for v in link[i, child] if v in A[t])
            if j == len(route)-1:
                b = terminal[i, 1]
            else:
                nxt = route[j+1]
                child = t if T.has_edge(nxt, t) else nxt
                b = next(v for v in link[i, child] if v in A[t])
            pairs[t].append((i, a, b))
    local_edges, local_middle, hub_deg = set(), {}, Counter()
    for t in nodes:
        occurrences = Counter(x for _, a, b in pairs[t] for x in (a, b))
        assert all(occurrences[a] <= dt[t] for a in A[t])
        threshold = len(A[t])//2
        for i, a, b in pairs[t]:
            if a == b:
                local_middle[i, t] = None
                continue
            hub = next(z for z in B[t]
                       if hub_deg[z] <= threshold-2
                       and edge(a, z) in crossbars[t] and edge(b, z) in crossbars[t]
                       and edge(a, z) not in local_edges
                       and edge(b, z) not in local_edges)
            local_middle[i, t] = hub
            local_edges.add(edge(a, hub)); local_edges.add(edge(b, hub))
            hub_deg[hub] += 2
            assert hub_deg[hub] <= threshold

    connectors, closed = [], []
    for i, P in enumerate(kept):
        route = tree_routes[i]
        Q = [P[0], terminal[i, 0]]
        for j, t in enumerate(route):
            _, left, right = next(v for v in pairs[t] if v[0] == i)
            assert Q[-1] == left
            hub = local_middle[i, t]
            if hub is not None:
                Q.extend([hub, right])
            else:
                assert left == right
            if j < len(route)-1:
                nxt = route[j+1]
                child = t if T.has_edge(nxt, t) else nxt
                e = link[i, child]
                assert Q[-1] in e
                Q.append(e[0] if e[1] == Q[-1] else e[1])
        Q.append(P[-1])
        assert len(set(Q)) == len(Q)
        assert set(Q[1:-1]).isdisjoint(P)
        connectors.append(Q)
        C = list(P)+list(reversed(Q[1:-1]))
        assert cycle_edges(C) == path_edges(P) | path_edges(Q)
        closed.append(C)
    all_connector_edges = set(used_attach) | used_interface | local_edges
    assert sum(len(path_edges(Q)) for Q in connectors) == len(all_connector_edges)
    assert set().union(*(path_edges(Q) for Q in connectors)) == all_connector_edges if connectors else not all_connector_edges

    # Actual residual block degrees, not merely an edge-count assumption.
    blocks = []
    for t in leaves:
        R = attach_blocks[t]-all_connector_edges
        deg = Counter(v for e in R for v in e)
        assert all(4*deg[x] >= 3*len(A[t]) for x in X[t])
        assert all(8*deg[a] >= 5*len(X[t]) for a in A[t])
        blocks.append(R)
    for t in nodes:
        R = crossbars[t]-all_connector_edges
        deg = Counter(v for e in R for v in e)
        assert all(4*deg[a] >= 3*len(B[t]) for a in A[t])
        assert all(8*deg[b] >= 3*len(A[t]) for b in B[t])
        blocks.append(R)
    for t in interfaces:
        R = interfaces[t]-all_connector_edges
        if t not in thin:
            parent = next(T.predecessors(t))
            deg = Counter(v for e in R for v in e)
            assert all(8*deg[a] >= 5*len(A[parent]) for a in A[t])
            assert all(8*deg[b] >= 5*len(A[t]) for b in A[parent])
            blocks.append(R)

    helper = set().union(*attach_blocks.values(), *crossbars.values(), *interfaces.values())
    assert len(helper) == (sum(map(len, attach_blocks.values())) +
                           sum(map(len, crossbars.values())) + sum(map(len, interfaces.values())))
    H = set().union(*(path_edges(P) for P in paths), *(cycle_edges(C) for C in old_cycles))
    assert sum(len(path_edges(P)) for P in paths) + sum(len(cycle_edges(C)) for C in old_cycles) == len(H)
    assert not helper & H
    cycles = list(old_cycles)+closed
    erased_excursions = erased & exceptional
    singles = set(crossing) | erased_excursions
    core = {e for e in erased-exceptional if e[0] in S and e[1] in S}
    assert core | crossing | erased_excursions == erased
    assert not core & crossing and not erased_excursions & (core | crossing)
    cs, ss = greedy_partition(core)
    cycles += cs; singles |= ss
    for R in blocks:
        cs, ss = greedy_partition(R)
        cycles += cs
        assert not singles & ss
        singles |= ss
    for t in thin:
        R = interfaces[t]-all_connector_edges
        assert not R & singles
        singles |= R
    actual_partition(H | helper, cycles, singles)

    if name == 'hypercube':
        # With consecutive binary blocks, the Q_5 root cut is one matching.
        leftnodes = tree_subtree(T, 0, 1)
        cut = {x for t in leftnodes for x in X[t]+A[t]+B[t]}
        crossing_all = {e for e in H | helper if (e[0] in cut) != (e[1] in cut)}
        assert len(cut) <= next_vertex//2
        assert len(crossing_all) == N//2+qcap
    print(f'{name}: outside n={N}, old paths={len(paths)}, kept={p}, '
          f'tokens={len(tokens)}, core={len(S)}, vertices={next_vertex}, '
          f'edges={len(H|helper)}, actual pieces={len(cycles)+len(singles)}, '
          f'fault edges={fault_count}, max hub degree used={max(hub_deg.values(), default=0)}'
          + (f', erased excursion edges={len(erased_excursions)}' if paired else ''))
    return len(cycles)+len(singles), next_vertex


def obstruction_checks():
    # a--c and a--b--{b1,b2}. Both demands have terminal load 1.
    a, c, b, b1, b2 = range(5)
    E = {edge(a, c), edge(a, b), edge(b, b1), edge(b, b2)}
    J = nx.Graph(); J.add_edges_from(E)
    P = nx.shortest_path(J, a, b1)
    Q = nx.shortest_path(J, c, b2)
    assert edge(a, b) in path_edges(P) & path_edges(Q)
    assert sum((x == a) != (y == a) for x, y in E) == 2
    assert sum((x == c) != (y == c) for x, y in E) == 1
    assert len({a, c, b1, b2}) == 4
    # Every possible path is unique in this tree; the two laminar leaf cuts
    # each see only one separated demand despite infeasibility.
    assert nx.is_tree(J)

    # Opposite pairs on C4 satisfy every cut inequality and have a
    # unit fractional flow, but no integral edge-disjoint linkage.
    C4 = nx.cycle_graph(4)
    demand = [(0, 2), (1, 3)]
    for mask in range(16):
        S4 = {v for v in range(4) if mask & (1 << v)}
        q = sum((x in S4) != (y in S4) for x, y in demand)
        supply = sum((x in S4) != (y in S4) for x, y in C4.edges())
        assert q <= supply
    alternatives = [list(nx.all_simple_paths(C4, x, y)) for x, y in demand]
    assert all(path_edges(P) & path_edges(Q)
               for P in alternatives[0] for Q in alternatives[1])
    fractional = Counter(e for choices in alternatives for P in choices for e in path_edges(P))
    assert all(fractional[edge(x, y)] == 2 for x, y in C4.edges())

    # Connector-through-interior: a figure eight, not one simple cycle.
    x, y, z, h, k = range(5)
    P = [x, z, y]
    Q = [x, h, z, k, y]
    assert not path_edges(P) & path_edges(Q)
    bad = P+list(reversed(Q[1:-1]))
    assert len(set(bad)) < len(bad)
    C1, C2 = [x, z, h], [z, y, k]
    assert cycle_edges(C1) | cycle_edges(C2) == path_edges(P) | path_edges(Q)
    assert not cycle_edges(C1) & cycle_edges(C2)

    # Hypercubes have at most two common neighbors for distinct vertices.
    for d in range(2, 9):
        N = 1 << d
        nbr = [{v^(1 << i) for i in range(d)} for v in range(N)]
        assert max(len(nbr[x] & nbr[y]) for x, y in combinations(range(N), 2)) <= 2
    hamming_pairs = 0
    for d in (2, 3, 4):
        for k in (2, 3, 4):
            words = list(product(range(k), repeat=d))
            def neighbors(v):
                return {v[:j]+(z,)+v[j+1:] for j in range(d)
                        for z in range(k) if z != v[j]}
            Nbr = [neighbors(v) for v in words]
            for i, j in combinations(range(len(words)), 2):
                dist = sum(x != y for x, y in zip(words[i], words[j]))
                expected = k-2 if dist == 1 else (2 if dist == 2 else 0)
                assert len(Nbr[i] & Nbr[j]) == expected
                hamming_pairs += 1
    print('Obstructions: laminar cuts reuse a bridge; C4 satisfies all cuts but has no integral linkage; '
          'a connector touching its path can create two cycles; Q_2..Q_8 have codegree <=2.')
    print(f'Hamming-product codegrees: {hamming_pairs} distinct pairs checked.')


def asymptotic_counts():
    def ceil_sqrt(x):
        q = isqrt(x)
        return q + (q*q != x)
    for d in (40, 64, 128, 256, 1000, 4096):
        N, r = 1 << d, d+1
        m = 1 << ((r**3-1).bit_length())
        assert 2*m <= N
        h = d-(m.bit_length()-1)
        u = sum((1 << (h-j))*(13*ceil_sqrt(1024*r*m*(1 << j))+1)
                for j in range(h+1))
        assert 2*r**3 >= m >= r**3
        assert u*r <= 2200*N
        assert u*r >= 100*N
        assert h == d-(m.bit_length()-1)
    print('Dyadic helper counts: exact integer checks at d=40,64,128,256,1000,4096; '
          'u=Theta(N/log N), depth=Theta(log N).')


def arbitrary_m_counts():
    """Check integer support bounds with uneven leaf sizes and variable m."""
    rng = Random(1849917)
    total = 0
    for d in (24, 40, 64, 128, 256):
        for height_param in (2, 3, 5, 7, 10):
            N = (1 << (d-1)) + rng.getrandbits(d-1) + 1
            r = 1+(N-1).bit_length()
            m = 1 << (d-height_param)
            assert max(8, r) <= m <= N//2
            L = 1 << ((N//m).bit_length()-1)
            q, extra = divmod(N, L)
            groups = [q + ((i+1)*extra//L - i*extra//L) for i in range(L)]
            assert sum(groups) == N and all(m <= x <= 2*m for x in groups)
            assert abs(sum(groups[:L//2])-sum(groups[L//2:])) <= 1
            u = 0
            while groups:
                for size in groups:
                    z = isqrt(1024*r*size)
                    a = z + (z*z != 1024*r*size)
                    assert a*a >= 1024*r*size
                    u += 13*a+1
                if len(groups) == 1:
                    break
                assert len(groups) % 2 == 0
                assert all(max(x, y) <= 2*min(x, y)
                           for x, y in zip(groups[::2], groups[1::2]))
                groups = [x+y for x, y in zip(groups[::2], groups[1::2])]
            assert u*u*m <= 2200**2*N*N*r
            assert u*u*m >= 208**2*N*N*r
            total += 1
    print(f'Variable-m helper counts: {total} exact uneven-leaf arithmetic checks.')


def main():
    selector_checks()
    overlap_checks()
    footprint_no_go_checks()
    eligible_selector_checks()
    arbitrary_cut_checks()
    tree_demand_checks()
    obstruction_checks()
    stress_switches_and_interfaces()
    asymptotic_counts()
    arbitrary_m_counts()
    quadratic_excursion_checks()
    local_matching = [(0, 4), (1, 5), (2, 3), (6, 7),
                      (8, 9), (10, 11), (12, 13), (14, 15)]
    excursions = [(0, 8+i, i+1) for i in range(6)] + [(14, 16), (24, 25)]
    instances = [
        ('clique', 16, *clique_paths(16), False),
        ('clique-opposite-saturated', 16, *clique_paths(16), False, False, True),
        ('footprint-narrow-interfaces', 16, local_matching, [], False, False, False, True),
        ('paired-demand-preserved', 32, excursions, [], False, False, False, False, True),
        ('hypercube', 32, *cube_paths(5), False),
        ('Hamming', 16, *hamming_paths(), False),
        ('hierarchy', 16, *hierarchical_paths(), False),
        ('hierarchy-low-quota', 16, *hierarchical_paths(), True),
        ('star-dummy', 32, [(0, v) for v in range(1, 17)], [], False),
        ('cube-with-local-faults', 32, *cube_paths(5), False, True),
    ]
    for args in instances:
        test_network(*args)
    print('All explicit edge partitions and local congestion checks passed.')


if __name__ == '__main__':
    main()
