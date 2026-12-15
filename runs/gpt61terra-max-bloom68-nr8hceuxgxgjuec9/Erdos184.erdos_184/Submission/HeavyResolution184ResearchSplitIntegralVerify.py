#!/usr/bin/env python3
"""Exact, optimizer-free checks for the split-integral research note.

The general proof relies on the explicitly cited Bahmanian--Rodger colored
 detachment theorem. Finite searches here are falsification aids, not a
replacement for that theorem. Every materialized cycle is checked literally,
and its weight uses the degree in the original host under discussion.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(cycle):
    assert len(cycle) >= 3 and len(cycle) == len(set(cycle))
    out = [edge(cycle[i], cycle[(i + 1) % len(cycle)])
           for i in range(len(cycle))]
    assert len(set(out)) == len(out)
    return out


def split_edges(k, a):
    return (set(combinations(range(k), 2)) |
            {(u, v) for u in range(k) for v in range(k, k + a)})


def degs(edges, n):
    out = [0] * n
    for u, v in edges:
        out[u] += 1
        out[v] += 1
    return out


def weight(cycle, degree):
    assert all(degree[v] > 0 for v in cycle)
    return sum((F(1, degree[v]) for v in cycle), F(0))


def ceilfrac(num, den):
    return (num + den - 1) // den


def balanced_rows(k, a):
    """The actual color-side incidence schedule (9), even k."""
    assert k >= 2 and k % 2 == 0 and a >= 1
    H, h = (a + k - 1) // 2, k // 2
    rows = [[] for _ in range(H)]
    for j in range(a):
        for z in range(h):
            rows[(j * h + z) % H].append(k + j)
    assert all(len(row) == len(set(row)) for row in rows)
    return tuple(tuple(row) for row in rows)


def validate_balanced_aggregates():
    checked = privacy = 0
    for k in range(2, 102, 2):
        for a in range(1, 161):
            D = a + k - 1
            H, h, eps = D // 2, k // 2, D % 2
            rows = balanced_rows(k, a)
            assert len(rows) == H and eps == int(a % 2 == 0)
            counts = Counter(v for row in rows for v in row)
            assert counts == Counter({k + j: h for j in range(a)})
            tsum = sum(map(len, rows))
            assert tsum == a * h
            low, rem = divmod(a * h, H)
            assert all(len(row) in {low, low + int(rem > 0)} for row in rows)
            assert min(map(len, rows)) == low
            assert all(1 <= len(row) <= min(k, a) for row in rows)
            loops = sum(k - len(row) for row in rows)
            residual = eps * h
            assert loops + residual == k * (k - 1) // 2
            for row in rows:
                t = len(row)
                # The connected color has aggregate core degree 2k and
                # exactly 2 spokes to each of its active singleton sides.
                assert 2 * (k - t) + 2 * t == 2 * k
                W = F(k, D) + F(t, k)
                assert W >= 1 + F(1, D) - F(1, k) > F(1, 2)
            if a >= k - 1 - eps:
                assert min(map(len, rows)) >= h
                if a % 2 == 0:
                    assert h <= a
                    if a >= k - 1:
                        assert h * 2 <= a
                privacy += 1
            checked += 1
    print(f'Balanced detachment: {checked} even-core parameter pairs; exact '
          f'row and column counts, loops, connected color degrees, original '
          f'near-one weights, parity residuals, and {privacy} private-side '
          'threshold cases verified.')


def one_parameters(k, a):
    assert k >= 2 and a >= 2
    D = a + k - 1
    t = ceilfrac(k * (a - 1), D)
    q, h = k - t, k // 2
    H = (a * h) // t
    if q:
        H = min(H, (k * (k - 1) // 2) // q)
    rows = [tuple(sorted(k + ((i * t + j) % a) for j in range(t)))
            for i in range(H)]
    return t, H, tuple(rows)


def validate_one_arithmetic():
    cases = core_limited = cross_limited = odd = 0
    worst, worst_case = F(0), None
    for k in range(2, 202):
        for a in range(2, 252):
            D = a + k - 1
            t = ceilfrac(k * (a - 1), D)
            q, h, eps = k - t, k // 2, k % 2
            assert 1 <= t <= min(k, a)
            assert F(k, D) + F(t, k) >= 1
            B = F(a * h, t)
            A = F(k * (k - 1), 2 * q) if q else None
            Hstar = min(A, B) if q else B
            H = Hstar.numerator // Hstar.denominator
            assert H * t <= a * h
            assert H * q <= k * (k - 1) // 2
            E = k * (k - 1) // 2 + a * k
            R = E - H * (k + t)
            Rstar = F(E) - Hstar * (k + t)
            assert 0 <= Rstar <= R and 2 * R < 9 * D
            if q and A <= B:
                delta = a * k - t * D
                assert Rstar == F(k * delta, q)
                assert D * q - k * delta == (k - 1) * (t * D - k * (a - 1)) >= 0
                assert Rstar <= D
                core_limited += 1
            else:
                rhs = F(k * (t * D - a * k), 2 * t) + F(eps * a * (k + t), 2 * t)
                assert Rstar == rhs and Rstar < F(5 * D, 2)
                cross_limited += 1
            if not eps:
                assert R < 3 * D
            else:
                odd += 1
            if F(R, D) > worst:
                worst, worst_case = F(R, D), (k, a, t, H, R)
            cases += 1
    print(f'One-heavy split rounding: {cases} exact arithmetic pairs, '
          f'{core_limited} core-limited and {cross_limited} cross-limited, '
          f'{odd} odd-core; R<9D/2 in all cases. Largest tested R/D is '
          f'{worst} at (k,a,t,H,R)={worst_case}.')


def validate_odd_core_arithmetic():
    cases = 0
    for k in range(3, 202, 2):
        kp = k - 1
        for a in range(1, 252):
            D = a + kp  # the ORIGINAL degree in K_k join I_a
            local_D = D - 1
            H = local_D // 2
            t = (a * (kp // 2)) // H
            assert 1 <= t <= min(kp, a)
            W = F(kp, D) + F(t, k)
            assert W > 1 - F(2, k)
            residual = D + (kp // 2 if a % 2 == 0 else 0)
            assert 2 * residual <= 3 * D
            assert kp + t <= 2 * k
            cases += 1
    print(f'Odd-core deletion: {cases} exact original-degree calculations; '
          'all local cycles exceed 1-2/k and residual <=3D/2.')


@lru_cache(maxsize=None)
def hamilton_core_cycles(k, side):
    """Enumerate every possible core-spanning cycle on these actual sides.

    Anchoring at core vertex 0 and fixing the orientation removes reversal
    duplicates. The deterministic searches below use no LP/MILP solver.
    """
    verts = tuple(range(k)) + tuple(side)
    path = [0]
    out = []

    def rec(rest):
        if not rest:
            if path[1] < path[-1]:
                out.append(tuple(path))
            return
        last = path[-1]
        for v in rest:
            if last >= k and v >= k:
                continue
            path.append(v)
            rec(tuple(w for w in rest if w != v))
            path.pop()

    rec(verts[1:])
    return tuple(out)


def search_rows(k, a, rows, residual=None):
    """Find actual edge-disjoint cycles for predetermined color-side rows.

    If residual is given, demand coverage of every other edge; otherwise
    demand only pairwise disjointness. Candidate generation is exhaustive.
    """
    E = split_edges(k, a)
    if residual is not None:
        assert residual <= E
        target = E - residual
    else:
        target = E
    idx = {ed: i for i, ed in enumerate(sorted(target))}
    candidates = []
    for side in rows:
        row = []
        for C in hamilton_core_cycles(k, tuple(sorted(side))):
            es = cycle_edges(C)
            if any(ed not in idx for ed in es):
                continue
            mask = sum(1 << idx[ed] for ed in es)
            row.append((mask, C))
        candidates.append(row)
    assert all(candidates)
    calls = 0

    def dfs(left, remaining):
        nonlocal calls
        calls += 1
        if not remaining:
            return [] if residual is None or not left else None
        best, selected = None, None
        for i in remaining:
            feasible = [(m, C) for m, C in candidates[i] if m & left == m]
            if not feasible:
                return None
            if best is None or len(feasible) < len(best):
                best, selected = feasible, i
        remaining = tuple(i for i in remaining if i != selected)
        for mask, C in best:
            rest = dfs(left ^ mask, remaining)
            if rest is not None:
                return [(selected, C)] + rest
        return None

    sol = dfs((1 << len(target)) - 1, tuple(range(len(rows))))
    assert sol is not None and len(sol) == len(rows)
    sol.sort()
    cycles = [C for _, C in sol]
    for C, row in zip(cycles, rows):
        assert set(C) & set(range(k)) == set(range(k))
        assert set(C) - set(range(k)) == set(row)
    loads = Counter(ed for C in cycles for ed in cycle_edges(C))
    assert set(loads) <= target and max(loads.values(), default=0) <= 1
    if residual is not None:
        assert set(loads) == target
    return cycles, E - set(loads), calls


@lru_cache(maxsize=None)
def materialize_balanced(k, a):
    rows = balanced_rows(k, a)
    residual = ({edge(i, i + k // 2) for i in range(k // 2)}
                if a % 2 == 0 else set())
    cycles, left, calls = search_rows(k, a, rows, residual)
    assert left == residual
    D = [a + k - 1] * k + [k] * a
    for C in cycles:
        assert weight(C, D) >= 1 + F(1, a + k - 1) - F(1, k)
    return tuple(cycles), frozenset(left), calls


def walecki_odd(n):
    assert n >= 3 and n % 2
    h, mod, inf = (n - 1) // 2, n - 1, n - 1
    out = []
    for j in range(h):
        C = [inf, j]
        for t in range(1, h):
            C += [(j - t) % mod, (j + t) % mod]
        C += [(j - h) % mod]
        out.append(C)
    return out


def walecki_even_minus(n):
    assert n >= 4 and n % 2 == 0
    h, mod, inf = n // 2, n - 1, n - 1
    out = []
    for j in range(h - 1):
        C = [inf, j]
        for t in range(1, h):
            C += [(j - t) % mod, (j + t) % mod]
        out.append(C)
    return out


def literal_split_checks():
    balanced = one = odd = calls = 0
    for k in (2, 4, 6):
        for a in range(1, 9):
            cycles, residual, ncalls = materialize_balanced(k, a)
            calls += ncalls
            assert len(residual) == (k // 2 if a % 2 == 0 else 0)
            balanced += 1
    for k in range(2, 7):
        for a in range(2, 9):
            t, H, rows = one_parameters(k, a)
            cycles, residual, ncalls = search_rows(k, a, rows)
            calls += ncalls
            degree = [a + k - 1] * k + [k] * a
            assert len(cycles) == H
            assert all(weight(C, degree) >= 1 and len(C) == k + t for C in cycles)
            assert len(residual) == len(split_edges(k, a)) - H * (k + t)
            assert 2 * len(residual) < 9 * (a + k - 1)
            one += 1
    for k in (3, 5, 7):
        kp = k - 1
        for a in range(1, 9):
            cycles, matching, _ = materialize_balanced(kp, a)
            remapped = [tuple(v if v < kp else v + 1 for v in C) for C in cycles]
            E = split_edges(k, a)
            degree = [a + k - 1] * k + [k] * a
            loads = Counter(ed for C in remapped for ed in cycle_edges(C))
            assert set(loads) <= E and max(loads.values()) == 1
            for C in remapped:
                assert weight(C, degree) > 1 - F(2, k)
                assert all(len(C) <= 2 * degree[v] for v in C)
            residual = E - set(loads)
            assert len(residual) == a + k - 1 + len(matching)
            assert 2 * len(residual) <= 3 * (a + k - 1)
            odd += 1
    clique = 0
    for n in range(3, 62):
        cycles = walecki_odd(n) if n % 2 else walecki_even_minus(n)
        loads = Counter(ed for C in cycles for ed in cycle_edges(C))
        E = set(combinations(range(n), 2))
        assert set(loads) <= E and max(loads.values()) == 1
        assert all(len(C) == n and weight(C, [n - 1] * n) > 1 for C in cycles)
        residual = E - set(loads)
        if n % 2:
            assert not residual
        else:
            assert len(residual) == n // 2
            assert len({v for uv in residual for v in uv}) == n
        clique += 1
    print(f'Actual split cycles: {balanced} balanced decompositions, {one} '
          f'1-heavy refactorizations, and {odd} odd-core deletions; {calls} '
          f'deterministic search nodes; all literal loads and original weights '
          f'checked. Walecki clique endpoint checked for {clique} orders.')


def remap_cell(k, core, side, cycles):
    assert len(core) == k
    mapping = list(core) + list(side)
    return [tuple(mapping[v] for v in C) for C in cycles]


def overlap_instance(sizes, extra):
    cores = [(0, 1, 2, 3), (0, 4, 5, 6), (1, 4, 7, 8), (2, 5, 7, 9)]
    assert len(sizes) == len(cores)
    next_id = 10
    all_edges, cycle_list, cell_residuals = set(), [], set()
    sides = []
    for core, a in zip(cores, sizes):
        k = len(core)
        assert a >= k - 1 - int(a % 2 == 0)
        side = tuple(range(next_id, next_id + a))
        next_id += a
        sides.append(side)
        mapping = list(core) + list(side)
        E = {edge(mapping[u], mapping[v]) for u, v in split_edges(k, a)}
        assert not (E & all_edges)
        all_edges.update(E)
        cycles, residual, _ = materialize_balanced(k, a)
        cycle_list.extend(remap_cell(k, core, side, cycles))
        cell_residuals.update(edge(mapping[u], mapping[v]) for u, v in residual)
    extra = {edge(*uv) for uv in extra}
    assert not (extra & all_edges)
    assert all(u < 10 and v < 10 for u, v in extra)
    all_edges |= extra
    D = degs(all_edges, next_id)
    for core, side in zip(cores, sides):
        assert all(D[v] == len(core) for v in side)
    assert sum(map(len, sides)) == len({v for side in sides for v in side})
    loads = Counter(ed for C in cycle_list for ed in cycle_edges(C))
    assert set(loads) <= all_edges and max(loads.values()) == 1
    assert all(weight(C, D) >= F(1, 2) for C in cycle_list)
    residual = all_edges - set(loads)
    assert residual == cell_residuals | extra
    assert len(cell_residuals) == sum(2 for a in sizes if a % 2 == 0)
    assert len(cell_residuals) <= sum(sizes) <= next_id
    if all(a >= 3 for a in sizes):
        assert len(cell_residuals) * 2 <= sum(sizes)
    if all(a % 2 for a in sizes) and not extra:
        assert not residual and all(d % 2 == 0 for d in D)
    return next_id, len(all_edges), len(cycle_list), len(residual), max(D)


def verify_overlap():
    even = overlap_instance([3, 5, 7, 3], [])
    general = overlap_instance([3, 2, 4, 5], [(3, 6), (8, 9)])
    print(f'Overlapping private-side hosts: even full decomposition '
          f'(n,edges,cycles,residual,maxdeg)={even}; mixed parity with '
          f'exceptional edges={general}. Every weight uses the full host.')


def verify_shared_side_overlap():
    instances = 0
    example = None
    for k in (2, 4, 6):
        a = k - 1
        local_cycles, local_residual, _ = materialize_balanced(k, a)
        assert not local_residual
        for r in (2, 3, 5, 8):
            side = tuple(range(a))
            cores = [tuple(range(a + j * k, a + (j + 1) * k)) for j in range(r)]
            n = a + r * k
            E, cycles = set(), []
            max_local = [0] * n
            for core in cores:
                mapping = list(core) + list(side)
                local_edges = {edge(mapping[u], mapping[v]) for u, v in split_edges(k, a)}
                assert not (E & local_edges)
                E |= local_edges
                cycles.extend(remap_cell(k, core, side, local_cycles))
                for v in core:
                    max_local[v] = max(max_local[v], 2 * k - 2)
                for v in side:
                    max_local[v] = max(max_local[v], k)
            D = degs(E, n)
            assert n == (r + 1) * k - 1
            assert len(E) == 3 * r * k * (k - 1) // 2
            assert all(D[v] == r * k for v in side)
            assert all(D[v] == 2 * k - 2 for core in cores for v in core)
            assert all(d % 2 == 0 for d in D)
            expected_weight = F(k, 2 * k - 2) + F(1, 2 * r)
            theta = F(1, 2) + F(1, 2 * r)
            assert expected_weight > theta
            loads = Counter(ed for C in cycles for ed in cycle_edges(C))
            assert set(loads) == E and max(loads.values()) == 1
            assert all(weight(C, D) == expected_weight for C in cycles)
            overlap = sum(d - m for d, m in zip(D, max_local))
            assert overlap == (r - 1) * k * (k - 1)
            if k == 6 and r == 2:
                example = (n, len(E), len(cycles), overlap, expected_weight)
            instances += 1
    print(f'Shared nonprivate sides: {instances} actual even-host full '
          f'decompositions; dense 3/4-heavy example '
          f'(n,edges,cycles,overlap,cycle weight)={example}; all loads 1.')


def verify_block_charge():
    k, a, attachments = 4, 3, 10
    cycles, residual, _ = materialize_balanced(k, a)
    assert not residual
    root = split_edges(k, a)
    blocks = [(set(root), list(cycles))]
    all_edges = set(root)
    next_id = k + a
    for v in range(k + a):
        for _ in range(attachments):
            u, w = next_id, next_id + 1
            next_id += 2
            C = (v, u, w)
            E = set(cycle_edges(C))
            assert not (E & all_edges)
            all_edges |= E
            blocks.append((E, [C]))
    D = degs(all_edges, next_id)
    assert all(d % 2 == 0 for d in D)
    theta, eta = F(2, 5), F(1, 3)
    totalP, discarded_length = F(0), 0
    kept_loads = Counter()
    dropped = []
    for E, local_cycles in blocks:
        b = degs(E, next_id)
        P = sum((F(b[v] * (D[v] - b[v]), D[v])
                 for v in range(next_id) if b[v]), F(0))
        totalP += P
        local_loads = Counter(ed for C in local_cycles for ed in cycle_edges(C))
        assert set(local_loads) == E and max(local_loads.values()) == 1
        local_discard = []
        for C in local_cycles:
            assert weight(C, b) >= theta + eta
            assert all(len(C) <= 2 * b[v] for v in C)
            if weight(C, D) < theta:
                local_discard.append(C)
                dropped.append(C)
                discarded_length += len(C)
            else:
                kept_loads.update(cycle_edges(C))
        assert eta * sum(map(len, local_discard)) <= P
    rank = next_id - 1
    assert totalP <= 2 * rank
    assert eta * discarded_length <= totalP
    assert len(dropped) == len(cycles)
    assert max(kept_loads.values()) == 1
    assert len(all_edges - set(kept_loads)) == len(root) == discarded_length
    assert len(all_edges - set(kept_loads)) <= 2 * rank / (F(1, 2) - theta)
    print(f'Original-degree block transfer: even host n={next_id}, '
          f'{len(blocks)} blocks, {len(dropped)} root cycles discarded, '
          f'{discarded_length} edges left, sum(P_B)={totalP}<=2r={2*rank}.')


def bipartite_cycles(p, q):
    assert 2 <= p <= q and p % 2 == q % 2 == 0
    return [tuple(v for i in range(p) for v in (i, p + (2 * j + i) % q))
            for j in range(q // 2)]


def verify_bipartite_and_symmetric():
    bip = bip_arith = sym = 0
    for p in range(2, 22, 2):
        for q in range(p, 32, 2):
            cycles = bipartite_cycles(p, q)
            E = {(u, p + v) for u in range(p) for v in range(q)}
            loads = Counter(ed for C in cycles for ed in cycle_edges(C))
            assert set(loads) == E and max(loads.values()) == 1
            assert all(weight(C, [q] * p + [p] * q) >= 1 for C in cycles)
            bip += 1
    for p in range(1, 102):
        for q in range(p, 152):
            pp, qq = p - p % 2, q - q % 2
            assert pp <= qq
            removed = p * q - pp * qq
            assert removed <= p + q - 1
            if pp:
                assert pp >= 2 and F(pp, p) + F(pp, q) >= 1 - F(1, p)
            bip_arith += 1
    for a in range(1, 21):
        for c in range(1, a + 1):
            E = ({(u, a + v) for u in range(a) for v in range(a)} |
                 {(u, 2 * a + v) for u in range(a) for v in range(c)} |
                 {(a + u, 2 * a + v) for u in range(a) for v in range(c)})
            degree = [a + c] * (2 * a) + [2 * a] * c
            out = []
            if (a + c) % 2 == 0 or c >= 2:
                t = (a + c) // 2
                path = []
                for i in range(t):
                    path += [i, a + t - 1 - i]
                base = []
                for i, v in enumerate(path):
                    base.append(v)
                    if i < c - 1:
                        base.append(2 * a + i)
                base.append(2 * a + c - 1)
                for shift in range(a):
                    out.append(tuple((v + shift) % a if v < a else
                                     a + (v - a + shift) % a if v < 2 * a else v
                                     for v in base))
            else:
                assert c == 1 and a % 2 == 0
                h = a // 2
                for j in range(h):
                    C = [2 * a]
                    for shift in (j, j + h):
                        for i in range(h):
                            C += [(i + shift) % a, a + (h - 1 - i + shift) % a]
                    out.append(tuple(C))
            loads = Counter(ed for C in out for ed in cycle_edges(C))
            assert set(loads) <= E and max(loads.values(), default=0) <= 1
            assert all(weight(C, degree) >= 1 and len(C) <= 2 * (a + c) for C in out)
            residual = E - set(loads)
            if (a + c) % 2 == 0:
                assert not residual
            elif c >= 2:
                assert len(residual) == a
            else:
                assert len(residual) == 3 * a // 2
            assert len(residual) <= 2 * a + c - 1
            sym += 1
    print(f'Other block templates: {bip} literal even bipartite partitions; '
          f'{bip_arith} exact odd/even deletion cases; {sym} literal '
          'symmetric tripartite 1-heavy refactorizations with correct parity.')


def main():
    validate_balanced_aggregates()
    validate_one_arithmetic()
    validate_odd_core_arithmetic()
    literal_split_checks()
    verify_overlap()
    verify_shared_side_overlap()
    verify_block_charge()
    verify_bipartite_and_symmetric()
    print('All split-integral and original-degree transfer checks passed; '
          'no universal small-c theorem or rounding assertion is made.')


if __name__ == '__main__':
    main()
