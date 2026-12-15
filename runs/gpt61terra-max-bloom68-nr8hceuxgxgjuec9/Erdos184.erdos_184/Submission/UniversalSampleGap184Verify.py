#!/usr/bin/env python3
"""Small, non-exhaustive checks for UniversalSampleGap184Research.md.

Checks actual edge ownership for a few bipartite constructions and selected
log-domain inequalities.  These finite checks are NOT proofs of Theorem 1 or
of any asymptotic claim; Win and CFS are external inputs to the paper proof.
"""
from collections import Counter, defaultdict
from math import ceil, exp, log, sqrt


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def cycle_edges(vs):
    assert len(vs) >= 3 and len(set(vs)) == len(vs)
    return [edge(vs[i], vs[(i + 1) % len(vs)]) for i in range(len(vs))]


def path_edges(vs):
    assert len(vs) >= 2 and len(set(vs)) == len(vs)
    return [edge(x, y) for x, y in zip(vs, vs[1:])]


def even_biclique_cycles(xs, ys):
    """Explicit partition of K_(2r,2s), with 2r <= 2s."""
    assert len(xs) % 2 == len(ys) % 2 == 0
    if not xs or not ys:
        return []
    if len(xs) > len(ys):
        xs, ys = ys, xs
    r, s = len(xs) // 2, len(ys) // 2
    result = []
    for j in range(s):
        vs = []
        for t in range(r):
            z = (j + t) % s
            vs.extend([xs[2*t], ys[2*z], xs[2*t+1], ys[2*z+1]])
        result.append(vs)
    return result


def biclique_partition(xs, ys):
    """Return simple cycles and singleton edges, allowing odd sides."""
    xs, ys = list(xs), list(ys)
    original_size = len(xs) + len(ys)
    singles = []
    if len(xs) % 2:
        x = xs.pop()
        singles.extend(edge(x, y) for y in ys)
    if len(ys) % 2:
        y = ys.pop()
        singles.extend(edge(x, y) for x in xs)
    cycles = even_biclique_cycles(xs, ys)
    assert len(cycles) + len(singles) <= 1.5 * original_size
    return cycles, singles


def path_partition_odd_side(xs, ys, dummy):
    """Partition K_(odd a, a+1), endpoints all distinct on ys."""
    assert len(xs) % 2 == 1 and len(ys) == len(xs) + 1
    assert dummy not in xs and dummy not in ys
    result = []
    for cyc in even_biclique_cycles(list(xs) + [dummy], list(ys)):
        i = cyc.index(dummy)
        result.append(cyc[i+1:] + cyc[:i])
    ends = [v for p in result for v in (p[0], p[-1])]
    assert len(ends) == len(set(ends)) == len(ys) and set(ends) == set(ys)
    assert all(len(path_edges(p)) == 2 * len(xs) for p in result)
    return result


def check_partition(pieces, target):
    counts = Counter(e for piece in pieces for e in piece)
    assert set(counts) == set(target)
    assert all(c == 1 for c in counts.values())


def by_type_partition(xs, ys, target):
    by_type = defaultdict(list)
    for y in ys:
        neighbors = tuple(x for x in xs if edge(x, y) in target)
        by_type[neighbors].append(y)
    result = []
    for neighbors, group in by_type.items():
        cycles, singles = biclique_partition(neighbors, group)
        result += [cycle_edges(c) for c in cycles] + [[e] for e in singles]
    check_partition(result, target)
    return result


def check_examples():
    for a in (3, 5, 7, 9):
        b = 2 * (a - 1) * (a + 1)
        A = list(range(a))
        B = list(range(a, a+b))
        target = {edge(x, y) for x in A for y in B}
        dummy = a+b

        # Full family of long load-one source paths.
        long_paths = []
        for i in range(0, b, a+1):
            long_paths += path_partition_odd_side(A, B[i:i+a+1], dummy)
        check_partition([path_edges(p) for p in long_paths], target)
        endpoints = [v for p in long_paths for v in (p[0], p[-1])]
        assert len(long_paths) == b//2 and len(set(endpoints)) == b

        # Sample only a few edges; remove every path hit by the sample.
        sample = {path_edges(p)[0] for p in long_paths[:3]}
        retained = [p for p in long_paths if not (set(path_edges(p)) & sample)]
        assert len(retained) >= b//2 - len(sample)
        used = set(e for p in retained for e in path_edges(p))
        remainder = target - sample - used
        completion = by_type_partition(A, B, remainder)
        assert len(completion) <= 3 * (a+b)
        check_partition([path_edges(p) for p in retained] + completion,
                        target - sample)
        # The generic length >= 2 capacity bound, not an enumeration of links.
        assert len(sample)//2 < len(retained)

        # A different joint choice: two stars, source paths, actual cycles.
        source = A[2:]
        grouped_paths = []
        for i in range(0, b, a-1):
            grouped_paths += path_partition_odd_side(source, B[i:i+a-1], dummy)
        cycles = [cycle_edges(p + [A[0]]) for p in grouped_paths]
        singles = [[edge(A[1], y)] for y in B]
        assert len(cycles) + len(singles) == 3*b//2
        check_partition(cycles + singles, target)
        print(f'a={a}, b={b}: {len(long_paths)} long paths; '
              f'{len(cycles)} repacked cycles + {len(singles)} singles')



def check_tight_source():
    for a in (3, 5, 7, 9):
        b = a * (a*a-1)
        A = list(range(a))
        B = list(range(a, a+b))
        bad = B[:a*a-1]
        good = B[a*a-1:]
        assert len(good) % (a+1) == 0 and len(bad) % 2 == 0
        sample = {edge(A[0], y) for y in bad}
        source = {edge(x, y) for x in A for y in B} - sample
        dummy = a+b
        paths = []
        for i in range(0, len(good), a+1):
            paths += path_partition_odd_side(A, good[i:i+a+1], dummy)
        cycles = even_biclique_cycles(A[1:], bad)
        check_partition([path_edges(p) for p in paths] +
                        [cycle_edges(c) for c in cycles], source)
        assert len(paths) + len(cycles) <= (a+b)//2
        ends = [x for p in paths for x in (p[0], p[-1])]
        assert len(ends) == len(set(ends)) == len(good)
        touched = {v for e in sample for v in e}
        assert set(ends).isdisjoint(touched)
        assert len(paths) >= (len(good)-a)/2
        print(f'a={a}, b={b}: {len(paths)} long isolated-endpoint paths in '
              f'a {len(paths)+len(cycles)}-piece Lovasz-sized source')

    # Mixed type groups plus a nonempty leftover T; all pieces displayed.
    A, B = list(range(3)), list(range(3, 15))
    y0, y1, y2, y3 = B[:4]
    good = B[4:]
    source_neighborhoods = {
        y0: A[:2], y1: A[:1], y2: A[:1], y3: []
    }
    target = {edge(x, y) for x in A for y in B}
    sample = {edge(x, y) for y in B[:4] for x in A
              if x not in source_neighborhoods[y]}
    source = target - sample
    paths = []
    for i in range(0, len(good), 4):
        paths += path_partition_odd_side(A, good[i:i+4], 15)
    # The odd k=1 type gives y1-A0-y2; T={y0} gives A0-y0-A1.
    pieces = [path_edges(p) for p in paths]
    pieces += [path_edges([y1, A[0], y2]), path_edges([A[0], y0, A[1]])]
    check_partition(pieces, source)
    assert len(pieces) <= (len(A)+len(B))//2
    assert {v for p in paths for v in (p[0], p[-1])}.isdisjoint(
        {v for e in sample for v in e})
    # Even if non-designated paths are processed first, the saturated-core
    # reselector keeps all designated paths: their original endpoints stay free.
    other = [[y1, A[0], y2], [A[0], y0, A[1]]]
    for threshold in (1, 2, 3):
        loads = Counter()
        for p in other[:1] + list(reversed(paths)) + other[1:]:
            available = [i for i, v in enumerate(p) if loads[v] < threshold]
            if len(available) >= 2:
                q = p[available[0]:available[-1]+1]
                loads[q[0]] += 1
                loads[q[-1]] += 1
                if p in paths:
                    assert q == p
            else:
                assert p not in paths

    print('Mixed source-neighborhood types with nonempty T: passed')


def check_inequalities():
    # This is a numerical sanity check of the displayed proof parameters,
    # not a proof of uniformity for all s.
    Q, eta = 3, 0.01
    for delta in (0.1, 0.25, 0.5, 0.9):
        eps = delta/16
        beta = delta*(1-eps)/2-eps
        assert beta > 0
        r_eta = max(1, log(3/eta)/(3*log(3)))
        K = ceil(max(12, sqrt(576/delta), 48*(Q+3)/delta,
                     4*(1+r_eta)/beta))
        coefficient = 2*exp(1)/K * (K/6)**(-delta/2)
        assert coefficient <= 0.5
        for log_s in (log(3), 10.0, 100.0, 300.0, 600.0):
            s = exp(log_s)
            k = int(K*exp((1-eps)*(log_s-log(3))))
            assert k >= (K/6)*exp((1-eps)*log_s)
            B = ceil(2*s/k)+2
            assert B <= (12/K)*exp(eps*log_s)+3+1e-9
            assert delta*k/4 >= B+Q
        r = beta*K/4-1
        assert r >= r_eta and 3*3**(-3*r) <= eta
        print(f'delta={delta:.2f}: beta={beta:.5g}, K={K}; '
              f'selected bounds pass')


if __name__ == '__main__':
    check_examples()
    check_tight_source()
    check_inequalities()
    print('All bounded sanity checks passed; no large enumeration was run.')
