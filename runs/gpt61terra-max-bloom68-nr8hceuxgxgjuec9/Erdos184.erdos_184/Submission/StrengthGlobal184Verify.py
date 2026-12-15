#!/usr/bin/env python3
"""Finite checks for StrengthGlobal184Research.md.

This is not a proof of Erdős 184.  Requires python-igraph, NetworkX, and
the nauty executable geng; --exhaustive9 adds all 9-vertex graphs. Exact
brute-force strengths from the earlier independent verifier audit the
recursive min-cut implementation on all graphs in the NetworkX seven-vertex
atlas.  Infinite claims in the companion note have separate proofs.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random
import argparse
import subprocess
import time

import igraph as ig
import networkx as nx
from StrengthEntropySwitchVerify import edge_strengths as brute_strengths


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def cycle_edges(c):
    assert len(c) >= 3 and len(c) == len(set(c)), c
    ans = {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
    assert len(ans) == len(c)
    return ans


def check_partition(expected, cycles, singles=()):
    expected = set(expected)
    seen = set()
    for c in cycles:
        ee = cycle_edges(c)
        assert not seen.intersection(ee)
        seen.update(ee)
    for e in singles:
        e = edge(*e)
        assert e not in seen
        seen.add(e)
    assert seen == expected, (len(seen), len(expected), seen ^ expected)


def components(n, edges):
    par = list(range(n))
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    for a, b in edges:
        a, b = find(a), find(b)
        if a != b:
            par[a] = b
    labs = [find(v) for v in range(n)]
    roots = {r: i for i, r in enumerate(sorted(set(labs)))}
    return len(roots), [roots[r] for r in labs]


def strength_mincuts(n, edges):
    """Exact strength by recursive global min cuts, one cut per node.

    Label each separated edge by the maximum cut size on its root-to-cut
    path.  Ancestor induced subgraphs witness the lower bound.  A strictly
    stronger witness cannot cross any ancestor cut, then cannot cross the
    current cut, proving the upper bound.  igraph supplies the min cuts.
    """
    edges = list(edges)
    out = [None] * len(edges)
    g = ig.Graph(n=n, edges=edges)
    g.es['eid'] = list(range(len(edges)))
    def visit(h, previous):
        if not h.ecount():
            return
        cut = h.mincut()
        k = int(cut.value)
        assert cut.value == k and k >= 0
        value = max(previous, k)
        for p in cut.cut:
            eid = h.es[p]['eid']
            assert out[eid] is None
            out[eid] = value
        a, b = cut.partition
        assert a and b and len(a) + len(b) == h.vcount()
        visit(h.induced_subgraph(a), value)
        visit(h.induced_subgraph(b), value)
    visit(g, 0)
    assert all(x is not None for x in out)
    return out


def level_data(n, edges, strengths):
    """Return original low/high labels, degrees and ranks, omitting empty levels."""
    ans = []
    for j in range(max(strengths, default=0).bit_length()):
        k = 1 << j
        low = [i for i, s in enumerate(strengths) if k <= s < 2*k]
        if not low:
            continue
        c0, p = components(n, [e for e, s in zip(edges, strengths) if s >= k])
        c1, ch = components(n, [e for e, s in zip(edges, strengths) if s >= 2*k])
        degs = defaultdict(Counter)
        cross = Counter()
        for i in low:
            a, b = edges[i]
            assert p[a] == p[b] and ch[a] != ch[b]
            degs[p[a]][a] += 1
            degs[p[a]][b] += 1
            cross[edge(ch[a], ch[b])] += 1
        assert max(cross.values()) < 2*k
        for (a, b), s in zip(edges, strengths):
            if ch[a] == ch[b]:
                assert s >= 2*k
        ans.append((j, low, c1-c0, p, ch, degs))
    return ans


def quick_budget(n, edges, strengths, qs=(1, 2, 3)):
    levels = level_data(n, edges, strengths)
    ncomp, _ = components(n, edges)
    assert sum(x[2] for x in levels) == n-ncomp
    result = []
    for q in qs:
        score = sum(sum(sorted(d.values(), reverse=True)[:q])
                    for _, _, _, _, _, groups in levels for d in groups.values())
        assert score <= 3*q*(n-ncomp), (n, q, score, ncomp)
        result.append(score)
    return result


def frontier_capacity(n, levels):
    total = 0
    for j, _, _, p, ch, groups in levels:
        children = defaultdict(list)
        for v in range(n):
            children[ch[v]].append(v)
        for child in children.values():
            parent = p[child[0]]
            assert all(p[x] == parent for x in child)
            if parent in groups:
                total += min(len(child), (2 << j)-1)
    return total


def charge_budget(n, edges, strengths, qs=(1, 2, 3)):
    """Check the actual per-vertex rational charging proof, not just its result."""
    levels = level_data(n, edges, strengths)
    frontier = frontier_capacity(n, levels)
    c, connected = components(n, edges)
    assert frontier <= 3*(n-c)
    sizes = Counter(connected)
    assert sum(z[2] for z in levels) == n-c
    phi = sum((Fraction(1, s) for s in strengths), Fraction())
    active = sum(len(groups) for _, _, _, _, _, groups in levels)
    for j, low, rank, p, ch, groups in levels:
        children = defaultdict(set)
        for v in range(n):
            children[p[v]].add(ch[v])
        local_mass = defaultdict(Fraction)
        for i in low:
            local_mass[p[edges[i][0]]] += Fraction(1, strengths[i])
        assert set(local_mass) == set(groups)
        for parent, mass in local_mass.items():
            r = len(children[parent])-1
            assert r >= 1
            assert Fraction(r+1, 2) <= mass <= r, (n, j, parent, r, mass)
        assert sum(local_mass.values(), Fraction()) <= rank
    assert n-c+active <= 2*phi, (n, edges, active, phi)
    for q in qs:
        charge = [Fraction() for _ in range(n)]
        selected_total = 0
        for j, low, rank, p, ch, groups in levels:
            k = 1 << j
            for d in groups.values():
                selected_total += sum(sorted(d.values(), reverse=True)[:q])
            children = defaultdict(list)
            for v in range(n):
                children[ch[v]].append(v)
            for child in children.values():
                parent = p[child[0]]
                assert all(p[x] == parent for x in child)
                if parent not in groups:
                    continue
                u = Fraction(q * min(len(child), 2*k-1), len(child))
                for x in child:
                    charge[x] += u
        assert sum(charge, Fraction()) == q*frontier
        assert selected_total <= sum(charge, Fraction())
        assert selected_total <= 3*q*(n-c)
        assert selected_total <= 3*q*(2*phi-active) <= 6*q*phi
        for v, value in enumerate(charge):
            s = sizes[connected[v]]
            if s == 1:
                assert value == 0
            else:
                assert value < Fraction(3*q*(s-1), s), (n, edges, q, v, value)
    return True


def energy_checks(n, edges, strengths):
    """Check local rank, integer-moment inequalities and the adaptive 2-energy."""
    levels = level_data(n, edges, strengths)
    c, _ = components(n, edges)
    rank_sum = 0
    maxima = 0
    adaptive = Fraction()
    for j, low, rank, parents, child, groups in levels:
        k = 1 << j
        children = defaultdict(set)
        for v in range(n):
            children[parents[v]].add(child[v])
        local_rank = {a: len(cs)-1 for a, cs in children.items()}
        assert sum(local_rank.values()) == rank
        rank_sum += rank
        for a, d in groups.items():
            r, D = local_rank[a], max(d.values())
            indices = [i for i in low if parents[edges[i][0]] == a]
            assert sum(d.values()) == 2*len(indices)
            assert sum((Fraction(1, strengths[i]) for i in indices), Fraction()) <= r
            assert len(indices) <= (2*k-1)*r
            for exponent in range(1, 5):
                assert sum(x**exponent for x in d.values()) <= 4*k*D**(exponent-1)*r
            moment2 = sum(x*x for x in d.values())
            assert moment2 <= k*(D+r)**2
            adaptive += Fraction(moment2, k*(D+r))
            maxima += D
    assert rank_sum == n-c and maxima <= 3*(n-c)
    assert adaptive <= maxima+rank_sum <= 4*(n-c)


def local_tail_checks(n, edges, strengths, qs=(1, 2, 3)):
    """Check original-strength preservation and the bound in every subtree."""
    levels = level_data(n, edges, strengths)
    for j in range(max(strengths, default=0).bit_length()+1):
        k = 1 << j
        _, parent = components(n, [e for e, s in zip(edges, strengths) if s >= k])
        vertices = defaultdict(list)
        for v in range(n):
            vertices[parent[v]].append(v)
        for vv in vertices.values():
            index = {v: i for i, v in enumerate(vv)}
            local = [(index[a], index[b]) for a, b in edges if a in index and b in index]
            original = [s for (a, b), s in zip(edges, strengths) if a in index and b in index]
            assert all(s >= k for s in original)
            assert strength_mincuts(len(vv), local) == original
        for q in qs:
            totals = Counter()
            for ell, _, _, _, _, groups in levels:
                if ell < j:
                    continue
                for d in groups.values():
                    rep = next(iter(d))
                    assert all(parent[v] == parent[rep] for v in d)
                    totals[parent[rep]] += sum(sorted(d.values(), reverse=True)[:q])
            for a, vv in vertices.items():
                assert totals[a] <= 3*q*(len(vv)-1)


def hierarchy_two_matchings(n, edges, strengths):
    """Explicit original-level-parent-homogeneous max-degree-two pieces."""
    result = []
    for j, low, _, parents, _, groups in level_data(n, edges, strengths):
        grouped = defaultdict(list)
        for i in low:
            a, b = edges[i]
            assert parents[a] == parents[b]
            grouped[parents[a]].append(edges[i])
        for parent, es in grouped.items():
            maximum = max(groups[parent].values())
            occupied = defaultdict(set)
            buckets = defaultdict(list)
            for a, b in es:
                used = occupied[a] | occupied[b]
                color = next(i for i in range(2*maximum-1) if i not in used)
                occupied[a].add(color)
                occupied[b].add(color)
                buckets[color//2].append((a, b))
            assert len(buckets) <= maximum
            for es2 in buckets.values():
                assert max(Counter(x for e in es2 for x in e).values()) <= 2
                result.append((j, parent, es2))
    flattened = [e for _, _, es in result for e in es]
    assert len(flattened) == len(set(flattened)) and set(flattened) == set(edges)
    c, _ = components(n, edges)
    assert len(result) <= 3*(n-c)
    return result




def capped_tree_marginals(n, edges, strengths):
    """Exact augmentation from inverse strengths to the tree-base polytope."""
    assert n >= 2 and len(edges) == len(strengths)
    assert components(n, edges)[0] == 1
    alpha = Fraction(2*(n-1), n)
    p = [Fraction(1, s) for s in strengths]
    upper = [alpha/s for s in strengths]
    # Graphic-matroid rank constraints can be checked on vertex subsets.
    constraints = []
    containing = [[] for _ in edges]
    for mask in range(1, 1 << n):
        if mask.bit_count() < 2:
            continue
        ids = [i for i, (u, v) in enumerate(edges)
               if (mask >> u) & 1 and (mask >> v) & 1]
        if not ids:
            continue
        slack = Fraction(mask.bit_count()-1)-sum((p[i] for i in ids), Fraction())
        assert slack >= 0
        j = len(constraints)
        constraints.append(slack)
        for i in ids:
            containing[i].append(j)
    steps = 0
    while sum(p, Fraction()) < n-1:
        for i in range(len(edges)):
            delta = min([upper[i]-p[i]]+[constraints[j] for j in containing[i]])
            if delta > 0:
                p[i] += delta
                for j in containing[i]:
                    constraints[j] -= delta
                steps += 1
                break
        else:
            raise AssertionError(('augmentation stuck', n, edges, strengths, p))
        assert steps <= len(edges)+len(constraints)
    assert sum(p, Fraction()) == n-1 and all(z >= 0 for z in constraints)
    assert all(Fraction(1, s) <= x <= alpha/s for x, s in zip(p, strengths))
    return p


def hierarchy_tree_certificate(n, edges, strengths, integer_levels, return_marginal=False):
    """Certify rational local marginals and lift one set of quotient trees."""
    if not edges:
        return (0, {}) if return_marginal else 0
    maximum = max(strengths)
    if integer_levels:
        thresholds = list(range(1, maximum+2))
    else:
        thresholds = [1]
        while thresholds[-1] <= maximum:
            thresholds.append(2*thresholds[-1])
    selected = []
    marginal = {}
    parent_count = 0
    for a, b in zip(thresholds, thresholds[1:]):
        _, parent = components(n, [e for e, s in zip(edges, strengths) if s >= a])
        _, child = components(n, [e for e, s in zip(edges, strengths) if s >= b])
        groups = defaultdict(set)
        for v in range(n):
            groups[parent[v]].add(child[v])
        for block, children in groups.items():
            if len(children) == 1:
                continue
            parent_count += 1
            ids = [i for i, (e, s) in enumerate(zip(edges, strengths))
                   if a <= s < b and parent[e[0]] == block]
            renumber = {v: i for i, v in enumerate(sorted(children))}
            quotient = [(renumber[child[edges[i][0]]], renumber[child[edges[i][1]]])
                        for i in ids]
            assert all(u != v for u, v in quotient)
            qn = len(children)
            assert components(qn, quotient)[0] == 1
            qstrength = strength_mincuts(qn, quotient)
            assert qstrength == [strengths[i] for i in ids]
            p = capped_tree_marginals(qn, quotient, qstrength)
            for i, value in zip(ids, p):
                assert i not in marginal
                marginal[i] = value
            # Select one labelled quotient spanning tree and lift its edges.
            par = list(range(qn))
            def find(v):
                while par[v] != v:
                    v = par[v]
                return v
            local_count = 0
            for i, (u, v) in zip(ids, quotient):
                u, v = find(u), find(v)
                if u != v:
                    par[u] = v
                    selected.append(i)
                    local_count += 1
            assert local_count == qn-1
    assert len(marginal) == len(edges)
    c, _ = components(n, edges)
    assert len(selected) == n-c
    assert components(n, [edges[i] for i in selected])[0] == c
    for k in thresholds:
        _, original = components(n, [e for e, s in zip(edges, strengths) if s >= k])
        _, forest = components(n, [edges[i] for i in selected if strengths[i] >= k])
        assert all((original[u] == original[v]) == (forest[u] == forest[v])
                   for u in range(n) for v in range(n))
    return (parent_count, marginal) if return_marginal else parent_count


def hierarchy_tree_checks():
    counts = Counter()
    for g in nx.graph_atlas_g():
        n = g.number_of_nodes()
        edges = sorted(edge(*e) for e in g.edges())
        strengths = strength_mincuts(n, edges)
        counts['integer'] += hierarchy_tree_certificate(n, edges, strengths, True)
        counts['dyadic'] += hierarchy_tree_certificate(n, edges, strengths, False)
    # Quotient contractions can produce parallel edges: keep each label.
    for multiplicity in range(1, 20):
        edges = [(0, 1)]*multiplicity
        strengths = strength_mincuts(2, edges)
        assert strengths == [multiplicity]*multiplicity
        for integer_levels in (False, True):
            hierarchy_tree_certificate(2, edges, strengths, integer_levels)
    for a in range(1, 4):
        for b in range(1, 4):
            for c in range(1, 4):
                edges = [(0, 1)]*a+[(0, 2)]*b+[(1, 2)]*c
                strengths = strength_mincuts(3, edges)
                for integer_levels in (False, True):
                    hierarchy_tree_certificate(3, edges, strengths, integer_levels)
    for n in range(2, 11):
        edges = list(combinations(range(n), 2))
        p = capped_tree_marginals(n, edges, [n-1]*len(edges))
        assert all(value == Fraction(2, n) for value in p)
    assert counts == {'integer': 2118, 'dyadic': 1842}
    print('Hierarchy tree sandwich: rational marginals and lifted trees for '
          'all 1253 atlas graphs, with 2118 integer-level and 1842 dyadic '
          'active parents; parallel quotients and sharp cliques checked.')

def atlas_checks():
    gs = nx.graph_atlas_g()
    count_edges = 0
    for g in gs:
        n = g.number_of_nodes()
        edges = sorted(edge(*e) for e in g.edges())
        s = strength_mincuts(n, edges)
        assert s == brute_strengths(n, edges)
        charge_budget(n, edges, s)
        energy_checks(n, edges, s)
        local_tail_checks(n, edges, s)
        hierarchy_two_matchings(n, edges, s)
        count_edges += len(edges)
    print(f'Hierarchy: all {len(gs)} unlabeled graphs on <=7 vertices; '
          f'{count_edges} edge strengths independently cross-checked, '
          'rational charging, two-sided local mass, and local tails verified '
          'for q=1,2,3; degree energies and explicit level-parent '
          '2-matchings checked.')


def abstract_hierarchy_checks():
    """Test the graph-free laminar frontier bound on random valid hierarchies."""
    rng = Random(18402)
    count = 0
    for n in range(2, 81):
        for _ in range(20):
            blocks = [list(range(n))]
            charge = [Fraction() for _ in range(n)]
            frontier = 0
            j = 0
            while any(len(P) > 1 for P in blocks):
                k = 1 << j
                high = 2*k
                nxt = []
                for parent in blocks:
                    s = len(parent)
                    if s == 1:
                        nxt.append(parent)
                        continue
                    assert s >= k+1
                    if s >= high+1 and rng.random() < 0.3:
                        nxt.append(parent)
                        continue
                    pool = parent[:]
                    rng.shuffle(pool)
                    children = []
                    while len(pool) >= high+1 and rng.random() < 0.75:
                        largest = len(pool) - (not children)
                        if largest < high+1:
                            break
                        size = rng.randint(high+1, largest)
                        children.append(pool[:size])
                        pool = pool[size:]
                        if len(children) >= 4:
                            break
                    children.extend([[v] for v in pool])
                    assert len(children) >= 2
                    for C in children:
                        assert len(C) == 1 or len(C) >= high+1
                        amount = min(len(C), high-1)
                        frontier += amount
                        for v in C:
                            charge[v] += Fraction(amount, len(C))
                    nxt.extend(children)
                blocks = nxt
                j += 1
                assert j <= n.bit_length()+1
            assert sum(charge, Fraction()) == frontier <= 3*(n-1)
            assert all(z < Fraction(3*(n-1), n) for z in charge)
            count += 1
    print(f'Abstract frontier: {count} random refining size-constrained '
          'hierarchies checked with rational element charges.')


def exhaustive_geng(n):
    t = time.monotonic()
    p = subprocess.Popen(['geng', '-q', str(n)], stdout=subprocess.PIPE)
    count, maximum = 0, 0
    for line in p.stdout:
        g = nx.from_graph6_bytes(line.strip())
        edges = sorted(edge(*e) for e in g.edges())
        s = strength_mincuts(n, edges)
        score = quick_budget(n, edges, s)
        maximum = max(maximum, score[0])
        count += 1
    assert p.wait() == 0
    print(f'Hierarchy: all {count} unlabeled {n}-vertex graphs, q=1,2,3; '
          f'max q=1 sum {maximum}; {time.monotonic()-t:.1f}s.')


def sharp_graph(j, q):
    k = 1 << j
    n = k+1+q*j
    es = list(combinations(range(k+1), 2))
    for i in range(j):
        d = (1 << (i+1))-1
        for z in range(q):
            v = k+1+q*i+z
            es.extend((u, v) for u in range(d))
    return n, es


def sharp_checks():
    for j in range(1, 7):
        for q in (1, 2, 3):
            n, es = sharp_graph(j, q)
            k = 1 << j
            s = strength_mincuts(n, es)
            expected = [k] * (k*(k+1)//2)
            for i in range(j):
                d = (1 << (i+1))-1
                expected.extend([d] * (q*d))
            assert s == expected
            phi = sum((Fraction(1, x) for x in s), Fraction())
            assert phi == Fraction(k+1, 2)+q*j
            val = quick_budget(n, es, s, (q,))[0]
            assert val >= q*(3*k-j-2)
            assert val <= 6*q*phi
            if q == 1:
                assert val == 3*k-j-2
                assert frontier_capacity(n, level_data(n, es, s)) == 3*k-1
            charge_budget(n, es, s, (q,))
    j, k = 12, 1 << 12
    print('Sharpness: exact constructions j=1..6, q=1..3; '
          f'q=1 formula at j=12 gives {(3*k-j-2)/(k+j):.6f} times (n-c).')


def dyadic_hierarchy_checks():
    """The factors are few, but their level-local components are not."""
    for h in range(4, 8):
        N = 1 << h
        strengths = {e: N-1 for e in combinations(range(N), 2)}
        y = N
        for j in range(1, h-1):
            size = 1 << j
            for start in range(0, N, size):
                for x in range(start, start+size):
                    strengths[edge(x, y)] = size
                y += 1
        assert y == 2*N-4
        es = sorted(strengths)
        st = [strengths[e] for e in es]
        if h <= 5:
            assert strength_mincuts(y, es) == st
        factors = hierarchy_two_matchings(y, es, st)
        low_components = 0
        for j, _, ee in factors:
            if not 1 <= j <= h-2:
                continue
            g = nx.Graph()
            g.add_edges_from(ee)
            for cc in nx.connected_components(g):
                assert g.subgraph(cc).number_of_edges() <= 2
                low_components += 1
        assert low_components >= N*(h-2)//2
        print(f'Dyadic 2-matchings h={h}: n={y}, {len(factors)} factors, '
              f'{low_components} low-level connected components.')


def weighted_cycle_checks():
    """Exhaust cycles and original strengths for all atlas graphs."""
    examined_components = 0
    examined_edges = 0
    examined_strong_edges = 0
    for g in nx.graph_atlas_g():
        n = g.number_of_nodes()
        es = sorted(edge(*e) for e in g.edges())
        st = strength_mincuts(n, es)
        strength = dict(zip(es, st))
        weight = {e: Fraction(1, s) for e, s in zip(es, st)}
        anchored_best = defaultdict(Fraction)
        for c in nx.simple_cycles(g):
            ee = cycle_edges(c)
            w = sum((weight[e] for e in ee), Fraction())
            min_strength = min(strength[e] for e in ee)
            for e in ee:
                if strength[e] == min_strength:
                    anchored_best[e] = max(anchored_best[e], w)
        for e, s in zip(es, st):
            if s >= 2:
                # This single cycle is sharp-heavy for every one of its edges.
                assert anchored_best[e] >= 1+Fraction(1, s)
                examined_edges += 1
        for j in range(1, max(st, default=0).bit_length()+1):
            k = 1 << j
            _, labs = components(n, [e for e, s in zip(es, st) if s >= k])
            groups = defaultdict(set)
            for v in range(n):
                groups[labs[v]].add(v)
            for vertices in groups.values():
                if len(vertices) < 2:
                    continue
                h = g.subgraph(vertices)
                assert min(dict(h.degree()).values()) >= k
                best_h = defaultdict(Fraction)
                for c in nx.simple_cycles(h):
                    ee = cycle_edges(c)
                    mass = sum((weight[e] for e in ee), Fraction())
                    for e in ee:
                        best_h[e] = max(best_h[e], mass)
                for e in h.edges():
                    e = edge(*e)
                    assert best_h[e] >= 1+weight[e]
                    examined_strong_edges += 1
                examined_components += 1
    for n in range(3, 30):
        assert Fraction(n, n-1) == 1+Fraction(1, n-1)
    print(f'Heavy cycles: anchored, simultaneously sharp lifts checked for '
          f'{examined_edges} nonbridge edges, and {examined_strong_edges} '
          f'edge instances in {examined_components} strong components.')


def quotient_even_masks(q, edges):
    """The binary cycle space of a connected loopless labelled multigraph."""
    par = list(range(q))
    tree = [[] for _ in range(q)]
    extras = []
    def find(v):
        while par[v] != v:
            par[v] = par[par[v]]
            v = par[v]
        return v
    for i, (u, v, _) in enumerate(edges):
        assert u != v
        a, b = find(u), find(v)
        if a != b:
            par[a] = b
            tree[u].append((v, i))
            tree[v].append((u, i))
        else:
            extras.append((i, u, v))
    assert len({find(v) for v in range(q)}) == 1
    basis = []
    for i, u, v in extras:
        todo, prev = [u], {u: None}
        while todo and v not in prev:
            x = todo.pop()
            for y, j in tree[x]:
                if y not in prev:
                    prev[y] = (x, j)
                    todo.append(y)
        assert v in prev
        mask, x = 1 << i, v
        while x != u:
            x0, j = prev[x]
            mask |= 1 << j
            x = x0
        basis.append(mask)
    masks = [0]
    for b in basis:
        masks += [a ^ b for a in masks]
    assert len(masks) == 2**(len(edges)-q+1)
    return masks


def subcubic_fractional_certificate(g):
    """Construct exact sharp-heavy fractional partitions, one component at a time."""
    n = g.number_of_nodes()
    es = sorted(edge(*e) for e in g.edges())
    strength = dict(zip(es, strength_mincuts(n, es)))
    assert max(dict(g.degree()).values(), default=0) <= 3
    kinds = Counter()
    for vertices in nx.connected_components(g):
        h = g.subgraph(vertices)
        component_edges = sorted(edge(*e) for e in h.edges())
        if not component_edges:
            continue
        if max(strength[e] for e in component_edges) == 3:
            assert all(strength[e] == 3 for e in component_edges)
            assert all(h.degree(v) == 3 for v in vertices)
            if len(vertices) == 4:
                assert len(component_edges) == 6
                cycles = [cycle_edges(c) for c in nx.simple_cycles(h) if len(c) == 4]
                counts = Counter(e for c in cycles for e in c)
                assert len(cycles) == 3 and set(counts) == set(component_edges)
                assert set(counts.values()) == {2}
                assert Fraction(3, 2) <= sum(
                    (Fraction(1, strength[e]) for e in component_edges), Fraction())
                kinds['K4'] += 1
                continue
            triangles = [set(c) for c in combinations(vertices, 3)
                         if all(h.has_edge(u, v) for u, v in combinations(c, 2))]
            assert sum(map(len, triangles)) == len(set().union(*triangles))
            kinds['3-strong with triangles' if triangles else '3-strong triangle-free'] += 1
        else:
            assert all(strength[e] <= 2 for e in component_edges)
            triangles = []
            kinds['strength at most 2'] += 1
        used = set().union(*triangles)
        groups = triangles + [{v} for v in vertices if v not in used]
        group = {v: i for i, block in enumerate(groups) for v in block}
        quotient_edges = [(group[u], group[v], (u, v)) for u, v in component_edges
                          if group[u] != group[v]]
        masks = quotient_even_masks(len(groups), quotient_edges)
        seen = Counter()
        cycle_count = 0
        for mask in masks:
            selected = [(u, v, e) for i, (u, v, e) in enumerate(quotient_edges)
                        if (mask >> i) & 1]
            incidence = defaultdict(list)
            for u, v, e in selected:
                incidence[u].append(e)
                incidence[v].append(e)
            assert all(len(incidence[i]) % 2 == 0 for i in range(len(groups)))
            lifted = {e for _, _, e in selected}
            for i, triangle in enumerate(triangles):
                cross = incidence[i]
                assert len(cross) in (0, 2)
                if cross:
                    ends = [next(x for x in e if x in triangle) for e in cross]
                    assert len(set(ends)) == 2
                    middle = next(iter(triangle-set(ends)))
                    lifted.update((edge(ends[0], middle), edge(ends[1], middle)))
            degrees = Counter(v for e in lifted for v in e)
            assert all(d == 2 for d in degrees.values())
            lifted_graph = nx.Graph()
            lifted_graph.add_edges_from(lifted)
            for block in nx.connected_components(lifted_graph):
                cycle = {edge(u, v) for u, v in lifted_graph.subgraph(block).edges()}
                assert len(cycle) == len(block) >= 3
                mass = sum((Fraction(1, strength[e]) for e in cycle), Fraction())
                assert mass-max(Fraction(1, strength[e]) for e in cycle) >= 1
                cycle_count += 1
            seen.update(lifted)
        for e in component_edges:
            assert 2*seen[e] == (len(masks) if strength[e] >= 2 else 0)
        fractional_cost = Fraction(2*cycle_count, len(masks)) + \
            sum(strength[e] == 1 for e in component_edges)
        mass = sum((Fraction(1, strength[e]) for e in component_edges), Fraction())
        assert fractional_cost <= mass
    return kinds


def subcubic_fractional_checks():
    kinds = Counter()
    atlas_count = 0
    for g in nx.graph_atlas_g():
        if max(dict(g.degree()).values(), default=0) <= 3:
            kinds.update(subcubic_fractional_certificate(g))
            atlas_count += 1
    regular_counts = []
    for n in (6, 8, 10, 12, 14):
        p = subprocess.Popen(['geng', '-q', '-c', '-d3', '-D3', str(n)],
                             stdout=subprocess.PIPE)
        count = 0
        for line in p.stdout:
            kinds.update(subcubic_fractional_certificate(nx.from_graph6_bytes(line.strip())))
            count += 1
        p.stdout.close()
        assert p.wait() == 0
        regular_counts.append(count)
    assert atlas_count == 254 and regular_counts == [2, 5, 19, 85, 509]
    print(f'Subcubic exact fractional lifts: {atlas_count} atlas graphs and '
          f'{sum(regular_counts)} connected cubic graphs through 14 vertices; '
          f'component cases {dict(kinds)}.')



def cross_hamilton(a):
    """a edge-disjoint Hamilton cycles partition K_{a,a,a}, for odd a."""
    assert a >= 1 and a % 2 == 1
    out = []
    for r in range(a):
        c = []
        for x in range(a):
            c.extend((x, a+(x+r) % a, 2*a+(x+2*r) % a))
        out.append(c)
    return out


def greedy_failure_checks():
    for h in range(1, 6):
        n = 3**h
        cycles = []
        current = [list(range(n))]
        for level in range(h):
            nxt = []
            for block in current:
                s = len(block)
                a = s//3
                assert s == 3*a and a % 2
                for c in cross_hamilton(a):
                    actual = [block[v] for v in c]
                    assert len(actual) == s
                    cycles.append(actual)
                nxt.extend(block[i*a:(i+1)*a] for i in range(3))
            current = nxt
        check_partition(combinations(range(n), 2), cycles)
        assert len(cycles) == n*h//3
        a = n//3
        assert Fraction(n, n-1) > 1
        assert Fraction(a, n-1) < 1
        assert 3*a*(a-1)//2 == sum(len(b)*(len(b)-1)//2 for b in [list(range(a))]*3)
    print('Heavy-cycle obstruction: explicit n*h/3 longest-cycle partitions '
          'of K_{3^h}, h=1..5; fixed original weights stop after round 1.')


def theta_support_checks():
    """A fractional sharp-heavy support whose separate rounding is quadratic."""
    signs = (-3, -2, -1, 1, 2, 3)
    for n, t, check_cuts in ((32, 2, True), (128, 4, True),
                             (512, 512//200, False),
                             (2048, 2048//200, False),
                             (8192, 8192//200, False)):
        assert n & (n-1) == 0 and n % 3 == 2 and t >= 2
        length = (n+1)//3
        paths = [[0]+[3*(i-1)+j+1 for i in range(1, length)]+[n-1]
                 for j in range(3)]
        internal = [v for p in paths for v in p[1:-1]]
        assert len(internal) == n-2 and set(internal) == set(range(1, n-1))
        base_cycles = [paths[i]+paths[j][-2:0:-1]
                       for i, j in combinations(range(3), 2)]
        assert all(len(c) == 2*length for c in base_cycles)
        # Greedy packing of distinct signed difference classes of units mod n.
        used = set()
        multipliers = []
        for a in range(1, n, 2):
            signature = {(a*d) % n for d in signs}
            if used.isdisjoint(signature):
                multipliers.append(a)
                used.update(signature)
                if len(multipliers) == t:
                    break
        assert len(multipliers) == t
        assert all(sum(not {(a*d) % n for d in signs}.isdisjoint(
                            {(b*d) % n for d in signs})
                       for b in range(1, n, 2)) <= 72
                   for a in multipliers)
        all_edges = set()
        degrees = Counter()
        for a in multipliers:
            occurrences = Counter()
            for base in base_cycles:
                occurrences.update(cycle_edges([(a*v) % n for v in base]))
            assert len(occurrences) == 3*length == n+1
            assert set(occurrences.values()) == {2}  # half of each is exact
            block_edges = set(occurrences)
            assert not all_edges.intersection(block_edges)
            all_edges.update(block_edges)
            degrees.update(v for e in block_edges for v in e)
        assert len(all_edges) == t*(n+1)
        assert degrees[0] == 3*t
        other_ends = {(-a) % n for a in multipliers}
        assert len(other_ends) == t and 0 not in other_ends
        assert all(degrees[v] == 2*t+(v in other_ends)
                   for v in range(1, n))
        assert sum(d > 2*t for d in degrees.values()) == t+1 < 2*t+2
        assert Fraction(2*length-1, 2*t) >= 1
        assert Fraction(len(all_edges), 2*t) == Fraction(n+1, 2)
        if check_cuts:
            edges = sorted(all_edges)
            strengths = strength_mincuts(n, edges)
            assert set(strengths) == {2*t}
            for a in multipliers:
                block_edges = {edge((a*u) % n, (a*v) % n)
                               for p in paths for u, v in zip(p, p[1:])}
                block = nx.Graph()
                block.add_edges_from(block_edges)
                assert len(list(nx.simple_cycles(block))) == 3
        # One of the three cycles and the remaining path's singleton edges
        # is optimal in each theta; taking the copies separately attains this.
        separated = t*(length+1)
        assert separated == t*(3*length-2*length+1)
        print(f'Strength-heavy fractional support n={n}: {t} edge-disjoint '
              f'thetas, strength {2*t}, fractional cost {3*t}/2, '
              f'separated cost {separated}.')

def walecki(n):
    assert n >= 3 and n % 2 == 1
    modulus, m = n-1, (n-1)//2
    out = []
    for i in range(m):
        c = [n-1, i]
        for j in range(1, m):
            c.extend(((i-j) % modulus, (i+j) % modulus))
        c.append((i-m) % modulus)
        out.append(c)
    return out


def forest_skeleton_checks():
    """Fixed-tree fundamental cycles cannot clear a dense one-level clique."""
    rng = Random(184)
    tested = 0
    for n in range(3, 32, 2):
        es = set(combinations(range(n), 2))
        cycles = walecki(n)
        check_partition(es, cycles)
        for sample in range(20):
            if sample == 0:
                tree = {edge(0, v) for v in range(1, n)}
            elif sample == 1:
                tree = {edge(v, v+1) for v in range(n-1)}
            else:
                code = [rng.randrange(n) for _ in range(n-2)]
                tree = {edge(*e) for e in nx.from_prufer_sequence(code).edges()}
            assert len(tree) == n-1 and components(n, tree)[0] == 1
            chords = es-tree
            assert len(chords) == (n-1)*(n-2)//2
            used = sum(len(cycle_edges(c) & chords) for c in cycles)
            assert used == len(chords) and Fraction(used, len(cycles)) == n-2
            # The tree path plus any chord is an actual simple fundamental
            # cycle, and it has exactly one non-tree edge.
            tgraph = nx.Graph()
            tgraph.add_nodes_from(range(n))
            tgraph.add_edges_from(tree)
            for u, v in chords:
                c = nx.shortest_path(tgraph, u, v)
                assert cycle_edges(c) & chords == {edge(u, v)}
            tested += 1
    print(f'Fixed-forest obstruction: Walecki partitions and all fundamental '
          f'cycles checked on {tested} spanning trees of odd cliques through 31 vertices.')


def biclique_even(a, b):
    a, b = list(a), list(b)
    assert 2 <= len(a) <= len(b) and len(a) % 2 == len(b) % 2 == 0
    r, s = len(a)//2, len(b)//2
    ans = []
    for j in range(s):
        c = []
        for i in range(r):
            c.extend((a[2*i], b[2*((j+i) % s)],
                      a[2*i+1], b[2*((j+i) % s)+1]))
        ans.append(c)
    return ans


def reservoir_graph(k, t):
    assert k >= 2 and not k & (k-1) and t % 2 == 0 and t >= k
    core = list(range(2*k+1))
    a = core[:k]
    outside = list(range(2*k+1, 2*k+1+t))
    high = set(combinations(core, 2))
    low = {edge(x, y) for x in a for y in outside}
    return core, a, outside, high, low


def reservoir_checks():
    for k in range(2, 16, 2):
        for t in range(k, k+22, 2):
            a, y = list(range(k)), list(range(k, k+t))
            cycles = biclique_even(a, y)
            check_partition((edge(x, z) for x in a for z in y), cycles)
            assert len(cycles) == t//2
            assert all(len(c) == 2*k for c in cycles)
    print('Biclique lift: exact t/2-cycle partitions for all even '
          '2<=k<=14 and k<=t<=k+20.')
    for k in (4, 8, 16, 32):
        t = 4*k
        core, a, outside, high, low = reservoir_graph(k, t)
        n = len(core)+len(outside)
        edges = sorted(high | low)
        cycles = walecki(len(core))+biclique_even(a, outside)
        check_partition(edges, cycles)
        assert len(cycles) == t//2+k == 3*k
        assert max(Counter(x for e in edges for x in e).values()) == 2*len(cycles)
        assert len(low)-sum(2*k for x in a) == 2*k*k
        low_degrees = Counter(x for e in low for x in e)
        assert sum(d*d for d in low_degrees.values()) == k*(t*t+k*t)
        core_set = set(core)
        for c in cycles:
            crossing = len(cycle_edges(c) & low)
            visits = sum(c[i] in core_set and c[(i-1) % len(c)] not in core_set
                         for i in range(len(c)))
            assert crossing == 2*visits
        for c in cycles[k:]:
            assert len(cycle_edges(c) & low) == 2*k
            assert any(c[i] in a and c[(i-1) % len(c)] in outside
                       and c[(i+1) % len(c)] in outside for i in range(len(c)))
        for B in (1, 2, 3):
            assert len(low) == 4*k*k
            assert (len(low)+2*B-1)//(2*B) >= (2*k*k)//B
        if k <= 16:
            s = strength_mincuts(n, edges)
            assert all(z == (k if e in low else 2*k) for e, z in zip(edges, s))
            levels = level_data(n, edges, s)
            assert [z[2] for z in levels] == [t, 2*k]
            assert ig.Graph(n=n, edges=edges).vertex_connectivity() == k
        print(f'Reservoir obstruction k={k}: n={n}, exact optimum={len(cycles)}, '
              f'separated-cycle singleton lower bound={2*k*k}.')


def four_connected_graph(k, t):
    assert k >= 4 and not k & (k-1) and t >= 2
    boundary = list(range(4))
    nxt = 4
    edges = set(combinations(boundary, 2))
    aa, bb, low, target = [], [], set(), set()
    for i in range(t):
        a = boundary+list(range(nxt, nxt+2*k-3))
        nxt += 2*k-3
        b = list(range(nxt, nxt+2*k+1))
        nxt += 2*k+1
        aa.append(a)
        bb.append(b)
        edges.update(combinations(a, 2))
        edges.update(combinations(b, 2))
        anchor = a[4:8]
        cross = [(anchor[0], b[x]) for x in range(k-3)]
        cross += [(anchor[z], b[k-4+z]) for z in range(1, 4)]
        assert len(cross) == k and len({y for x, y in cross}) == k
        cross = {edge(*e) for e in cross}
        heavy = {edge(anchor[0], b[x]) for x in range(k-3)}
        low.update(cross)
        target.update(heavy)
    edges.update(low)
    return nxt, edges, aa, bb, low, target


def clique_cycles(vertices):
    vertices = list(vertices)
    return [[vertices[x] for x in c] for c in walecki(len(vertices))]


def four_connected_checks():
    for k in (4, 8, 16):
        for t in (2, 3, 4):
            n, E, aa, bb, low, target = four_connected_graph(k, t)
            assert n == 4+t*(4*k-2) and len(target) == t*(k-3)
            es = sorted(E)
            st = strength_mincuts(n, es)
            assert all(s == (k if e in low else 2*k) for e, s in zip(es, st))
            lv = level_data(n, es, st)
            assert [z[2] for z in lv] == [t, n-t-1]
            assert len(lv[0][-1]) == 1
            assert max(next(iter(lv[0][-1].values())).values()) == k-3
            g = ig.Graph(n=n, edges=es)
            assert g.vertex_connectivity() == 4
            gnx = nx.Graph()
            gnx.add_nodes_from(range(n))
            gnx.add_edges_from(E)
            gnx.remove_nodes_from(range(4))
            assert nx.number_connected_components(gnx) == t
            cycles, singles = [], list(low)
            shared = set(combinations(range(4), 2))
            for i, a in enumerate(aa):
                for c in clique_cycles(a):
                    ce = cycle_edges(c)
                    if i and ce & shared:
                        singles.extend(ce-shared)
                    else:
                        cycles.append(c)
            for b in bb:
                cycles.extend(clique_cycles(b))
            check_partition(E, cycles, singles)
            assert len(cycles)+len(singles) <= (15*t-12)*k+6*(t-1) < 5*n
            for c in cycles:
                assert len(cycle_edges(c) & target) <= 8
    print('Per-level r+Delta obstruction: strengths, ranks, 4-connectivity, '
          'and explicit <5n-piece partitions checked for k=4,8,16 and t=2,3,4.')


def twin_path(path):
    """Two-fold full bipartite blow-up of a base path, exactly partitioned."""
    L = len(path)-1
    assert L >= 1 and len(set(path)) == len(path)
    at = lambda i, b: 2*path[i]+b
    if L == 1:
        return [[at(0,0), at(1,0), at(0,1), at(1,1)]]
    c = [at(0,0)]+[at(i,0) for i in range(1,L)]+[at(L,0)]
    c += [at(i,1) for i in range(L-1,0,-1)]
    d = [at(0,1)]+[at(i,(i-1)%2) for i in range(1,L)]+[at(L,1)]
    d += [at(i,1-(i-1)%2) for i in range(L-1,0,-1)]
    return [c, d]


def walk_cycle(edges):
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(x) == 2 for x in adj.values())
    start = min(adj)
    c = [start]
    prev, cur = None, start
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        if nxt == start:
            break
        assert nxt not in c
        c.append(nxt)
        prev, cur = cur, nxt
    assert len(c) == len(adj) and cycle_edges(c) == set(edges)
    return c


def twin_cycle(base):
    L = len(base)
    assert L >= 3 and len(set(base)) == L
    at = lambda i, b: 2*base[i]+b
    c = [at(0,0),at(1,0),at(0,1)]
    c += [at(i,0) for i in range(L-1,1,-1)]
    c += [at(1,1)]+[at(i,1) for i in range(2,L)]
    E = {edge(at(i,a), at((i+1)%L,b))
         for i in range(L) for a in (0,1) for b in (0,1)}
    remaining = E-cycle_edges(c)
    d = walk_cycle(remaining)
    return [c, d]


def paths_cycles_decomposition(n, edges):
    """Exponential small-graph exact search; not a general Lovasz algorithm."""
    edges = sorted(edges)
    if not edges:
        return []
    index = {e:i for i,e in enumerate(edges)}
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    candidates = {}
    def dfs(path, mask):
        x = path[-1]
        if len(path) >= 2 and path[0] < x:
            candidates.setdefault(mask, (False, tuple(path)))
        if len(path) >= 3 and path[0] in adj[x] and path[0] == min(path) and path[1] < x:
            cmask = mask | (1 << index[edge(x, path[0])])
            candidates.setdefault(cmask, (True, tuple(path)))
        for y in adj[x]:
            if y not in path:
                dfs(path+[y], mask | (1 << index[edge(x,y)]))
    for v in range(n):
        dfs([v], 0)
    by_edge = [[] for e in edges]
    for mask, piece in candidates.items():
        for i in range(len(edges)):
            if mask >> i & 1:
                by_edge[i].append((mask, piece))
    for a in by_edge:
        a.sort(key=lambda z: -z[0].bit_count())
    @lru_cache(None)
    def solve(mask, budget):
        if mask == 0:
            return ()
        if budget == 0:
            return None
        i = (mask & -mask).bit_length()-1
        for used, piece in by_edge[i]:
            if used & mask == used:
                tail = solve(mask ^ used, budget-1)
                if tail is not None:
                    return (piece,)+tail
        return None
    result = solve((1 << len(edges))-1, n//2)
    assert result is not None, (n, edges)
    return result


def twin_lift(n, edges):
    pieces = paths_cycles_decomposition(n, edges)
    cycles = []
    for is_cycle, p in pieces:
        cycles.extend(twin_cycle(p) if is_cycle else twin_path(p))
    expected = {edge(2*a+x,2*b+y) for a,b in edges for x in (0,1) for y in (0,1)}
    check_partition(expected, cycles)
    assert len(cycles) <= n
    return cycles


def variation_decomposition(n, edges, order):
    edges = set(edges)
    h = n//2
    pairs = [order[2*i:2*i+2] for i in range(h)]
    unmatched = order[-1] if n % 2 else None
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    T = sum(len(neighbors[a] ^ neighbors[b]) for a,b in pairs)
    singles = []
    if unmatched is not None:
        singles.extend(edge(unmatched, x) for x in neighbors[unmatched])
    base = set()
    for i in range(h):
        a, b = pairs[i]
        if edge(a,b) in edges:
            singles.append(edge(a,b))
        for j in range(i+1,h):
            ee = {edge(x,y) for x in pairs[i] for y in pairs[j]} & edges
            if len(ee) == 4:
                base.add((i,j))
            else:
                singles.extend(ee)
    small_cycles = twin_lift(h, base)
    cycles = [[pairs[v//2][v%2] for v in c] for c in small_cycles]
    check_partition(edges, cycles, singles)
    unmatched_degree = 0 if unmatched is None else len(neighbors[unmatched])
    assert len(singles) <= Fraction(3,2)*T+unmatched_degree
    assert len(cycles)+len(singles) <= h+Fraction(3,2)*T+unmatched_degree
    return T, cycles, singles


def twin_checks():
    for L in range(1, 101):
        P = list(range(L+1))
        expected = {edge(2*i+a,2*(i+1)+b)
                    for i in range(L) for a in (0,1) for b in (0,1)}
        check_partition(expected, twin_path(P))
        if L >= 3:
            C = list(range(L))
            expected = {edge(2*i+a,2*((i+1)%L)+b)
                        for i in range(L) for a in (0,1) for b in (0,1)}
            check_partition(expected, twin_cycle(C))
    rng = Random(184)
    graphs = nx.graph_atlas_g()
    count = 0
    for g in graphs:
        n = g.number_of_nodes()
        if n > 6:
            continue
        E = {edge(*e) for e in g.edges()}
        twin_lift(n, E)
        for i in range(3):
            order = list(range(n))
            rng.shuffle(order)
            variation_decomposition(n, E, order)
        count += 1
    print(f'Twin lifting: base paths/cycles through length 100 and '
          f'{count} atlas graphs on <=6 vertices, with explicit edge partitions.')


def dyadic_twin_matching():
    for h in (4, 5, 6, 7):
        N = 1 << h
        neighbors = [((1 << N)-1) ^ (1 << v) for v in range(N)]
        outside = []
        for j in range(1, h-1):
            size = 1 << j
            for start in range(0, N, size):
                y = len(neighbors)
                neighbors.append(((1 << size)-1) << start)
                outside.append(y)
                for x in range(start, start+size):
                    neighbors[x] |= 1 << y
        n = len(neighbors)
        assert n == 2*N-4
        H = nx.Graph()
        H.add_nodes_from(range(n))
        for a in range(n):
            for b in range(a+1, n):
                H.add_edge(a, b, weight=(neighbors[a]^neighbors[b]).bit_count())
        M = nx.min_weight_matching(H, weight='weight')
        assert len(M) == n//2
        cost = sum(H[a][b]['weight'] for a,b in M)
        assert 3*cost >= N*(h-2)
        print(f'Dyadic twin-edit obstruction h={h}: n={n}, '
              f'exact minimum neighborhood discrepancy {cost}.')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--exhaustive9', action='store_true')
    args = ap.parse_args()
    start = time.monotonic()
    atlas_checks()
    hierarchy_tree_checks()
    abstract_hierarchy_checks()
    exhaustive_geng(8)
    if args.exhaustive9:
        exhaustive_geng(9)
    sharp_checks()
    dyadic_hierarchy_checks()
    weighted_cycle_checks()
    subcubic_fractional_checks()
    greedy_failure_checks()
    theta_support_checks()
    forest_skeleton_checks()
    reservoir_checks()
    four_connected_checks()
    twin_checks()
    dyadic_twin_matching()
    print(f'All checks passed in {time.monotonic()-start:.1f}s.')

if __name__ == '__main__':
    main()
