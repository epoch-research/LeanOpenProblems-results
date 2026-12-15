#!/usr/bin/env python3
"""Finite falsification checks for SubdivisionMatching184Research.md."""
import itertools
import networkx as nx


def edges_of_cycle(c):
    return frozenset(tuple(sorted((c[i], c[(i + 1) % len(c)]))) for i in range(len(c)))


def all_cycles(G):
    return {edges_of_cycle(c) for c in nx.simple_cycles(G) if len(c) >= 3}


def make_even_graph(n, bits):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    parity = [0] * (n - 1)
    for i, (u, v) in enumerate(itertools.combinations(range(n - 1), 2)):
        if bits >> i & 1:
            G.add_edge(u, v)
            parity[u] ^= 1
            parity[v] ^= 1
    for v in range(n - 1):
        if parity[v]:
            G.add_edge(v, n - 1)
    return G


def check(G, seed):
    n = len(G)
    choice = {v: sorted(G[v])[(seed + 11*v) % G.degree[v]] for v in G}
    H = nx.Graph()
    H.add_nodes_from(range(2*n))
    paths = {}
    for u, v in G.edges:
        key = tuple(sorted((u, v)))
        chain = [u]
        if choice[u] == v:
            chain.append(n + u)
        if choice[v] == u:
            chain.append(n + v)
        chain.append(v)
        pe = frozenset(tuple(sorted(e)) for e in zip(chain, chain[1:]))
        assert len(pe) == len(chain) - 1
        paths[key] = pe
        H.add_edges_from(pe)
    M = {tuple(sorted((v, n+v))) for v in G}
    assert M <= {tuple(sorted(e)) for e in H.edges}
    assert len(H) == 2*n and H.number_of_edges() == G.number_of_edges()+n
    assert all(H.degree[v] == G.degree[v] for v in G)
    assert all(H.degree[n+v] == 2 for v in G)
    assert all(d % 2 == 0 for _, d in H.degree)
    assert nx.is_biconnected(H)
    Q = H.copy()
    Q.remove_edges_from(M)
    assert all(d % 2 == 1 for _, d in Q.degree)
    assert all(Q.degree[n+v] == 1 for v in G)
    contraction = nx.Graph()
    contraction.add_nodes_from(G)
    for u, v in Q.edges:
        a, b = u % n, v % n
        assert a != b and not contraction.has_edge(a, b)
        contraction.add_edge(a, b)
    assert {tuple(sorted(e)) for e in contraction.edges} == set(paths)
    old_cycles = all_cycles(G)
    new_cycles = all_cycles(H)
    mapped = {frozenset().union(*(paths[e] for e in c)) for c in old_cycles}
    assert len(mapped) == len(old_cycles) and mapped == new_cycles
    return len(old_cycles), sum(len(p) == 3 for p in paths.values())


def main():
    examined = cases = cycles = doubles = 0
    for n in range(3, 7):
        k = (n-1)*(n-2)//2
        for bits in range(1 << k):
            G = make_even_graph(n, bits)
            examined += 1
            assert all(d % 2 == 0 for _, d in G.degree)
            if not nx.is_biconnected(G):
                continue
            c, d = check(G, bits)
            cases += 1
            cycles += c
            doubles += d
    assert doubles > 0
    print('even labelled graphs:', examined)
    print('2-connected instances verified:', cases)
    print('cycle correspondences checked:', cycles)
    print('doubly subdivided edges checked:', doubles)
    print('all finite checks passed')


if __name__ == '__main__':
    main()
