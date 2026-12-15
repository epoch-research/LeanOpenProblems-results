#!/usr/bin/env python3
"""Validate and summarize a *completed* compiled exact-model enumeration.

Example:
  g++ -O3 -std=c++17 -fopenmp Submission/enumerate_modular_costas.cpp -o /tmp/costas_exact
  /tmp/costas_exact 30 16 > /tmp/costas30.out
  python Submission/summarize_compiled_costas.py 30 /tmp/costas30.out

The COMPLETE footer is essential. The shard list is compared with the
independently generated Python canonical pair set, each emitted word is
checked in the original signed all-lag definition, and unit orbits are
expanded and deduplicated before comparison with all Welch logarithms.
"""
from argparse import ArgumentParser
from collections import Counter
from math import gcd

from enumerate_modular_costas import (canonical_pairs, is_circular,
                                      prefix_statistics, verify_full_word,
                                      welch_words)


def summarize(m, path):
    shards = {}
    canonical = []
    current = None
    footer = None
    with open(path, encoding='utf-8') as file:
        for raw in file:
            parts = raw.split()
            if not parts:
                continue
            if parts[0] == 'SHARD':
                assert footer is None and len(parts) == 5
                a, b, nodes, count = map(int, parts[1:])
                current = (a, b)
                assert current not in shards
                shards[current] = [nodes, count, 0]
            elif parts[0] == 'WORD':
                assert footer is None and current is not None
                word = tuple(map(int, parts[1:]))
                assert len(word) == m and word[1:3] == current
                verify_full_word(word)
                canonical.append(word)
                shards[current][2] += 1
            elif parts[0] == 'COMPLETE':
                assert footer is None and len(parts) == 5
                footer = tuple(map(int, parts[1:]))
            else:
                raise ValueError(f'unrecognized line: {raw!r}')
    assert footer is not None, 'incomplete run: no COMPLETE footer'
    assert set(shards) == set(canonical_pairs(m)), 'missing or unexpected shards'
    assert all(count == observed for nodes, count, observed in shards.values())
    assert footer == (m, len(shards), sum(s[0] for s in shards.values()), len(canonical))
    assert len(set(canonical)) == len(canonical)
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    words = {tuple(u * a % m for a in v) for v in canonical for u in units}
    welch = welch_words(m)
    for v in words | welch:
        verify_full_word(v)
    stats = Counter(prefix_statistics(v) for v in words)
    print(f'm={m} exhaustive=True method=compiled-bitset shards={len(shards)} '
          f'nodes={footer[2]} canonical={len(canonical)} normalized={len(words)} '
          f'welch={len(welch)} nonwelch={len(words-welch)} '
          f'missing_welch={len(welch-words)}')
    print(f'  (range,C2)={sorted(stats.items())} '
          f'circular={sum(is_circular(v) for v in words)}')
    if words:
        print(f'  example={min(words)}')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('m', type=int)
    parser.add_argument('path')
    args = parser.parse_args()
    assert 6 <= args.m <= 64 and args.m % 2 == 0
    summarize(args.m, args.path)


if __name__ == '__main__':
    main()
