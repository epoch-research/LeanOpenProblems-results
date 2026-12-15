#!/usr/bin/env python3
"""Independent bitset backtracking checks for enumerate_modular_costas.py.

  python Submission/check_modular_costas_by_backtracking.py 2 4 6 8 10 12 14 16 18 20 22 24
  python Submission/check_modular_costas_by_backtracking.py 26 28 --sym
  python Submission/check_modular_costas_by_backtracking.py 2 4 6 8 --sonar

The reflected solver assigns only the first half of the word. It tracks
both the same-half and cross-half difference orbits at *every* lag. It does
not call CP-SAT, and verifies each completed word again using the original
all-lag definition. --sonar drops both reflection and permutation and is
therefore a different (weaker) model.
"""
from argparse import ArgumentParser
from collections import Counter
from math import gcd
import time

from enumerate_modular_costas import is_circular, prefix_statistics, verify_full_word, welch_words


def reflected_search(m, symmetry):
    assert m >= 2 and m % 2 == 0
    t = m // 2
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    # seen[h] is a bitset of unordered difference classes at lag h.
    seen = [0] * m
    x, results = [0], []
    nodes = 0
    distance = [[min((a - b) % m, (b - a) % m) for b in range(m)] for a in range(m)]

    def visit(cosets):
        nonlocal nodes
        nodes += 1
        k = len(x)
        if k == t:
            word = tuple(x + [(a + t) % m for a in reversed(x)])
            verify_full_word(word)
            results.append(word)
            return
        for q in range(1, t):
            if cosets & (1 << q):
                continue
            for a in (q, q + t):
                if symmetry and k == 1 and a != min(u * a % m for u in units):
                    continue
                if symmetry and k == 2 and (x[1], a) != min(
                    ((u * x[1]) % m, (u * a) % m) for u in units
                ):
                    continue
                operations, valid = [], True
                for i, b in enumerate(x):
                    c = distance[a][b]
                    # Cosets are distinct, so c is in 1,...,t-1.
                    assert 1 <= c < t
                    h_same = k - i
                    h_cross = m - 1 - k - i
                    same_bit, cross_bit = 1 << c, 1 << (t - c)
                    # These two lags are distinct because m-1 is odd.
                    if seen[h_same] & same_bit or seen[h_cross] & cross_bit:
                        valid = False
                        break
                    seen[h_same] |= same_bit
                    seen[h_cross] |= cross_bit
                    operations.append((h_same, same_bit, h_cross, cross_bit))
                if valid:
                    x.append(a)
                    visit(cosets | (1 << q))
                    x.pop()
                for h_same, same_bit, h_cross, cross_bit in operations:
                    seen[h_same] ^= same_bit
                    seen[h_cross] ^= cross_bit

    start = time.monotonic()
    visit(1)  # v_1=0 consumes the zero coset
    words = {tuple(u * a % m for a in v) for v in results for u in units} if symmetry else set(results)
    W = welch_words(m)
    for word in words:
        verify_full_word(word)
    print(f'm={m} exhaustive=True symmetry={symmetry} nodes={nodes} '
          f'canonical={len(results)} normalized={len(words)} welch={len(W)} '
          f'nonwelch={len(words - W)} missing_welch={len(W - words)} '
          f'seconds={time.monotonic() - start:.3f}', flush=True)
    print(f'  (range,C2)={sorted(Counter(prefix_statistics(v) for v in words).items())} '
          f'circular={sum(is_circular(v) for v in words)}', flush=True)
    if words:
        print(f'  example={min(words)}', flush=True)


def sonar_search(m):
    """No reflection, no permutation: normalized full-lag modular sonar only."""
    x = [0]
    seen = [0] * m
    nodes = total = perms = reflected = 0

    def visit():
        nonlocal nodes, total, perms, reflected
        nodes += 1
        k = len(x)
        if k == m:
            total += 1
            perms += len(set(x)) == m
            reflected += all((x[m - 1 - i] - x[i]) % m == m // 2 for i in range(m))
            return
        for a in range(m):
            operations, valid = [], True
            for i, b in enumerate(x):
                h = k - i
                bit = 1 << ((a - b) % m)
                if seen[h] & bit:
                    valid = False
                    break
                seen[h] |= bit
                operations.append((h, bit))
            if valid:
                x.append(a)
                visit()
                x.pop()
            for h, bit in operations:
                seen[h] ^= bit

    start = time.monotonic()
    visit()
    print(f'm={m} sonar_only_exhaustive=True nodes={nodes} normalized={total} '
          f'permutations={perms} nontrivially_reflected={reflected} '
          f'seconds={time.monotonic() - start:.3f}', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('m', nargs='+', type=int)
    parser.add_argument('--sym', action='store_true', help='use unit scaling to canonicalize the first pair')
    parser.add_argument('--sonar', action='store_true', help='drop reflection and permutation')
    args = parser.parse_args()
    if any(m < 2 or m % 2 for m in args.m):
        parser.error('the tested lengths must be positive and even')
    for m in args.m:
        if args.sonar:
            sonar_search(m)
        else:
            reflected_search(m, args.sym)


if __name__ == '__main__':
    main()
