#!/usr/bin/env python3
"""Exhaustive CP-SAT search for the *full* reflected modular Costas model.

Examples:
  python Submission/enumerate_modular_costas.py 2 4 6 8 10 12 14 16 18 20 22
  python Submission/enumerate_modular_costas.py 24 26 --shards --jobs 24
  python Submission/enumerate_modular_costas.py 12 --raw --no-sym

An OPTIMAL (enumeration) or INFEASIBLE status is complete. FEASIBLE/UNKNOWN
is time-limited, not a classification. --exclude-welch forbids every known
Welch word and asks instead for a genuinely non-Welch example.

The optimized encoding uses only one difference from each mirror pair:
its circular absolute value min(d, m-d) must be in 1..m/2-1 and distinct.
The difference at a self-mirrored start, when present, is automatically m/2.
This is equivalent to all the original, signed modular difference tests.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from math import gcd, isqrt
import time

from ortools.sat.python import cp_model


def units(m):
    return [u for u in range(1, m) if gcd(u, m) == 1]


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def welch_words(m):
    """All normalized logarithmic Welch words, empty if m+1 is composite."""
    p = m + 1
    if not is_prime(p):
        return set()
    result = set()
    for g in range(1, p):
        word, value = [None] * m, 1
        for exponent in range(m):
            if word[value - 1] is not None:
                break
            word[value - 1] = exponent
            value = value * g % p
        if None not in word:
            result.add(tuple(word))
    return result


def canonical_pairs(m):
    """Possible (v_2,v_3) which are lexicographically least under unit scaling.

    Reflection/permutation excludes the two forbidden endpoint values, and,
    for m>=6, excludes the reflection partner of v_2 from position 3.
    Every solution has a unit multiple with one of these pairs.
    """
    assert m >= 4 and m % 2 == 0
    t, U = m // 2, units(m)
    pairs = []
    for a in range(m):
        if a in (0, t):
            continue
        for b in range(m):
            if b in (0, t, a) or (m >= 6 and b == (a + t) % m):
                continue
            if (a, b) == min(((u * a) % m, (u * b) % m) for u in U):
                pairs.append((a, b))
    return pairs


def verify_full_word(v):
    m = len(v)
    assert m >= 2 and m % 2 == 0
    t = m // 2
    assert v[0] == 0 and len(set(v)) == m
    assert all(0 <= a < m for a in v)
    assert all((v[m - 1 - i] - v[i]) % m == t for i in range(m))
    for h in range(1, m):
        diffs = [(v[i + h] - v[i]) % m for i in range(m - h)]
        assert len(set(diffs)) == len(diffs)


def is_circular(v):
    """The stronger circular condition from Drakakis's 2011 survey."""
    m = len(v)
    f = [0] * m
    for i, exponent in enumerate(v, 1):
        f[exponent] = i
    return all(
        len({(f[(x + k) % m] - f[x]) % (m + 1) for x in range(m)}) == m
        for k in range(1, m)
    )


def prefix_statistics(v):
    m = len(v)
    S, s = [], 0
    for a in v:
        s = (s + a) % m
        S.append(s)
    multiplicities = Counter(S)
    c2 = sum(r * (r - 1) // 2 for r in multiplicities.values())
    return len(multiplicities), c2


def build_model(m, raw=False, sym=True, forced_pair=None, exclude_welch=False):
    assert m >= 2 and m % 2 == 0
    t = m // 2
    model = cp_model.CpModel()
    v = [model.NewIntVar(0, m - 1, f'v{i + 1}') for i in range(m)]
    model.Add(v[0] == 0)
    # Redundant mathematically: full lags and nonzero reflection imply this.
    model.AddAllDifferent(v)
    for i in range(t):
        wrapped = model.NewBoolVar(f'reflect_wrap_{i}')
        model.Add(v[m - 1 - i] == v[i] + t - m * wrapped)
    if forced_pair is not None:
        assert m >= 4 and forced_pair in canonical_pairs(m)
        model.Add(v[1] == forced_pair[0])
        model.Add(v[2] == forced_pair[1])
    elif sym and m >= 4:
        model.AddAllowedAssignments([v[1], v[2]], canonical_pairs(m))
    if exclude_welch:
        known = welch_words(m)
        if known:
            model.AddForbiddenAssignments(v, list(known))
    for h in range(1, m):
        L = m - h
        if raw:
            # Straightforward independent encoding of all m-h differences.
            diffs = []
            for i in range(L):
                wrap = model.NewBoolVar(f'wrap_{h}_{i}')
                d = model.NewIntVar(1, m - 1, f'd_{h}_{i}')
                model.Add(d == v[i + h] - v[i] + m * wrap)
                diffs.append(d)
        else:
            # The reflected start L-1-i has the negative difference.
            diffs = []
            for i in range(L // 2):
                absolute = model.NewIntVar(0, m - 1, f'abs_{h}_{i}')
                model.AddAbsEquality(absolute, v[i + h] - v[i])
                representative = model.NewIntVar(1, t - 1, f'rep_{h}_{i}')
                model.AddMinEquality(representative, [absolute, m - absolute])
                diffs.append(representative)
        if len(diffs) > 1:
            model.AddAllDifferent(diffs)
    return model, v


def search(m, limit=0, raw=False, sym=True, forced_pair=None, exclude_welch=False):
    model, variables = build_model(m, raw, sym, forced_pair, exclude_welch)
    U = units(m)

    class Collect(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.canonical = 0
            self.words = set()

        def on_solution_callback(self):
            self.canonical += 1
            word = tuple(self.Value(x) for x in variables)
            verify_full_word(word)  # independent, signed, all-lag check
            # Multiplication by a unit preserves reflection and normalization.
            # Expanding here avoids any orbit/stabilizer counting assumptions.
            self.words.update(tuple(u * x % m for x in word) for u in U)

    solver, cb = cp_model.CpSolver(), Collect()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_search_workers = 1
    if limit:
        solver.parameters.max_time_in_seconds = limit
    start = time.monotonic()
    status = solver.Solve(model, cb)
    return {
        'm': m,
        'pair': forced_pair,
        'status': solver.StatusName(status),
        'canonical_solutions': cb.canonical,
        'words': cb.words,
        'seconds': round(time.monotonic() - start, 3),
        'branches': solver.NumBranches(),
    }


def shard_worker(arguments):
    return search(*arguments)


def print_summary(m, results, exclude_welch):
    statuses = Counter(result['status'] for result in results)
    complete = all(result['status'] in ('OPTIMAL', 'INFEASIBLE') for result in results)
    words = set().union(*(result['words'] for result in results))
    W = welch_words(m)
    for word in words | W:
        verify_full_word(word)
    stats = Counter(prefix_statistics(word) for word in words)
    print(f'm={m} complete={complete} statuses={dict(statuses)} '
          f'canonical={sum(r["canonical_solutions"] for r in results)} '
          f'expanded={len(words)} welch={len(W)} '
          f'nonwelch_found={len(words - W)} '
          f'missing_welch={len(W - words) if not exclude_welch else "excluded"}',
          flush=True)
    print(f'  (range, C2): {sorted(stats.items())}; '
          f'circular={sum(is_circular(word) for word in words)}; '
          f'branches={sum(r["branches"] for r in results)}', flush=True)
    if words:
        print(f'  example={min(words)}', flush=True)
    if not complete:
        print('  WARNING: incomplete search; all observed counts are lower bounds.', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('m', nargs='+', type=int, help='even word lengths')
    parser.add_argument('--time', type=float, default=0, help='seconds per run/shard; 0 means no limit')
    parser.add_argument('--raw', action='store_true', help='use unsymmetrized signed difference encoding')
    parser.add_argument('--no-sym', action='store_true', help='do not canonicalize under output units')
    parser.add_argument('--exclude-welch', action='store_true')
    parser.add_argument('--shards', action='store_true', help='enumerate canonical (v_2,v_3) cases in parallel')
    parser.add_argument('--jobs', type=int, default=8)
    args = parser.parse_args()
    if args.shards and args.no_sym:
        parser.error('--shards relies on unit symmetry and cannot be used with --no-sym')
    for m in args.m:
        if m < 2 or m % 2:
            parser.error('all m must be positive even integers')
        if args.shards and m >= 4:
            pairs = canonical_pairs(m)
            tasks = [(m, args.time, args.raw, True, pair, args.exclude_welch) for pair in pairs]
            print(f'm={m}: starting {len(tasks)} disjoint canonical-pair shards', flush=True)
            results = []
            with ProcessPoolExecutor(max_workers=args.jobs) as pool:
                futures = [pool.submit(shard_worker, task) for task in tasks]
                for future in as_completed(futures):
                    result = future.result()
                    results.append(result)
                    print(f'  shard={result["pair"]} status={result["status"]} '
                          f'canonical={result["canonical_solutions"]} '
                          f'seconds={result["seconds"]}', flush=True)
        else:
            results = [search(m, args.time, args.raw, not args.no_sym, None, args.exclude_welch)]
        print_summary(m, results, args.exclude_welch)


if __name__ == '__main__':
    main()
