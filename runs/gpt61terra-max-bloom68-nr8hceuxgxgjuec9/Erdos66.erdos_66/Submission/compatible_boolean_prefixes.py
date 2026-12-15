#!/usr/bin/env python3
"""Certified finite tests for the ordered Boolean-prefix problem.

``verify`` uses only the Python standard library and exact rational bounds
for log and sqrt.  ``solve`` and ``extend`` additionally need OR-Tools;
``scip-extend`` needs PySCIPOpt; ``cnf114`` and ``encoding-check`` need
python-sat (PySAT).
This program is a finite experiment, not a proof of an asymptotic limit.
"""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
import itertools
import math
from pathlib import Path
import time

DATA = Path(__file__).with_name("compatible_prefix_witnesses.json")
SERIES_TERMS = 40
SCALE = 10**35


@lru_cache(maxsize=None)
def log_series(u):
    """Exact bounds for log((1+u)/(1-u)), 0 <= u < 1."""
    assert 0 <= u < 1
    v, term, total = u * u, u, Fraction(0)
    for j in range(SERIES_TERMS):
        total += term / (2 * j + 1)
        term *= v
    # The remaining positive series is <= term/((2J+1)(1-u^2)).
    return 2 * total, 2 * (total + term / ((2 * SERIES_TERMS + 1) * (1 - v)))


@lru_cache(maxsize=None)
def log_bounds(n):
    assert n >= 2
    k = n.bit_length() - 1
    power = 1 << k
    u = Fraction(n - power, n + power)  # at most 1/3
    a, b = log_series(u)
    lo2, hi2 = log_series(Fraction(1, 3))
    return a + k * lo2, b + k * hi2


def floor_q(q):
    return q.numerator // q.denominator


def ceil_q(q):
    return -floor_q(-q)


@lru_cache(maxsize=None)
def integer_bounds(n, c, k):
    """The exact ceil/floor of c*log(n) +/- k*sqrt(log(n))."""
    assert n >= 2 and c > 0 and k >= 0
    loglo, loghi = log_bounds(n)
    # isqrt(floor(S^2*x))/S <= sqrt(x) < (isqrt(...)+1)/S.
    sqrtlo = Fraction(math.isqrt(floor_q(loglo * SCALE * SCALE)), SCALE)
    sqrthi = Fraction(math.isqrt(floor_q(loghi * SCALE * SCALE)) + 1, SCALE)
    lower1 = ceil_q(c * loglo - k * sqrthi)
    lower2 = ceil_q(c * loghi - k * sqrtlo)
    upper1 = floor_q(c * loglo + k * sqrtlo)
    upper2 = floor_q(c * loghi + k * sqrthi)
    if lower1 != lower2 or upper1 != upper2:
        raise ArithmeticError(f"not enough rational precision for n={n}")
    return lower1, upper1


def counts(A, stop):
    """Ordered convolution, calculated directly from the stored set."""
    r = Counter()
    for a in A:
        for b in A:
            if a + b <= stop:
                r[a + b] += 1
    return r


def check_witness(w, *, stop=None, k=None, verbose=True):
    n0, N = w["n0"], w["N"] if stop is None else stop
    c = Fraction(w["c"])
    k = Fraction(w["K"]) if k is None else Fraction(k)
    A = set(w["A"])
    assert len(A) == len(w["A"]) and all(0 <= a <= w["N"] for a in A)
    r = counts(A, N)
    worst = (-1.0, 0, 0)
    for n in range(n0, N + 1):
        lo, hi = integer_bounds(n, c, k)
        assert lo <= r[n] <= hi, (n, lo, r[n], hi)
        worst = max(worst, (abs(r[n] - float(c) * math.log(n)) /
                            math.sqrt(math.log(n)), n, r[n]))
    if verbose:
        print(f"n0={n0}, N={N}, c={c}, K={k}, |A|={len(A)}, "
              f"max |r-c log|/sqrt(log)={worst[0]:.9f} at n={worst[1]}, r={worst[2]}")
    return r


def old_and_row(B, M, t, c, k):
    n = M + t
    r = sum(n - b in B for b in B)
    lo, hi = integer_bounds(n, c, k)
    row = {t - b for b in B if b <= t}
    return r, ceil_q(Fraction(lo - r, 2)), (hi - r) // 2, row


def check_local_row_feasibility(B, M, c, k):
    """No old-only upper violation; each row separately has a 0/1 solution."""
    for t in range(M):
        r, lo, hi, row = old_and_row(B, M, t, c, k)
        _, global_hi = integer_bounds(M + t, c, k)
        assert r <= global_hi, (M + t, r, global_hi)
        assert max(0, lo) <= min(len(row), hi), (M + t, lo, hi, len(row))



def tiny_structural_checks():
    """Exact small checks, not proofs of the general discrepancy theorems."""
    sets_checked = 0
    for M in range(1, 7):
        for mask in range(1 << M):
            B = {b for b in range(M) if mask & (1 << b)}
            T = [[int(j <= t and t - j in B) for j in range(M)] for t in range(M)]
            gram = [[sum(T[t][i] * T[t][j] for t in range(M)) for j in range(M)]
                    for i in range(M)]
            ordered = counts(B, 2 * M - 2)
            differences = Counter(a - b for a in B for b in B)
            energy = sum(v * v for v in ordered.values())
            assert energy == sum(v * v for v in differences.values())
            assert sum(x for row in T for x in row) == sum(M - b for b in B)
            assert sum(x * x for row in gram for x in row) <= M * energy
            sets_checked += 1
    # Test the coordinate-preserving dyadic rounding claim for every B and
    # every q on the quarter grid at M=4, computing H by complete enumeration.
    M, rounding_checked = 4, 0
    for mask in range(1 << M):
        B = {b for b in range(M) if mask & (1 << b)}
        T = [[int(j <= t and t - j in B) for j in range(M)] for t in range(M)]
        H = 0
        for subset in range(1 << M):
            J = [j for j in range(M) if subset & (1 << j)]
            best = M + 1
            for signs in itertools.product((-1, 1), repeat=len(J)):
                discrepancy = max(abs(sum(T[t][j] * s for j, s in zip(J, signs)))
                                  for t in range(M))
                best = min(best, discrepancy)
            H = max(H, best)
        for q in itertools.product(range(5), repeat=M):
            found = False
            for y in itertools.product((0, 1), repeat=M):
                if any((q[j] == 0 and y[j] != 0) or (q[j] == 4 and y[j] != 1)
                       for j in range(M)):
                    continue
                error4 = max(abs(sum(T[t][j] * (4 * y[j] - q[j]) for j in range(M)))
                             for t in range(M))
                if error4 <= 4 * H:
                    found = True
                    break
            assert found, (B, q, H)
            rounding_checked += 1
    print(f"tiny structure checks: {sets_checked} Gram/energy sets and "
          f"{rounding_checked} dyadic rounding cases passed")


def verify():
    data = json.loads(DATA.read_text())
    for name, w in data.items():
        print(name, end=": ")
        check_witness(w)

    # Sharp finite cutoff, with no assumption on x_0: exact logarithm bounds.
    for n in range(16, 115):
        expected = (2, 4) if n <= 24 else (2, 5) if n <= 54 else (3, 6)
        assert integer_bounds(n, Fraction(1), Fraction(1)) == expected
    print("N=114 CNF integer bounds certified exactly: [2,4], [2,5], [3,6].")

    # A fixed prefix can satisfy all individual next-row constraints and still
    # have no joint Boolean solution.  The following certificate is linear
    # AFTER the valid integer row-rounding cuts; it is not a certificate for
    # the weaker, unrounded continuous relaxation.
    B = set(data["dead_small_63"]["A"])
    M, c, k = 64, Fraction(1), Fraction(5, 4)
    check_local_row_feasibility(B, M, c, k)
    row = {n: old_and_row(B, M, n - M, c, k)
           for n in (64, 72, 73, 77, 81, 85)}
    assert [row[n][0] for n in (64, 72, 73, 77, 81, 85)] == [6, 5, 0, 4, 0, 6]
    assert all(row[n][2] == 0 for n in (64, 72, 85))
    assert row[73][1] == row[81][1] == 1 and row[77][2] == 1
    forced_zero = row[64][3] | row[72][3] | row[85][3]
    assert row[73][3] - forced_zero == {9}
    assert row[81][3] - forced_zero == {7, 10, 13}
    assert {7, 9, 10, 13} <= row[77][3]
    # An explicit solution of the weaker (unrounded) continuous relaxation
    # through 85; this distinguishes it from the strengthened-row LP.
    frac = {5: Fraction(1, 2), 7: Fraction(1, 4), 9: Fraction(1, 2),
            12: Fraction(1, 4), 13: Fraction(1, 4), 17: Fraction(1, 4)}
    for n in range(64, 86):
        old, _, _, support = old_and_row(B, M, n - M, c, k)
        value = old + 2 * sum(frac.get(j, 0) for j in support)
        lo, hi = integer_bounds(n, c, k)
        assert lo <= value <= hi, (n, lo, value, hi)
    print("small dead prefix: six-row linear contradiction after integer row cuts;")
    print("  rowwise tests pass, while the unrounded fractional LP is feasible through 85.")

    # A larger two-row integer-cut obstruction, despite all rowwise tests.
    B = set(data["dead_large_1023"]["A"])
    M, c, k = 1024, Fraction(1), Fraction(7, 4)
    assert set(range(36)) <= B
    check_local_row_feasibility(B, M, c, k)
    a = old_and_row(B, M, 10, c, k)
    b = old_and_row(B, M, 16, c, k)
    assert integer_bounds(1034, c, k) == integer_bounds(1040, c, k) == (3, 11)
    assert (a[0], a[1], a[3]) == (2, 1, set(range(11)))
    assert (b[0], b[2], b[3]) == (10, 0, set(range(17)))
    # y_9=1/2 satisfies the unrounded, integer-envelope relaxation through 1040.
    for n in range(1024, 1041):
        old, _, _, support = old_and_row(B, M, n - M, c, k)
        value = old + (1 if 9 in support else 0)
        lo, hi = integer_bounds(n, c, k)
        assert lo <= value <= hi, (n, lo, value, hi)
    print("large dead prefix after integer row cuts: sum(y[0:11]) >= 1 but")
    print("  sum(y[0:17]) <= 0; unrounded fractional relaxation is feasible through 1040.")

    # Check an actual compatible extension over the next full octave.
    w = data["tight_1023_extension"]
    A, M = set(w["A"]), 512
    B, C = {a for a in A if a < M}, {a - M for a in A if M <= a < 2 * M}
    old, whole = counts(B, 2 * M - 1), counts(A, 2 * M - 1)
    assert len(B) == 62 and len(A) == 93
    for t in range(M):
        assert whole[M + t] == old[M + t] + 2 * sum(t - b in C for b in B if b <= t)
    lo, hi = integer_bounds(1040, Fraction(1), Fraction(3, 2))
    assert (counts(A, 2047)[1040], hi) == (13, 10)
    print("K=3/2: exact M=512 frozen-prefix extension through 1023 verified;")
    print("  this particular 1023-prefix dies at n=1040: old r=13 > upper=10.")

    # A second chain has K=3/2 through 1023 and one fixed K=2 through 2047.
    chain = data["chain_2047"]
    check_witness(chain, stop=1023, k=Fraction(3, 2), verbose=False)
    prefix = {a for a in chain["A"] if a < 1024}
    assert len(prefix) == 92
    old = counts(set(chain["A"]), 4095)
    lo, hi = integer_bounds(2059, Fraction(1), Fraction(2))
    assert (old[2059], hi) == (14, 13)
    print("K=2 common-envelope chain through 2047 verified; its 1023-prefix")
    print("  also satisfies K=3/2, but the 2047-prefix dies at n=2059.")

    # Balanced sparse cyclic matching, deliberately NOT a true good prefix.
    M, L, q = 4096, 128, 4
    B = set(range(L))
    Y = {j for j in range(M) if j % L < q}
    assert len(B) == len(Y) == 128
    assert all(sum((t - b) % M in Y for b in B) == q for t in range(M))
    assert counts(B, 2 * M - 1)[127] == 128
    assert counts(B, 2 * M - 1)[M] == 0
    assert integer_bounds(M, Fraction(1), Fraction(7, 4))[0] >= 3
    print("cyclic template M=4096: |B|=|Y|=128 and every cyclic match is 4;")
    print("  it is not a good prefix, and the causal row at n=4096 is impossible.")

    # Check the Gram/additive-energy identity used in the discrepancy proof.
    M, B = 8, {0, 2, 3, 6}
    T = [[int(j <= t and t - j in B) for j in range(M)] for t in range(M)]
    gram = [[sum(T[t][i] * T[t][j] for t in range(M)) for j in range(M)]
            for i in range(M)]
    energy = sum(v * v for v in counts(B, 2 * M - 2).values())
    assert sum(x for row in T for x in row) == sum(M - b for b in B)
    assert sum(x * x for row in gram for x in row) <= M * energy
    print("small exact Gram/additive-energy identity check passed.")
    tiny_structural_checks()


def emit_cnf(N, filename, check_assignment=None):
    """Independent parity-reduced CNF encoding of c=K=1, n0=16."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool
    pool = IDPool()
    X = [pool.id(("x", i)) for i in range(N + 1)]
    formula = CNF()
    for n in range(16, N + 1):
        lo, hi = integer_bounds(n, Fraction(1), Fraction(1))
        ys = []
        for i in range((n + 1) // 2):
            j = n - i
            z = pool.id(("pair", i, j))
            ys.append(z)
            formula.extend([[-z, X[i]], [-z, X[j]], [-X[i], -X[j], z]])
        # r=2*sum(ys)+x[n/2] for n even, and r=2*sum(ys) for n odd.
        lower = ys + ([X[n // 2]] if n % 2 == 0 and lo % 2 else [])
        upper = ys + ([X[n // 2]] if n % 2 == 0 and hi % 2 == 0 else [])
        formula.extend(CardEnc.atleast(lower, (lo + 1) // 2, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
        formula.extend(CardEnc.atmost(upper, hi // 2, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    if filename is not None:
        formula.to_file(str(filename))
        print(f"CNF N={N}, variables={pool.top}, clauses={len(formula.clauses)}, file={filename}")
    if check_assignment is not None:
        from pysat.solvers import Solver
        A = set(check_assignment)
        with Solver(name="g4", bootstrap_with=formula.clauses) as solver:
            assert solver.solve(assumptions=[X[i] if i in A else -X[i]
                                             for i in range(N + 1)])
        print(f"CNF N={N}: independently checked the saved x-assignment is SAT")



def check_encoding():
    """Cross-check the CNF row encoding against exhaustive small truth tables."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool
    from pysat.solvers import Solver
    data = json.loads(DATA.read_text())
    emit_cnf(113, None, data["sharp_feasible_113"]["A"])
    checks = 0
    for n in (5, 6, 7, 8):
        for lo, hi in ((2, 4), (2, 5), (3, 6)):
            pool, f = IDPool(), CNF()
            X = [pool.id(("x", i)) for i in range(n + 1)]
            ys = []
            for i in range((n + 1) // 2):
                j = n - i
                z = pool.id(("pair", i, j))
                ys.append(z)
                f.extend([[-z, X[i]], [-z, X[j]], [-X[i], -X[j], z]])
            lower = ys + ([X[n // 2]] if n % 2 == 0 and lo % 2 else [])
            upper = ys + ([X[n // 2]] if n % 2 == 0 and hi % 2 == 0 else [])
            f.extend(CardEnc.atleast(lower, (lo + 1) // 2, vpool=pool,
                                    encoding=EncType.seqcounter).clauses)
            f.extend(CardEnc.atmost(upper, hi // 2, vpool=pool,
                                   encoding=EncType.seqcounter).clauses)
            with Solver(name="g4", bootstrap_with=f.clauses) as solver:
                for mask in range(1 << (n + 1)):
                    bits = [(mask >> i) & 1 for i in range(n + 1)]
                    r = sum(bits[i] * bits[n - i] for i in range(n + 1))
                    actual = solver.solve(assumptions=[X[i] if bits[i] else -X[i]
                                                       for i in range(n + 1)])
                    assert actual == (lo <= r <= hi), (n, lo, hi, mask, r)
                    checks += 1
    print(f"exhaustive parity/cardinality encoding check: {checks} row assignments passed")


def solve(args, extension=False):
    from ortools.sat.python import cp_model
    c, k = Fraction(args.c), Fraction(args.K)
    n0, N = args.n0, args.N
    assert n0 >= 2 and n0 <= N and c > 0 and k >= 0
    model = cp_model.CpModel()
    B = None
    if extension:
        data = json.loads(DATA.read_text())
        w = data[args.witness]
        M = w["N"] + 1
        assert n0 <= M <= N < 2 * M
        # Check that the frozen part really meets the SAME requested envelope.
        test = dict(w, n0=n0, c=str(c), K=str(k))
        check_witness(test, verbose=False)
        B = set(w["A"])
        old = counts(B, N)
        x = [model.NewBoolVar(f"y{j}") for j in range(N - M + 1)]
        for n in range(M, N + 1):
            t = n - M
            lo, hi = integer_bounds(n, c, k)
            row = [x[t - b] for b in B if b <= t]
            model.AddLinearConstraint(2 * sum(row) + old[n], lo, hi)
    else:
        x = [model.NewBoolVar(f"x{i}") for i in range(N + 1)]
        if args.fix_zero:
            model.Add(x[0] == 1)
        for n in range(n0, N + 1):
            terms = []
            for i in range((n + 1) // 2):
                j = n - i
                z = model.NewBoolVar(f"p_{i}_{j}")
                model.AddBoolAnd([x[i], x[j]]).OnlyEnforceIf(z)
                model.AddBoolOr([x[i].Not(), x[j].Not(), z])
                terms.append(2 * z)
            if n % 2 == 0:
                terms.append(x[n // 2])
            lo, hi = integer_bounds(n, c, k)
            model.AddLinearConstraint(sum(terms), lo, hi)
    if args.hint_witness:
        hint = json.loads(DATA.read_text())[args.hint_witness]
        S = set(hint["A"])
        last = min(N, hint["N"], args.hint_through if args.hint_through is not None else N)
        first = M if extension else 0
        for i in range(first, last + 1):
            model.AddHint(x[i - first], int(i in S))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = args.seed
    start = time.monotonic()
    result = solver.Solve(model)
    print(f"CP-SAT {solver.StatusName(result)}: c={c}, K={k}, n0={n0}, N={N}, "
          f"extension={extension}, seconds={time.monotonic()-start:.3f}, "
          f"conflicts={solver.NumConflicts()}, branches={solver.NumBranches()}")
    if result in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        if extension:
            A = B | {M + j for j, v in enumerate(x) if solver.Value(v)}
        else:
            A = {j for j, v in enumerate(x) if solver.Value(v)}
        witness = dict(n0=n0, N=N, c=str(c), K=str(k), A=sorted(A))
        check_witness(witness)
        if args.output:
            Path(args.output).write_text(json.dumps(witness, indent=2) + "\n")
            print("wrote", args.output)



def solve_scip(args):
    """The parity-tightened frozen-block system as a SCIP binary ILP."""
    from pyscipopt import Model, quicksum
    data = json.loads(DATA.read_text())
    w = data[args.witness]
    c, k = Fraction(args.c), Fraction(args.K)
    n0, N, M = args.n0, args.N, w["N"] + 1
    assert 2 <= n0 <= M <= N < 2 * M and c > 0 and k >= 0
    check_witness(dict(w, n0=n0, c=str(c), K=str(k)), verbose=False)
    B = set(w["A"])
    old = counts(B, N)
    model = Model("boolean_prefix_extension")
    model.hideOutput()
    model.setRealParam("limits/time", args.seconds)
    y = [model.addVar(vtype="B", name=f"y{j}") for j in range(N - M + 1)]
    for n in range(M, N + 1):
        t = n - M
        lo, hi = integer_bounds(n, c, k)
        lower = ceil_q(Fraction(lo - old[n], 2))
        upper = (hi - old[n]) // 2
        row = quicksum(y[t - b] for b in B if b <= t)
        model.addCons(row >= lower)
        model.addCons(row <= upper)
    start = time.monotonic()
    model.optimize()
    status = model.getStatus()
    print(f"SCIP status={status}, solutions={model.getNSols()}, seconds={time.monotonic()-start:.3f}, "
          f"c={c}, K={k}, n0={n0}, N={N}, M={M}")
    if model.getNSols():
        sol = model.getBestSol()
        A = B | {M + j for j, v in enumerate(y) if model.getSolVal(sol, v) > 0.5}
        witness = dict(n0=n0, N=N, c=str(c), K=str(k), A=sorted(A))
        check_witness(witness)
        if args.output:
            Path(args.output).write_text(json.dumps(witness, indent=2) + "\n")
            print("wrote", args.output)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("verify", help="verify all stored witnesses and exact certificates")
    sub.add_parser("encoding-check", help="check the N=113 witness against the independent CNF")
    q = sub.add_parser("cnf114", help="emit the independently proof-checkable N=114 CNF")
    q.add_argument("path")
    q = sub.add_parser("bounds", help="write certified integer bounds for a search")
    q.add_argument("--n0", type=int, required=True)
    q.add_argument("--N", type=int, required=True)
    q.add_argument("--c", default="1")
    q.add_argument("--K", required=True)
    q.add_argument("path")
    q = sub.add_parser("export", help="export a stored set as space-separated indices")
    q.add_argument("--witness", required=True, choices=sorted(json.loads(DATA.read_text())))
    q.add_argument("path")
    for name in ("solve", "extend", "scip-extend"):
        q = sub.add_parser(name)
        q.add_argument("--n0", type=int, required=True)
        q.add_argument("--N", type=int, required=True)
        q.add_argument("--c", default="1", help="positive rational, e.g. 1 or 3/2")
        q.add_argument("--K", default="1", help="nonnegative rational multiplier of sqrt(log n)")
        q.add_argument("--seconds", type=float, default=120)
        q.add_argument("--workers", type=int, default=4)
        q.add_argument("--seed", type=int, default=0)
        q.add_argument("--output")
        if name != "scip-extend":
            q.add_argument("--hint-witness", choices=sorted(json.loads(DATA.read_text())))
            q.add_argument("--hint-through", type=int)
        if name == "solve":
            q.add_argument("--fix-zero", action="store_true")
        else:
            q.add_argument("--witness", required=True, choices=sorted(json.loads(DATA.read_text())))
    a = p.parse_args()
    if a.command == "verify":
        verify()
    elif a.command == "encoding-check":
        check_encoding()
    elif a.command == "cnf114":
        emit_cnf(114, a.path)
    elif a.command == "bounds":
        assert 2 <= a.n0 <= a.N
        c, k = Fraction(a.c), Fraction(a.K)
        rows = []
        for n in range(a.n0, a.N + 1):
            lo, hi = integer_bounds(n, c, k)
            rows.append(f"{n} {lo} {hi}\n")
        Path(a.path).write_text("".join(rows))
        print(f"wrote {len(rows)} exact integer bounds to {a.path}")
    elif a.command == "export":
        data = json.loads(DATA.read_text())
        Path(a.path).write_text(" ".join(map(str, data[a.witness]["A"])) + "\n")
        print(f"exported {a.witness} to {a.path}")
    elif a.command == "scip-extend":
        solve_scip(a)
    else:
        solve(a, extension=(a.command == "extend"))


if __name__ == "__main__":
    main()
