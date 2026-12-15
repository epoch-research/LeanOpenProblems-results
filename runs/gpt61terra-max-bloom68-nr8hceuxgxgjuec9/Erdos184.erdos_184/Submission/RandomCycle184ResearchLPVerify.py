#!/usr/bin/env python3
"""Optional independent optimization check of the 17-vertex heavy core.

Requires numpy, scipy, and ortools.  The main companion verifier has no
third-party dependencies.  This computes the full cycle LP and integral
packing over all 1,746 simple cycles of length at least five; the infinite
family and its matching lower bound are proved independently in the note.
"""
from __future__ import annotations

import numpy as np
from scipy.optimize import linprog
from ortools.sat.python import cp_model

from RandomCycle184ResearchVerify import all_simple_cycles, core_graph, cycle_edges


def main():
    _, core = core_graph()
    E = sorted(core)
    cycles = [C for C in all_simple_cycles(17, core) if len(C) >= 5]
    assert len(E) == 40 and len(cycles) == 1746
    edge_rows = {e: i for i, e in enumerate(E)}
    A = np.zeros((len(E), len(cycles)), dtype=np.int8)
    for j, C in enumerate(cycles):
        for e in cycle_edges(C):
            A[edge_rows[e], j] = 1
    lengths = np.array([len(C) for C in cycles], dtype=np.int64)
    assert np.array_equal(A.sum(axis=0), lengths)

    result = linprog(-lengths.astype(float), A_ub=A,
                     b_ub=np.ones(len(E)), bounds=(0, None), method='highs')
    assert result.success, result.message
    fractional_coverage = -result.fun
    assert abs(fractional_coverage - 40) < 1e-7
    assert np.max(A @ result.x) <= 1 + 1e-7
    print(f'HiGHS: {len(cycles)} heavy cycles, fractional coverage '
          f'{fractional_coverage:.10f} of {len(E)}.')

    model = cp_model.CpModel()
    variables = [model.NewBoolVar(f'cycle_{j}') for j in range(len(cycles))]
    for row in A:
        model.Add(sum(variables[j] for j in np.flatnonzero(row)) <= 1)
    model.Maximize(sum(int(lengths[j]) * variables[j]
                       for j in range(len(cycles))))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    assert status == cp_model.OPTIMAL, solver.StatusName(status)
    covered = round(solver.ObjectiveValue())
    assert covered == 37 and round(solver.BestObjectiveBound()) == 37
    print(f'CP-SAT: OPTIMAL integral coverage {covered} of {len(E)}; '
          f'deficit {len(E)-covered}.')


if __name__ == '__main__':
    main()
