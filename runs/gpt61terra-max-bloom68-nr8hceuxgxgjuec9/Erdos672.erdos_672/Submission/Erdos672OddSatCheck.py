#!/usr/bin/env python3
"""Independent SAT/LRAT checks of finite residue-cover certificates.

Requires kissat, drat-trim, and lrat-check on PATH.  The program generates a
DIMACS formula, gets a RUP-only proof from `kissat --plain`, checks it using
`drat-trim -U`, then checks the resulting LRAT certificate independently.
By default it checks k=43 and k=44; --full also checks k=54, taking several
minutes and substantial temporary disk space.  No SAT result is used as an
axiom in Lean.
"""
from itertools import combinations
from math import isqrt
from pathlib import Path
import argparse
import subprocess
import tempfile


def formula(k, include_three_aps):
    primes = [p for p in range(5, k)
              if all(p % q for q in range(2, isqrt(p)+1))]
    choices = {p: range(min(p, k-p)) for p in primes}
    var = {(p,r): i+1 for i,(p,r) in
           enumerate((p,r) for p in primes for r in choices[p])}
    clauses = []
    for p in primes:
        # Choose exactly one residue class; an empty actual p-row may be
        # extended by any choice, so this only enlarges the model space.
        clauses.append([var[p,r] for r in choices[p]])
        clauses += [[-var[p,a], -var[p,b]] for a,b in combinations(choices[p],2)]
    patterns = [(a,b) for a in range(k) for b in range(a+1,min(k,a+3))]
    if include_three_aps:
        patterns += [(a,a+h,a+2*h) for a in range(k)
                     for h in range(1,(k-1-a)//2+1)]
    for I in patterns:
        # Every forbidden pattern must meet at least one selected residue.
        clauses.append(sorted({var[p,i%p] for p in primes for i in I
                               if i%p < min(p,k-p)}))
    return var, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true',
                        help='also check k=54 (slow, large certificates)')
    args = parser.parse_args()
    checks = [(43, False), (44, True)]
    if args.full:
        checks.append((54, True))
    with tempfile.TemporaryDirectory(prefix='e672-odd-sat-') as directory:
        tmp = Path(directory)
        for k, three in checks:
            variables, clauses = formula(k, three)
            cnf, drat, lrat = (tmp/f'{k}.{ext}' for ext in ('cnf','drat','lrat'))
            with cnf.open('w') as f:
                f.write(f'p cnf {len(variables)} {len(clauses)}\n')
                for clause in clauses:
                    f.write(' '.join(map(str,clause)) + ' 0\n')
            solve = subprocess.run(['kissat','--plain','-q',str(cnf),str(drat)],
                                   capture_output=True, text=True)
            assert solve.returncode == 20 and 'UNSATISFIABLE' in solve.stdout
            trim = subprocess.run(['drat-trim',str(cnf),str(drat),'-U','-L',str(lrat)],
                                  capture_output=True, text=True)
            assert trim.returncode == 0 and 's VERIFIED' in trim.stdout
            check = subprocess.run(['lrat-check',str(cnf),str(lrat)],
                                   capture_output=True, text=True)
            assert check.returncode == 0 and 'c VERIFIED' in check.stdout
            print(f'k={k}, three-AP={three}: {len(variables)} variables, '
                  f'{len(clauses)} clauses; RUP and independent LRAT both verified',
                  flush=True)


if __name__ == '__main__':
    main()
