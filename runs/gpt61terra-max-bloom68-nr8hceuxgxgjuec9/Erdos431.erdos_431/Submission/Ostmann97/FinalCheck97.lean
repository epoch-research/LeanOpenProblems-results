import Submission.Ostmann97.Threshold97
/-!
# Fixed-threshold 97 audit and source rebuild

This file audits a partial result, not `Erdos431.erdos_431` or its negation.
The result rules out agreement **from 97 onward** (and hence any threshold at
most 97); it does not rule out a later, unknown threshold. The proof avoids
`Submission.Spec` entirely. The finite grid examines cross-sums only up to 2997,
but this is not a bound on the mismatch witness.

`CNF97Data` and `LRAT97Data` are literal strings encoding untrusted inputs.
`NamedLRAT` produces ordinary kernel-checked declarations from them. The
segmented equality and bridge prove that the refuted formula is a consequence
of the actual Lean-defined prime-sum grid, so the input files, solver, parser,
and elaborator are not trusted for the mathematical claim.

To rebuild from these source files with the project's Lake environment and
`Submission` library Lean options, run the following as **bash** in the project
root, assuming the project dependencies and `FormalConjecturesUtil` are already
built (use `lake build +FormalConjecturesUtil:olean` if needed). No research
directory, certificate file, or prebuilt submission artifact is needed, and no
network access is needed once dependencies are available. The temporary objects
are removed even on failure. These deliberately sequential steps avoid Lake's
potentially memory-intensive parallel scheduling; `-M` is in MB and `-s` in KiB.

```bash
(
  set -eu
  scratch=$(mktemp -d "$PWD/Submission/Ostmann97/.rebuild.XXXXXX")
  trap 'rm -rf "$scratch"' EXIT
  out="$scratch/lib/lean"
  mkdir -p "$out/Submission/Ostmann97"
  search="$out:$(lake env printenv LEAN_PATH)"
  opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true
        -Dweak.linter.style.copyright.formalConjectures=false
        -Dweak.linter.style.namespace=false -Dweak.linter.style.stubs=true
        -Dweak.linter.style.openClassical=true)
  build() {
    local m="$1" jobs="${2:-1}" memory="${3:-9000}" stack="${4:-65536}"
    lake env env LEAN_PATH="$search" lean -j "$jobs" -M "$memory" -s "$stack" \
      "${opts[@]}" -R . -o "$out/Submission/Ostmann97/$m.olean" \
      "Submission/Ostmann97/$m.lean"
  }
  for m in Partial NamedLRAT CNF97Data LRAT97Data PrimeTrial Arithmetic97 Grid97 Seg97Common; do
    build "$m"
  done
  for i in $(seq -w 0 40); do build "Seg97C$i"; done
  build Seg97Combined
  build Named97 4 12000 65536
  build Core97Segmented 1 24000 262144
  build Bridge97 1 12000 65536
  build Threshold97 1 12000 65536
  lake env env LEAN_PATH="$search" lean -j 1 -M 12000 -s 65536 "${opts[@]}" \
    -R . Submission/Ostmann97/FinalCheck97.lean
)
```

The `.olean` output is only a temporary cache. In particular, putting the scratch
root first in `LEAN_PATH` is important: the project's existing `Submission`
artifacts must not shadow these freshly built modules.
-/
open scoped Pointwise

-- Check the exact public statement, independently of pretty-printing.
example (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) :
    ¬ (∀ n ≥ 97, n ∈ (A + B : Set ℕ) ↔ n.Prime) :=
  Ostmann97.no_agreement_from_ninety_seven A B hA hB

#check Ostmann97.no_agreement_from_ninety_seven
#check Ostmann97.mismatch_ge_ninety_seven
#check Ostmann97.no_agreement_from_le_ninety_seven
#check Ostmann97.no_genuine_grid
#print axioms Ostmann97Data.cnf
#print axioms Ostmann97Data.lrat
#print axioms OstmannFinite97Core.unsat
#print axioms Ostmann97.parsedCNF_eq
#print axioms Ostmann97.finiteCNF_unsat
#print axioms Ostmann97.no_genuine_grid
#print axioms Ostmann97.no_agreement_from_ninety_seven
#print axioms Ostmann97.mismatch_ge_ninety_seven
#print axioms Ostmann97.no_agreement_from_le_ninety_seven
