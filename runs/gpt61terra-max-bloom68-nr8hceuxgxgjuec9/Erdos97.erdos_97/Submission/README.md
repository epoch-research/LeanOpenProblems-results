# Erdős 97: portable eight-vertex partial result

This is a **partial result**, not a proof or disproof of the unrestricted
Erdős 97 statement. The unchanged `Spec.lean` still contains its two original
unproved declarations. The result below uses the definitions in that file,
not either declaration.

## Result

`Submission.EightPoints` exports
`Erdos97.EightPoints.erdos97_card_le_eight`: if a finite set of points in the
Euclidean plane is nonempty, convex-independent, and has at most eight
points, it does not have the four-equidistant property from `Spec.lean`.
The distance may vary with the vertex, exactly as in the specification.
Equivalently, some vertex has fewer than four other vertices at every positive
distance. Thus any counterexample has at least nine vertices; the cases with
nine or more are **not** settled here.

For eight vertices, the proof counts incidences between vertices and
four-subsets containing three targets equidistant from the vertex. Four
convex-position targets admit at most two such centres; a selected
four-target set with a common centre admits only one. If `n = A.card` and
every vertex has four targets at some common positive distance, the resulting
inequality is

```
n * (1 + 4 * (n - 4)) + n ≤ 2 * Nat.choose n 4.
```

For `n = 8`, this reads `144 ≤ 140`, a contradiction. The at-most-seven
case uses the separate ordered-pair incidence bound in `GeometryWork`.
Neither proof assumes a cyclic ordering or a common radius across vertices.

## Modules and dependencies

All problem-specific imports are under `Submission`. `ConvexFour` and
`ThreeCentres` establish the crossing and three-centre obstruction;
`Equicenter` retains only the common-centre definition and uniqueness lemma;
`FourExceptions` retains the relevant four-set obstruction; and `EightPoints`
contains the incidence bound and final theorem. The copied helper declarations
use `Erdos97.Portable.*` namespaces, while the public theorem deliberately
keeps its original fully qualified name; import this version instead of another
module declaring that same theorem. `CounterexampleWork` supplies
the circle-intersection lemma. The independent results and finite relaxed
models in `GeometryWork` are retained, but its unrelated LRAT certificate and
external file reads were removed. These relaxed models are not planar
counterexamples and are not used to prove the eight-point result.

The unavoidable non-Submission import is `FormalConjecturesUtil`, already
imported by the unchanged specification, together with its standard Mathlib
and formal-conjectures library dependencies. The checked environment uses
Lean and Mathlib `v4.33.1`. No proof module imports the research tree or reads
external data files.

## Build and audit

In a Lake project providing the same `FormalConjecturesUtil` and Mathlib
versions, copy the `Submission` directory and run:

```
lake build Submission.EightPointsAudit
```

This builds the full proof dependency chain. `EightPoints.lean` prints the
axioms of the result; `EightPointsAudit.lean` also guards the exact dependency
list `[propext, Classical.choice, Quot.sound]` and checks the quantified
positive-radius formulation, the empty-set boundary case, and a singleton
instance. Warnings from the two pre-existing placeholders in `Spec.lean` are
expected; neither placeholder contributes an axiom to the partial theorem.

A clean-copy test rebuilt every `Submission` module from source with no
research directory and no original `Submission` build artifacts on the Lean
search path. Mathlib and the specification's `FormalConjecturesUtil` and
`FormalConjecturesForMathlib` libraries were supplied as pre-existing,
version-matched dependencies.

In this checkout, the unqualified `lake build` also expects the absent
`FormalConjectures` directory, and the library target `lake build Submission`
defaults to a nonexistent root `Submission.lean`. The explicit module target
above avoids both unrelated configuration issues. In a clean project, the
whole Submission library can instead be configured with:

```
[[lean_lib]]
name = "Submission"
globs = ["Submission.+"]
```

A clean build with that glob also recompiles the complete proof and audit.

## Additional restricted result

`Submission.PolarObstruction` kernel-checks a common-pole incidence bound: if a convex-independent finite set avoids a point `o`, then some vertex has at most two neighbors at the radius `dist p o`. This does not control other radii and does not prove the unrestricted conjecture.
