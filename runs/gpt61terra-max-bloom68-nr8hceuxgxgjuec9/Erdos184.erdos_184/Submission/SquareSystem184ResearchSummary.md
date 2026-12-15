# Square-system results: short index

Full proofs and precise hypotheses are in `SquareSystem184Research.md`;
`SquareSystem184ResearchVerify.py` constructs and checks actual partitions.
The universal Erdős–Gallai conjecture is **not** proved or disproved.

1. **Global switch, arbitrary overlap.** Two edge-disjoint spanning square
   factors have a 4-regular bipartite incidence *multigraph* `X`. If
   `X=Z dot-union W` is a 2-factorization with `b,c` components, their exact
   edge union partitions into at most `min(2b+c,b+2c)` simple cycles.
   Parallel incidences and 2-cycles are allowed. A specified pair of
   Hamilton incidence factors gives two Hamilton cycles of the original
   graph whenever an explicit opposite-point parity is even.
2. **Sparse linear affine class, exact optimum.** On four distinct vertical
   fibers of `AG(2,p)`, restrict lines of any `t` chosen slopes to four
   points and independently choose an arbitrary square on each support.
   The system is linear, has `n=4p`, `pt` input squares, and degree `2t`.
   For even `t`, it has a constructive partition into exactly `t` Hamilton
   cycles, and `tau=t` even allowing singleton edges. For odd `t`, the
   proved bound is `t-1+p<n/2`; if every square has one coherent order,
   `tau=t` for all `t>=2`. The even case includes `t -> infinity`,
   `t=o(p)`, hence sparse graphs with `omega(n)` input squares.
3. **No universal local radius.** For arbitrary `t,L>=2`, an elementary
   finite group construction gives a linear `2t`-regular square system
   with `t` spanning factors and Berge girth greater than `L`. No
   nontrivial nonworsening replacement of at most `L` original squares is
   possible, even with singles. When `L>=t`, a global opposite-pair switch
   gives a literal partition into at most `3n/4` cycles. Taking `L=t ->
   infinity` gives `omega(n)` input squares. An explicit affine-line
   example already has Berge girth exactly six and is rigid through five
   squares, while its optimal Hamilton partition is global.
4. **Large overlap and concentration.** A cyclic bipartite construction
   has `n=4s`, vertex/square incidence and pair overlap `t`, and an
   explicit cycle partition of size at most `n/4`, independent of `t,s`.
   For consecutive offsets and even `t`, it has exactly `t` Hamilton
   cycles and `tau=t`. A nonregular collection of even complete bipartite
   cells sharing two hubs has exact optimum `sum h_i/2`. In contrast,
   `K_{2,2k}` cannot strictly merge any subset of its original squares,
   including when singles are allowed, although its optimum is only `k`.
   A linear Berge-triangle-free affine family has unbounded ordinary graph
   codegree and still has an explicit optimal Hamilton partition.
5. **Batching barrier is not a lower bound on `tau`.** For all affine
   `F_4`-lines on `n=4^d` points, separate one-round repacking of groups of
   at most fixed `h` square factors requires `Omega(n^2)` pieces, even
   counting singles. Bounded-color, spanning-factor-preserving rounds need
   `Omega(log log n)` depth. Nevertheless, the proved dense-regular
   Hamilton-decomposition theorem gives optimal `tau=(n-1)/3` for all
   sufficiently large `d`.
6. **No near-identity reduction.** If a `C4`-free graph with `m` edges
   loses at most `d` of them and is completed to a square system with `h`
   helpers, then `m-d<=3h`. Even projective-plane incidence graphs have
   `m/n -> infinity`, so `O(n)` deleted and `O(n)` added edges cannot
   suffice in general. Two-clone blowups are square-partitionable, but
   projecting their cycles or deleting helpers is not an automatic partition
   conversion; a path blowup has two cycles projecting to zero mod 2.

Verification: `python Submission/SquareSystem184ResearchVerify.py` passed,
including all 59,049 orders of the two affine factors at `p=5`, exact edge
checks, and a 20,160-element finite-group certificate. `Spec.lean` was not
modified. The general nonresolvable, low-girth square-system case and any
valid reduction to arbitrary graphs remain open; no genuine superlinear
lower bound for `tau` was found.
