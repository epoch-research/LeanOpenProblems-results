# A dense one-deletion trap for original-degree heavy packing

This is an obstruction to a **local optimization**, not an unrestricted
counterexample.  In fact the same graph has a full 1-heavy partition.
It strengthens the previously reviewed maximal-packing and longest-first
traps in a different direction: even replacing *one* selected cycle by
arbitrarily many new heavy cycles need not improve coverage.  It neither
settles the universal optimized-packing question nor proves Erdős 184.
`Submission/Spec.lean` is unchanged.  No claim of literature priority is
made.  The independent positive blow-up and block results are in
`HeavyBlowup184Research.md`.

## The result

Fix any `0<c<=1/4`.  There are even regular simple graphs `G` on arbitrarily
large `n`, and `c`-heavy cycle packings `P` leaving `Theta_c(n^2)` edges,
such that deleting any one member `C` of `P` and then adding **any number**
of edge-disjoint `c`-heavy cycles cannot strictly increase the total number
of covered edges.  Nevertheless `G` has a zero-residual integral 1-heavy
partition, optimal even in number of cycles.

This proves neither that `P` is a global optimum nor that a sequence of
coverage-preserving one-cycle moves cannot escape the trap.  The question
in the task explicitly allows global reselection, so this result alone is
not a counterexample to the target.

## Construction

Choose a fixed power of two `K>2/c` and let `a` tend to infinity through
powers of two, `a>=4`.  Set
\[
 b=Ka,\quad n=a+b,\quad D=b/4,\quad d=D-a.
\]
Then `a,b,D,d` are even, `0<d<b/2`, and `b` is a power of two.  Let
`A={A_0,...,A_{a-1}}`, `B=Z/bZ`.  Take the graph
\[
 G=K_{A\cup B}-(M_A\cup M_B),
\]
where `M_A` is any perfect matching in `A`, and `M_B` is the perfect
matching of differences `b/2` in `B`.  It is `(n-2)`-regular and even.
Write `H=K_A-M_A`, the desired residual.

On `B` take `R` to be the union of the Hamilton step cycles of odd
steps `1,3,...,d-1`; they are edge-disjoint, because `b` is a power of
two and `d-1<b/2`.  Their union is `d`-regular.  Set
\[
 R'=(K_B-M_B)-R,\qquad
 \deg(R')=b-2-d=3b/4+a-2\ge b/2.                            \tag{1}
\]
For all sufficiently large `b`, the established Csaba--Kühn--Lo--Osthus--
Treglown Hamilton-decomposition theorem (`/corpus/src/1401.4159/1factrevision.tex`,
lines 174--180) decomposes the even-regular `R'` into Hamilton cycles.
Call them `Q_i`.  They are `c`-heavy, since each has original mass
`b/(n-2)>1/2`.

We partition `K_{A,B} union R` into `b/2` further cycles.  Define
\[
 p_{2j}=2j,\quad p_{2j+1}=d-1-2j\ (0\le j<d/2),\quad p_d=d.
\]
For `0<=j<b/2` let `C_j` be
\[
 (A_0,B_{2j},A_1,B_{2j+1},\ldots,A_{a-1},B_{2j+a-1},
 B_{2j+a-1+p_1},\ldots,B_{2j+a-1+p_d}),                       \tag{2}
\]
closed back to `A_0`, with `B` indices modulo `b`.  These are the actual
cycles from the switch in `HeavySwitch184Research.md`, but here they are
the **bad** packing.  Each is simple: it contains all `a` vertices of `A`
and exactly the `D` distinct `B` offsets `0,...,D-1`.  Its two cross
neighbors at each `A_i` have opposite parity, so even translations cover
each `A`--`B` edge exactly once.  In the long `B` path, each odd step
`1,...,d-1` occurs twice with equal sign and opposite starting parity;
even translations therefore cover each edge of `R` exactly once.  Thus
`P={C_j} union {Q_i}` is edge-disjoint and leaves **exactly** `H`.

Every `C_j` has original mass
\[
 \frac{a+D}{n-2}=\frac{a+b/4}{a+b-2}>\frac14\ge c.          \tag{3}
\]
Every cycle of `H` has mass at most `a/(n-2)<c`, so `P` is maximal.  Its
residual has `a(a-2)/2=Theta_c(n^2)` edges.

## Proof of one-deletion optimality

After deleting a chosen `C_j`, all free edges lie in `H union C_j`.
Inside that graph, the long `B`-path in (2) has `d` edges; every interior
vertex has degree two, as do its two `B` endpoints (their other incident
edge is the corresponding `A`--`B` edge).  Any simple cycle using one edge
of this path must use the entire path.  A cycle avoiding it lies entirely
within `A` and the at most `a-1` short-segment `B` vertices.  Its original
mass is at most
\[
 \frac{2a-1}{n-2}<\frac{2a}{n-2}<c,                          \tag{4}
\]
by `K>2/c`.  Thus every heavy cycle in `H union C_j` uses all `d` long-path
edges, and any edge-disjoint family of such cycles contains at most one.
Every cycle in that graph has at most `a+D=|C_j|` vertices.  Replacing
`C_j` by any heavy family therefore covers no more edges than before.

If the deleted member is `Q_i`, then `H` and `Q_i` are vertex-disjoint.
The only heavy cycle in their union is `Q_i` itself, because all `H` cycles
are light.  Thus the same no-improvement conclusion holds for every
selected cycle.

## Unrestricted repair

`G=K_n-M` for a perfect matching `M`.  Walecki's decomposition partitions
it into `(n-2)/2` Hamilton cycles.  They are all original-1-heavy, with
mass `n/(n-2)`, and they meet the degree lower bound `(n-2)/2` on the
number of cycles.  This changes the old support globally and covers every
edge of `H`; it is therefore an unrestricted full solution.  The quadratic
local residual is *not* a heavy-packing counterexample.

## Finite check

`python3 -B Submission/HeavyOneSwap184Verify.py` constructs the actual
`(a,b,c)=(4,32,1/4)` graph, uses CP-SAT to find the required 13 Hamilton
factors of `R'`, enumerates all 304 simple cycles in the 16 one-deletion
mixed graphs, and verifies a Walecki full Hamilton partition.  The finite
instance has `n=36`, 612 edges, a 4-edge residual, 29 bad cycles, and a
17-cycle full repair.  The dense Hamilton-decomposition theorem and the
symbolic path argument, not this small computation, prove the infinite
`Theta_c(n^2)` statement.
