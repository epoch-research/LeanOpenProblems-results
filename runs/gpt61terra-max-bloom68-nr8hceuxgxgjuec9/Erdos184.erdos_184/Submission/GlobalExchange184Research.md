# Erdős 184: global cyclic exchanges and an optimal-LP support barrier

## Status

This is an **independent partial attempt**, not a proof or disproof of
`Submission/Spec.lean`.  The specification asks for one constant `C` such
that every finite simple `n`-vertex graph has an **edge partition** into at
most `Cn` simple cycles and singleton edges.  The equivalent classical
interpretation was checked in `Independent184.lean`.  `Spec.lean` is
unchanged, and no `sorry` has been filled.

The main rigorous results below are:

* A complete classification of fractional partitions of cost 2 supported on
  at most four Hamilton cycles of a 4-regular graph.  In the first genuinely
  nonintegral case, four half-weight cycles have a `K_4` incidence pattern;
  the graph's edge vector is not even in their binary or signed-integer span.
* An explicit **optimal basic** half-integral LP solution on
  `K_{2m,2m,2m}` has only `4m` positive Hamilton-cycle variables and cost
  `2m = n/3`, but **every signed-integer or binary combination of those
  prescribed cycles has error at least `n²/9` edges**.  The bound is exact.
  The integer span has index `2^m` in its saturation.  Nevertheless
  `tau=phi=n/3`: an explicit half-signed exchange introduces new Hamilton
  cycles and attains the integral optimum.  Thus this is a support-rounding
  obstruction, not an integrality gap or a counterexample to Erdős 184.
* The Petersen ring of `LPGapResearch.md` in fact has a cost-2 fractional
  partition supported on **four**, rather than eight, Hamilton cycles for
  every `k>=3`.  This support size is minimal, its binary/integer span misses
  the graph, and its integral optimum is `k+2`.  A dense cyclic overlay has an
  optimal `O(n)`-cost fractional solution with quadratic discrepancy; summing
  the isolated optima gives `Theta(n²)` although a verified global cycle
  partition is linear.
* An elementary **cyclic successor exchange** simultaneously refactors
  `mt` edge-disjoint short circuits into at most `m` actual cycles.  In the
  33-vertex frozen example it replaces 44 triangles by four Hamilton cycles,
  although every at-most-three-piece switch is rigid.  A related sorted-gap
  rule gives a linear partition for bipartite cyclic orbit pairs.  With the
  explicitly cited 4-regular Cayley Hamilton theorem, it also gives the
  sharp Hajós bound for even circulants and a linear bound for graphs with
  a sparse cyclic-action quotient.
* The analogous whole-matching permutation rule **fails for binary groups**:
  explicit `n=3m`-vertex graphs have `m²` input triangles, and even completely
  arbitrary permutations of all their original layer matchings leave at
  least `m²/2=n²/18` cycles.  The same graph has an explicit optimum of
  `m=n/3` Hamilton cycles, obtained by changing the matching system itself.
  The obstruction is to this restricted refactorization, not to arbitrary
  global circuit exchanges.

The examples prove that **choosing an arbitrary optimal basic fractional
solution and rounding its original cycle coordinates with `O(n)` edge
corrections is impossible**.  They do not rule out choosing a different LP
solution, adding new circuits, or a more sophisticated global exchange.
They also do not prove such an exchange exists for arbitrary graphs.

Here and below `tau(G)` is the minimum number of cycles and singleton edges
in an edge partition, and `phi(G)` is the fractional equality-partition LP
with nonnegative cycle and singleton variables.  If `G` is even, the
singleton edges in any partition themselves form an even graph and can be
replaced by simple cycles.  Thus a cycle-only partition is the relevant
integral object for the even examples.

## 1. Four Hamilton columns: the exact minimal algebraic obstruction

Let `G` be a 4-regular simple graph on `n>=5` vertices.  Suppose a fractional
partition of total cost 2 uses `s` **distinct**, positive-weight simple
cycles.  In fact every positive piece is Hamiltonian: `|E(G)|=2n`, every
piece has at most `n` edges, and equality holds in
`2n = sum x_P |P| <= n sum x_P`.  Let the Hamilton cycles be `C_1,...,C_s`
and their weights `lambda_i>0`.  Then `sum_i lambda_i=2` and
`lambda_i<=1`.

**Four-column classification.**

1. If `s<=3`, two of the support cycles already partition `G`.  In fact a
   positive support of three *distinct* cycles is impossible.
2. If `s=4`, either two support cycles partition `G`, or every weight is
   `1/2`, every edge occurs in exactly two support cycles, and every one of
   the six possible pairs of cycle labels occurs on some edge.  In the
   latter case `1_E` is not in the `F_2` span or the signed-integer span of
   the four cycle vectors.

**Proof.** If some `lambda_i=1`, no other positive cycle can share an edge
with `C_i`.  The complement of a Hamilton cycle in a 4-regular graph is
2-regular.  Any Hamilton cycle disjoint from `C_i` must therefore be exactly
that complement.  Hence there are at most two distinct positive support
cycles, and they partition `G`.

Otherwise all weights are strictly below 1.  Each edge's membership subset
has total weight 1, as does its complement among the `s` labels.  Neither
subset can be a singleton.  For `s<=3` this is impossible.  For `s=4` every
edge occurs in exactly two cycles.  Let `a_ij` be the number of edges whose
membership pair is `{i,j}`.  Every Hamilton cycle has `n` edges, so
`sum_{j!=i} a_ij=n`.  These four equations give

```text
a_12 = a_34,       a_13 = a_24,       a_14 = a_23.             (1)
```

Let `T` be the graph on the four labels with `ij` present if `a_ij>0`.
If `T` is bipartite, choose one color class.  Every graph edge then lies in
exactly one chosen cycle; at every vertex the chosen cycles have total
 degree 4, so exactly two cycles are chosen.  They are an integral partition.
If `T` is not bipartite, it contains a triangle.  Equation (1) forces the
three opposite edges to be present too, so `T=K_4`.  The equations
`lambda_i+lambda_j=1` for all pairs force every weight to be `1/2`.  The
same equations have neither an integer solution nor a solution over `F_2`:
adding the three equations of a triangle gives `0=1` in `F_2`. ∎

This is not just a failure to select a subfamily.  If all output cycles of a
cycle-only partition have edge vectors in the `F_2` span of the four original
cycles, then their sum is also in that span, contradicting the last
statement.  A successful exchange must create at least one circuit outside
the old span.  Splitting an even symmetric difference into its connected
simple circuits can leave the span; the claim does **not** forbid such an
operation.

### Exact lattice and discrepancy lemma

In the nonintegral four-column case put
`L=Z{1_C1,1_C2,1_C3,1_C4}` and
`L_sat=span_Q(L) intersect Z^E`.  All six pair rows occur, so the four
columns are linearly independent over `Q`; the rows `12,13,23,14` have
determinant of absolute value 2.  If a rational vector
`sum_i a_i 1_Ci` is integer on every edge, then every `a_i+a_j` is an
integer.  The three pair sums on a triangle show `2a_i` is an integer, and
all four coefficients have the same integral/half-integral parity.  It follows
that

\[
  L_{\rm sat}/L\cong \mathbb Z/2\mathbb Z,\qquad
  1_E=\tfrac12\sum_{i=1}^4 1_{C_i}\notin L.                 \tag{2}
\]

For any signed integers `z_i`, the three errors `z_i+z_j-1` on every label
triangle cannot all vanish.  Summing over all four triangles, and using that
each pair lies in two triangles, gives

\[
 \sum_{i<j}|z_i+z_j-1|\ge2.                                 \tag{3}
\]

The identical counting works for the number of wrong membership pairs,
both over the integers and modulo 2.  If every pair class contains at least
`w` edges, the signed `l1` error, signed Hamming error, and binary Hamming
error are all at least `2w`.  If two
opposite minimum classes each have size `w`, setting `(z_1,z_2,z_3,z_4)`
to `(1,1,0,0)` attains `2w`.

## 2. Quadratic error at an optimal basic LP solution, yet no true gap

Let `O=K_{2,2,2}` on vertices `0,...,5`, with parts `{0,1}`, `{2,3}`,
`{4,5}`.  The following four Hamilton cycles and fifth cycle `D` are explicit:

```text
C1 = 0 2 1 4 3 5
C2 = 0 2 5 1 3 4
C3 = 0 3 1 4 2 5
C4 = 0 3 5 1 2 4
D  = 0 4 2 5 1 3
```

Each of the 12 edges belongs to exactly two `C_i`, and each label pair
occurs on exactly two edges.  For example `02` has pair `12`, `05` pair
`13`, and `13` pair `23`.  `C1` and `D` are edge-disjoint and partition `O`.
The identity

\[
       1_D=\tfrac12(-1_{C_1}+1_{C_2}+1_{C_3}+1_{C_4})       \tag{4}
\]

is coordinatewise integral, although `1_D` is outside the binary and integer
span of the four `C_i`.  It is an exact exchange of the four half-weight
cycles for the two actual Hamilton cycles `C1,D`.

### An all-orders lift and edge-disjoint overlay

For each integer `m>=1`, use vertex set `V(O) x Z_m`.  Orient every base edge
`uv` from its smaller to its larger endpoint.  Set `b_uv=-1`, except
`b_34=b_35=1`, and set `c_02=c_03=1` and all other `c_uv=0`.  For each
`t in Z_m` define a graph `H_t` by including, for each base edge `uv` and
`x in Z_m`, the edge

\[
       (u,x)\,(v,x+b_{uv}t+c_{uv}).                           \tag{5}
\]

On the four displayed `C_i`, the oriented `b`-sum is zero and the `c`-sum
is `+1`; on `D`, the sums are zero and `-1`.  Consequently each base cycle
lifts to **one** Hamilton cycle on all `6m` vertices of `H_t`: each trip
around the base cycle advances the sheet by a generator `+1` or `-1` of
`Z_m`.  Denote these lifts by `C_{t,i}` and `D_t`.  Equation (4) holds in
`H_t`, and `C_{t,1},D_t` partition its edges.

Since every `b_uv` is `+1` or `-1`, as `t` ranges over `Z_m` each possible
voltage on each base edge occurs once.  The graphs `H_t` are edge-disjoint
and their union is

\[
        X_m=K_{2m,2m,2m},\quad N=6m,\quad |E(X_m)|=12m^2.   \tag{6}
\]

Give each of the `4m` cycles `C_{t,i}` weight `1/2`.  Every edge has total
weight 1 and the objective value is `2m`.  Each cycle or singleton has at
most `N` edges, so the edge-count dual gives `phi(X_m)>=12m²/N=2m`.  The
cycles `C_{t,1},D_t` also form an actual partition into `2m` Hamilton cycles.
Thus

\[
        \boxed{\phi(X_m)=\tau(X_m)=2m=N/3.}                 \tag{7}
\]

This is an **optimal basic feasible solution**: in each `H_t`, the four
positive columns are independent by the determinant in Section 1, and the
`H_t` edge supports are disjoint.  The full LP has identity singleton
columns, so these independent positive columns extend to a basis.

Every label pair occurs on `2m` edges of each `H_t`.  Applying (3) in each
edge-disjoint block, with arbitrary signed integers `z_{t,i}`, yields the
exact value

\[
 \boxed{\min_z\left\|1_{E(X_m)}-\sum_{t,i}z_{t,i}1_{C_{t,i}}\right\|_1
       =4m^2=N^2/9.}                                       \tag{8}
\]

The same exact value holds for Hamming distance to the signed-integer span
and to the binary span.  Equality is obtained by choosing `C_{t,1},C_{t,2}`
in every block.
The lattice saturation quotient is `(Z/2Z)^m`, with index `2^m`, by the
disjoint-support version of (2).  Any correction using signed singleton
columns alone therefore needs total absolute coefficient at least `N²/9`.
There is also a direct nonnegative packing obstruction.  Any two original
support cycles in the same `H_t` intersect, while cycles from different
`H_t` are edge-disjoint.  Thus at most `m` original support cycles can be
selected in a partition.  The exact best partition restricted to original
support cycles and singleton edges has

\[
      m+(12m^2-6m^2)=6m^2+m=N^2/6+N/6                       \tag{8a}
\]

pieces.  The actual two-Hamilton exchange (4) avoids that cost by creating
new cycles.  This example refutes an `O(n)`-edge-discrepancy claim for an
**arbitrary prescribed optimal basic solution**, even when the graph is
simple, connected, even and dense, every positive cycle is Hamiltonian, and
all weights are one half.  It does not refute the existence of a different,
integral optimum, which (7) exhibits.

## 3. Four-cycle support for the unbounded-gap ring

Let `P` be the Petersen graph and `H=L(P)`.  Label the 15 edges of `P`,
hence the 15 vertices of `H`, by

```text
0:68  1:69  2:04  3:34  4:05  5:79  6:27  7:38
8:16  9:58  10:12  11:57  12:49  13:23  14:01.
```

Put `F=H-0`, with left ports `(1,8)` and right ports `(7,9)`.  For `k>=3`,
make a ring `R_k` from `k` disjoint `F` blocks, adding the two edges from
right port `j` of block `i` to left port `j` of block `i+1`, for each
`j=0,1` and `i` modulo `k`.  The graph is simple and 4-regular, with
`n=14k` and `m=28k`.

The following four spanning paths of `F` have the indicated left/right
endpoints:

```text
P1  1  5 12  3  2 14  8 10 13  6 11  4  9  7   (1,7)
P2  1  8 14 10  6  5 11  9  4  2 12  3 13  7   (1,7)
P3  8  1 12  5  6 10 13  7  3  2 14  4 11  9   (8,9)
P4  8 10 14  4  2 12  1  5 11  6 13  3  7  9   (8,9)
```

Join copies of `P_i` through the corresponding same-state connectors to
obtain four Hamilton cycles `C_i` of `R_k`.  Direct edge counting shows each
internal edge appears twice, and each connector appears in the two cycles of
its state.  The six membership-class sizes are

\[
 a_{12}=a_{34}=4k,\qquad
 a_{13}=a_{14}=a_{23}=a_{24}=5k.                           \tag{9}
\]

Therefore the four half-weight cycles give `phi(R_k)=2`; the lower bound is
`|E|/n=2`.  Section 1 proves no three positive Hamilton columns can give a
nonintegral cost-2 partition, and the next paragraph proves `tau(R_k)>2`,
so four is the **minimum possible support size** of an optimal LP solution.
By (3) and (9), the minimum binary Hamming or signed-integer `l1` error of
this support is exactly `8k=4n/7`.

The first path's complement in `F` is the triangle `(3,7,13)` and the path

```text
Q = 8 1 12 2 4 14 10 6 5 11 9.
```

Joining the `Q` paths using state-1 connectors and taking the `k` triangles
shows `tau(R_k)<=k+2`.  Equality, proved in `LPGapResearch.md`, follows from
the following two finite port facts, independently rechecked by the verifier:

* `H` cannot be partitioned into two Hamilton cycles.
* If `F` is partitioned into a Hamilton cycle and two vertex-disjoint paths
  on all four ports, those paths pair `1` to `8` and `7` to `9`.

For completeness, the first fact follows from Petersen non-Hamiltonicity:
color a putative Hamilton decomposition of `L(P)` red/blue.  Every triangle
corresponding to a Petersen vertex is mixed; the Petersen edges whose
line-graph vertices have local red degree 1 form a 2-factor whose components
correspond to red components, giving a Petersen Hamilton cycle.  Petersen
non-Hamiltonicity follows by considering 0, 2 or 4 spokes.  The second fact
follows by reinserting vertex 0 and coloring its four edges blue: a blue
triangle through 0 gives the required port pairs, while otherwise the same
mixed-triangle argument gives a Petersen Hamilton cycle.

In any partition, a piece must lie wholly in each `F` block.  Without one,
its 26 internal edges would be covered by at most two crossing cycles.  A
crossing cycle using four boundary edges has at most 12 internal edges;
two using two boundary edges each have at most 13 each.  Equality would give
two disjoint Hamilton paths in `F`, which close through vertex 0 to the
forbidden decomposition of `H`.  If only `k+1` pieces existed, one crossing
cycle would use all connectors and each block's one internal piece would be a
Hamilton cycle.  The port fact would make the crossing edges form `k`
separate cycles, a contradiction.  Therefore

\[
 \boxed{\tau(R_k)=k+2,\qquad \phi(R_k)=2.}                  \tag{10}
\]

The complement of **any** Hamilton cycle has at least `k+1` components, by
(10); the displayed first Hamilton cycle attains this.  Thus even a global
operation that chooses one input Hamilton cycle and decomposes its 2-factor
complement cannot have cost bounded solely by the fractional optimum.
Equation (4), with `D` replaced by the whole complementary 2-factor, is still
valid; it yields one long `Q`-cycle plus `k` triangles, not one circuit.
In particular no multiplicative `tau <= A phi` bound is possible.  More
quantitatively, any proposed universal bound `tau <= A phi + Bn` must have
`B>=1/14` even when restricted to Eulerian graphs with four half-weight
Hamilton cycles.  The larger odd-degree bipartite lower bound in
`LPGapResearch.md` supplies other necessary constraints on `A,B`.

## 4. Dense spanning overlays: independent repair is quadratically wasteful

Fix `k>=3` and a prime `p>=5`.  Take `p` sheets over every vertex of `R_k`.
Give `R_k` any proper coloring `h:V(R_k)->{0,1,2,3,4}`; a greedy coloring
exists because its maximum degree is 4.  Orient the two connector edges at
one chosen interface clockwise and give them voltage `c=1`; give all other
edges `c=0`, with opposite orientations negating voltages.  For each
`t in F_p`, lift every oriented edge `u->v` by

\[
  (u,x)\longmapsto (v,x+c(u,v)+t(h(v)-h(u))).                \tag{11}
\]

Call the resulting spanning 4-regular graph `H_t`.  The gradient term is a
vertex relabeling, so all `H_t` are isomorphic to the `c`-lift.  The latter
unwinds the `k` blocks into one ring of `kp` blocks: it is `R_{kp}`.
Because `h(v)-h(u)` is nonzero modulo `p`, the `H_t` have disjoint edge sets
and their union is the `p`-fold independent-set blow-up `Y` of `R_k`.

Each of the four Hamilton cycles in Section 3 uses exactly one of the two
special interface edges.  Its voltage sum in every `H_t` is 1, so it lifts
to a Hamilton cycle of `Y`'s full vertex set.  The four lifts per `H_t`,
weighted by `1/2`, give an optimal basic fractional partition of `Y`.  With
`N=14kp`,

\[
 |E(Y)|=28kp^2,\qquad \phi(Y)=2p,\qquad
 \operatorname{dist}_{\ell_1,\,\mathbb Z\text{-span}}
 =\operatorname{dist}_{H,\,\mathbb F_2\text{-span}}
 =8kp^2.                                                    \tag{12}
\]

The distance equality follows from the blockwise class sizes in (9), each
multiplied by `p`.  The lattice saturation index is again `2^p`.  For fixed
`k`, the distance is `(2/(49k))N²`, although the optimal fractional cost is
only `2p=O(N)`.  At most one of the four support cycles can be selected from
each `H_t`, so restricting integral pieces to the original support and
singleton edges costs exactly `14kp²+p`, also quadratic for fixed `k`.

Solving the spanning graphs `H_t` **separately** would use exactly

\[
 \sum_t\tau(H_t)=p(kp+2).                                   \tag{13}
\]

This number is **not** a lower bound for `tau(Y)`.  Indeed, globally mix the
copies as follows.  Over every base edge is a `K_{p,p}`.  Label both fibers
by `Z_p`, leave the offset-0 matching, and pair offsets `(1,2),(3,4),...`.
Each pair gives a Hamilton `2p`-cycle.  The remaining offset-0 edges form
`p` vertex-disjoint copies of `R_k`; decompose each into `k+2` cycles.
The resulting actual partition has

\[
 \boxed{\tau(Y)\le 14k(p-1)+p(k+2)
       =15kp+2p-14k < (47/42)N.}                            \tag{14}
\]

For `p>14`, the independent optimum sum (13) already exceeds the displayed
global partition by `k(p-1)(p-14)`; for fixed `k`, their ratio diverges as
`p` grows.  This is a concrete, spanning, edge-disjoint version of the
warning in `MatroidCutSwitchResearch.md`: cycles from different conflict
families really must be allowed to mix.  We do **not** claim (14) is the
exact optimum of `Y`, nor that the family violates the linear conjecture.

## 5. A genuinely global cyclic successor exchange

Let `ell>=3`, `m>=1`, and let `t>=1`.  On `ell` disjoint copies of `Z_m`,
give each factor `i=1,...,t` offsets `a_{i,0},...,a_{i,ell-1}` satisfying

\[
  \sum_j a_{i,j}=0\pmod m,\qquad
  a_{1,j},...,a_{t,j}\text{ are distinct for each fixed }j. \tag{15}
\]

Factor `i` contains, for every part `j` and `x in Z_m`, the matching edge
`(j,x)((j+1) mod ell,x+a_{i,j})`.  It is the disjoint union of `m` simple
`ell`-cycles.  All factors are edge-disjoint, so the starting partition has
`mt` pieces.

Choose one layer `j0`.  Sort its `t` offsets around `Z_m`; let `pi(i)` be
the successor of `i`, and let `g_i` be the positive circular gap to the
successor, taking `g_i=m` when `t=1`.  Thus `sum_i g_i=m`.  In every new
factor `i`, keep all its old layer matchings except `j0`, and take layer
`j0` from factor `pi(i)`.  These new factors still partition all edges.
After one trip through the `ell` layers, the sheet advances by
`a_{pi(i),j0}-a_{i,j0}`, so new factor `i` consists of exactly

\[
 \gcd(m,g_i)\quad\text{simple cycles of length }\ell m/\gcd(m,g_i).
\]

Consequently the entire exchange produces at most

\[
 \boxed{\sum_i\gcd(m,g_i)\le\sum_i g_i=m}                  \tag{16}
\]

actual cycles on `ell*m` vertices.  This works for **composite** `m` as well
as primes.  If `m` is prime and `t>1`, all `g_i` are nonzero modulo `m`,
so there are exactly `t` Hamilton cycles; the edge-count bound proves that
number optimal.  This is an explicit global permutation of a whole layer of
matchings, not an iteration of a bounded-size switch.

For the concrete 3-switch trap in `MatroidCutSwitchResearch.md`, take
`m=11`, `ell=3`, `A={0,1,3,4}`, and rows `(a,a,-2a)`, `a in A`.  The
original 44 pieces are the triangles
`((0,x),(1,x+a),(2,x+2a))`.  Every union of at most three contains no other
simple cycle: two triangles have at most one common vertex, and three with a
Berge cycle would create a nonoriginal triangle, ruled out by the
3-term-progression-free set `A`.  Thus no replacement of at most three
pieces by at most the same number changes the partition.  The successor
exchange produces **four Hamilton cycles**; each touches 22 of the 44 old
triangles.  The verifier exhausts all 14,234 subfamilies of at most three.
This is a real escape from this local trap, but it depends essentially on
the cyclic matching factorization in (15).

### A tested failure of arbitrary-group whole-matching permutations

One might hope that the preceding bound survives if `Z_m` is replaced by an
arbitrary finite group and one is allowed to permute **all** the layer
matchings, not just one layer.  This is false, even with three layers, full
freedom in choosing the permutations, and an underlying graph that has an
optimal Hamilton decomposition.

First observe the general group calculation.  Let `K` be a group of order
`m`, and use vertices `(j,x)` with `j` modulo `ell>=3` and `x in K`.  A
factor with offsets `(a_0,...,a_{ell-1})` has matching edges
`(j,x)((j+1) mod ell,x a_j)`.  After one trip through the layers, the group
coordinate is multiplied on the right by `h=a_0 ... a_{ell-1}`.  This factor
therefore has exactly `m/ord(h)` **simple** cycles, each of length
`ell*ord(h)`.  If every element of `K` has order at most `e`, then any
refactorization into `t` such factors, even after arbitrary independent
permutations of the entire matching sets in every layer, leaves at least
`tm/e` cycles.  This conclusion applies to components of the specified
whole-matching factors; it does not constrain arbitrary cycle exchanges that
split those matchings.

For an explicit infinite counterexample, fix `r>=1`, let
`K=F_2^{2r}` and `m=|K|=4^r`, and let the linear map `L` act on each
coordinate pair by

```text
              L(u,v) = (v,u+v).
```

Both `L` and `I+L`, namely `(u,v)->(u+v,u)`, are bijections.  For each
`a in K`, take the three offsets

\[
                (a,La,(I+L)a).                              \tag{16a}
\]

Their sum is zero, so each of the `m` factors is the disjoint union of `m`
triangles.  Every layer's `m` offsets are all distinct, so these `m²`
triangles partition `K_{m,m,m}`.  All nonzero group elements have order 2.
Consequently **every** independent permutation of the original whole
matchings at **all three** layers yields `m` factors whose components are
triangles or 6-cycles, and at least

\[
                    m^2/2 = n^2/18                          \tag{16b}
\]

cycles, where `n=3m`.  Equality is attained by replacing the first-layer
offset `a` in every factor by `a+q`, for any fixed nonzero `q in K`: each
factor then has monodromy `q` and exactly `m/2` 6-cycles.  Thus even repeated
arbitrary whole-layer permutations cannot give `O(n)` pieces as long as the
original translation matchings remain indivisible and the final partition is
the component partition of these factors.

There is nevertheless an explicit optimal **global escape**.  Relabel each
fiber by `Z_m` using the standard binary-coordinate encoding of `K`, and
replace the binary matchings by cyclic matchings.  For `i=0,...,m-1`, define

\[
 \sigma(i)=\begin{cases}i\mathbin{\mathrm{xor}}1&i<m/2,\\i&i\ge m/2,\end{cases}
 \quad
 \rho(i)=\begin{cases}2i&i<m/2,\\2(i-m/2)+1&i\ge m/2.\end{cases}  \tag{16c}
\]

Here `xor 1` toggles the least significant bit.  Since `m/2` is even,
`i`, `sigma(i)`, and `rho(i)` each run through all residues.  The integer
sum `i+sigma(i)+rho(i)` is odd for every `i`, so it is relatively prime to
`m=4^r`.  The `m` cyclic factors with those three offsets are therefore
`m` edge-disjoint Hamilton cycles that partition `K_{m,m,m}`.  Because the
graph has `3m²` edges and a simple cycle has at most `3m` edges,

\[
               \tau(K_{m,m,m})=m=n/3.                        \tag{16d}
\]

The new matching `x -> x+1 mod m`, for example, is not a whole old binary
translation: its binary difference is 1 at `x=0` and 3 at `x=1`.  Thus this
escape genuinely rearranges edges *inside* old matchings rather than merely
permuting them.  It demonstrates a further limitation of (16), not a
counterexample to Erdős 184 or to unrestricted global switching.  The
verifier exhausts all 576 normalized whole-matching refactorings for `m=4`
and materializes the old, best restricted, and new optimal partitions for
`m=4,16,64,256`.

## 6. Cyclic orbit pairing, a sharp circulant bound, and a failed optimum claim

### Two orbits: elementary pairing

Let `U,W` be two `Z_m`-orbits, and let their edges be a union of distinct
translation matchings `M_a={(x,x+a):x in Z_m}`, `a in S`.  If `|S|` is even,
sort it circularly and pair adjacent offsets in each of the two alternating
ways.  For a pair at cyclic gap `g`, `M_a union M_b` consists of
`gcd(m,g)` simple cycles.  The two alternating gap sums total `m`, so one
pairing uses at most `floor(m/2)` cycles.  If `|S|` is odd, leave one whole
matching as `m` singleton edges and apply the same rule to the rest.
For even degree this gives the sharp `n/4` bound on the `n=2m` vertices;
`K_{m,m}` with even `m` attains it by the edge-count lower bound.

A tempting stronger claim, that one of the two adjacent pairings is always
**optimal**, is false.  At `m=10`, `S={0,1,3,8}`, the two adjacent costs are
6 and 4, while the nonadjacent pairs `{0,3},{1,8}` each form a Hamilton
cycle.  The edge-count lower bound proves the actual optimum is 2.  The
verifier checks these cycle edges exactly.

### Even circulants

The following additional restricted theorem uses one standard external
input, **not** the Erdős–Gallai conjecture:

> (Bermond–Favaron–Mahéo) Every connected 4-regular Cayley graph on a
> finite abelian group has a Hamilton decomposition into two cycles.

This precise statement is at
`/corpus/src/1801.07638/1801.07638.tex:165-169`; the source at
`/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:32-41`
also identifies it as the proved 4-regular case, not the conjectural general
abelian case.  The finite checker independently constructs all required
small two-Hamilton factorizations.

**Theorem.** Every even-degree simple circulant graph on `m` vertices has a
cycle partition of size at most `floor((m-1)/2)`.  Any simple circulant graph
has `tau<=m-1` for `m>=2`.

**Proof.** Write the even connection set as `S=-S`, without 0 or the
order-2 element.  Sort the `2d` residues around the circle.  Each of the two
alternating adjacent perfect matchings of `S` is invariant under negation.
For a negation-fixed pair `{a,-a}`, its direction gives `gcd(m,a)` cycles.
For a nonfixed pair `{a,b}` and its negative, the two directions give
`g=gcd(m,a,b)` connected 4-regular cyclic Cayley components.  The cited
theorem gives two Hamilton cycles per component.  Thus the total cost is

\[
       \sum_{\{a,b\}\text{ in matching}}\gcd(m,a,b).        \tag{17}
\]

Each summand is at most the positive circular gap between the adjacent
residues.  The two matchings' gap sums total `m`, giving cost at most
`m/2`.  If both gap sums equal `m/2`, take the matching containing the gap
across 0, from `-a` to `a` for the least positive `a in S`.  Its fixed-pair
cost is at most `a`, strictly below its gap `2a`; hence its total cost is
strictly below `m/2`.  The same strict bound holds if a gap sum is already
below `m/2`.  This proves `floor((m-1)/2)`.  For an odd-degree circulant,
`m` is even; remove the single involution matching, which costs `m/2`
singletons, and apply the even case. ∎

This is a theorem for cyclic Cayley graphs, including disconnected ones; it
does not assert the open general Hamilton-decomposition conjecture for
abelian Cayley graphs.

### Sparse quotient of a free cyclic action

Suppose a simple graph has a free cyclic automorphism group of order `m`,
with `q` vertex orbits, so `n=qm`.  Let `Q` be the simple support graph on
the orbits: two labels are adjacent iff there is an edge between those
orbits.  Apply the preceding circulant theorem inside each orbit and the
bipartite pairing between each adjacent orbit pair.  At most one involution
matching inside each orbit and one translation matching per edge of `Q`
remain.  Thus

\[
 \tau(G)\le qm+\tfrac32 m|E(Q)|.                            \tag{18}
\]

If `G` is even, the remaining singleton-edge graph is even and simple, hence
can itself be partitioned into at most one third as many cycles.  This gives

\[
 \tau(G)\le \tfrac23 qm+\tfrac56 m|E(Q)|.                   \tag{19}
\]

If there are no intra-orbit edges, the `qm` term can be omitted in the even
case.  In particular, bounded average degree of `Q` gives a uniform linear
bound even when the number of orbits grows.  The case of arbitrary `G` is
not covered: the trivial cyclic action has `m=1` and can have a dense
quotient, and no theorem is proved that produces a sparse quotient from a
Pyber cover or an arbitrary fractional solution.

## 7. Verification and remaining gap

Run

```text
python3 Submission/GlobalExchange184Verify.py
```

The standard-library verifier exhausts 27,161 supports on all four connected
4-regular graphs of order at most seven using exact rational feasibility.  It
materializes the `K_{2m,2m,2m}` cycles for `m=1,...,12,16,21,30`, including
actual edge-by-edge Hamilton partitions and the determinant/binary-span and
integer-discrepancy certificates.  It verifies the finite Petersen gadget,
the four-cycle ring support for both parities of `k`, and actual ring-overlay
partitions through `(k,p)=(3,31)`.  It checks 3,566 successor exchanges,
exhausts the 14,234 at-most-three-triangle subfamilies of the 11-prime
frozen example, and exhausts all 576 normalized whole-matching binary-group
refactorings for `m=4`.  It also materializes the quadratic binary trap and
the optimal cyclic escape for `m=4,16,64,256`, tests 1,013 cyclic bipartite
offset sets, and checks 114 complete circulant decompositions through order
12 plus the sorted-gap accounting for 4,072 symmetric sets through order 22.
The circulant finite checker searches actual two-Hamilton cycles; it is
**not** a proof of the external all-orders Cayley theorem.  The infinite
statements are proved in this note, except for that explicitly cited theorem
and the previously proved Petersen ring value.

Additionally,

```text
lake env lean Submission/GlobalExchange184.lean
```

kernel-checks the four-label integer and binary obstructions, the exact
weighted discrepancy lemma, and the concrete six-vertex octahedral cycle,
coverage, partition, half-exchange, and no-span certificates.  This Lean
file encodes the finite cycle edges as ordered pairs and does not import
`Spec.lean`; its printed axioms are only the usual `propext`,
`Classical.choice`, and `Quot.sound`.  It does **not** formalize the infinite
lift or settle the conjecture.

A separate finite Lean certificate checks the binary whole-matching trap:

```text
lake env lean Submission/BinaryLayerExchange184.lean
```

For `m=4`, it proves that the 16 original triangles partition the 48-edge
graph, checks the actual simple-cycle factorization for **all 64** triples
of binary offsets, proves the 8-cycle lower bound for any four such factors,
and verifies an 8-hexagon partition after a whole-matching permutation.  It
also checks a 4-Hamilton-cycle partition and proves, by the edge budget, that
even an overlapping cycle/edge cover needs at least four pieces.  The file
uses only `Mathlib`, has no `sorry` or new axioms, and does **not** formalize
the all-`r` construction or the conjecture.

The remaining universal task is to transform an arbitrary `O(n)` Pyber
cover or fractional equality solution into an edge partition with `O(n)`
cycles and singletons.  The cyclic rule does this only under its matching
hypotheses.  The quadratic discrepancy construction proves that keeping a
prescribed optimal LP support, even allowing arbitrary signed integer
coefficients, and then fixing only `O(n)` edges cannot be a universal proof.
No superlinear lower bound for `tau` and no general global exchange or
integrality inequality are established here.

`Submission/Spec.lean` has SHA-256
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`,
unchanged from before this work.
