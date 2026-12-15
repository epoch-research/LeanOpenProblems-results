# Fractional Hamilton partitions and unrestricted rounding on Heisenberg graphs

## Status and scope

For every odd prime `p`, every simple undirected Cayley graph on the
three-dimensional Heisenberg group `H_p` has an **exact fractional partition
into Hamilton cycles of its connected components**. All those cycles have
original-degree mass strictly greater than 1, so

\[
 \boxed{p_1(G)=0.}                                              \tag{1}
\]

This is a signed-dual cancellation statement for *arbitrarily weak or large*
negative entries; it does not assume edge transitivity or an integral
Hamilton decomposition of the whole Cayley graph.

In addition, the generator classes can be globally regrouped, independently
of the fractional support, to give an actual edge-disjoint packing with

\[
 \boxed{p^{\rm int}_{1/2}(G)\le |V(G)|=p^3.}                  \tag{2}
\]

If the number `m` of antipodal generator classes is at most `p`, the same
construction covers every edge by `1/2`-heavy cycles. If `m>p^2`, it covers
all but at most `p^3` edges by Hamilton cycles, each of original mass greater
than 1. The `1/2` and remainder constant 1 are uniform in `p` and the
connection set. Equation (2) is a genuine unrestricted rounding construction
in this nonabelian family, not a selection from a fixed fractional support.

These results **do not answer the universal small-threshold question** for
arbitrary even graphs, nor do they give general `O(n)`-additive rounding.
The unrestricted quadratic `c>=1` counterexamples and the cut-localized
weak-negative reduction are in `HeavyResolution184Research.md`; additional
elementary-abelian and overlapping-cell results are in
`HeavyResolution184ResearchExtensions.md`. No priority claim is made.
`Submission/Spec.lean` is not changed.

## 1. Conventions and inputs

Write
\[
 H_p=\mathbb F_p^3,\qquad
 (x,y,z)(u,v,w)=(x+u,y+v,z+w+xv).
\]
Its center is `Z={(0,0,z)}`, and every nonidentity element has order `p`.
For `a,b in H_p`, use the commutator `aba^{-1}b^{-1}`. The graph has right
Cayley edges `{g,gs}` for an inverse-closed set `S` not containing the
identity. Choose one representative from each inverse pair; its **class**
consists of the `p^3` edges `{g,gs}`. For odd `p`, distinct antipodal
classes have disjoint edge sets. Left multiplication permutes every class
transitively. Write `m` for the number of classes; the original graph degree
is `D=2m` at every vertex. An edgeless graph is vacuous.

The proof uses the following already-proved inputs, with no hypothesis that
*all* Heisenberg Cayley graphs have Hamilton decompositions.

* **Elementary-abelian fractional theorem.** Every Cayley graph on
  `F_p^d`, `p` odd, has an exact fractional Hamilton partition in each
  nontrivial component. The proof by generator deletion and fractional
  Cartesian-product switches is in `HeavyResolution184Research.md`, §5.
* **Noncommuting-pair lemma.** If `a,b in H_p` do not commute, the Cayley
  graph on the two classes `a,b` has an integral decomposition into two
  Hamilton cycles of `H_p`. `Nonabelian184Research.md`, Lemma 1, proves
  this by two nonzero-voltage torus factors for `p>=5` and lists a direct
  27-vertex certificate for `p=3`. For `p>=5` its two Hamilton cycles are
  explicitly the full lifts of Hamilton cycles in the quotient by `Z`.
* **Order-`p^2` Hamilton decomposition.** Every connected vertex-transitive
  graph of prime-square order has a Hamilton decomposition; it applies to
  the connected odd-order Cayley graphs on `F_p^2` below. This theorem is
  quoted, with citation, in `/corpus/src/1408.5211/1408.5211.tex:52-53`.
* **Four-regular abelian theorem.** Every connected 4-regular Cayley graph
  on a finite abelian group has a Hamilton decomposition. A precise
  statement of the Bermond--Favaron--Mahéo theorem is in
  `/corpus/src/1801.07638/1801.07638.tex:165-169`. We need only the
  circulant special case.

The last two theorems are used for the *integral* result (2), not the
fractional theorem (1).

Two elementary group facts will be used repeatedly. If `a,b` do not commute,
their images in `H_p/Z` are linearly independent and `[a,b]` generates
`Z`; hence they generate all of `H_p`. Thus every proper subgroup is abelian
of exponent `p`, of order 1, `p`, or `p^2`. An order-`p^2` subgroup contains
`Z`: otherwise its quotient image would have dimension 2 and contain a
noncommuting pair. Such a subgroup is the full inverse image of a line in
`H_p/Z`, and so is normal. If `b` lies outside it, `b` fails to commute
with every noncentral element of it.

For a connected graph on all of `H_p`, an exact fractional Hamilton
partition has total coefficient `m`: there are `m p^3` edges, and each
Hamilton cycle has `p^3` edges. We shall specify a
probability distribution on Hamilton cycles by giving its per-edge inclusion
probability on each generator class. Averaging any distribution over all
left translations makes this probability constant within every class.

## 2. A central-rich Hamilton distribution

Let `a,b` not commute and let `z` be a nonidentity central element. There is
a probability distribution `R(a,b,z)` on actual Hamilton cycles using only
these three classes, with inclusion probabilities
\[
 \ell_a=\ell_b=\frac{1}{2p},\qquad
 \ell_z=\frac{p-1}{p}.                                         \tag{3}
\]

**Proof.** The quotient by `Z` is `C_p square C_p` on the classes `a,b`.
Choose a quotient Hamilton cycle: for example list
`(j-i,j)` for `j=0,...,p-1` and then `i=0,...,p-1`. Its successive edges
are in the quotient `a` or `b` class, including the wraparound edge. Over
each quotient vertex, traverse the entire central `z`-fiber by a path of
`p-1` edges, then take the next quotient edge. Such a fiber path can have
endpoint displacement either `+z` or `-z`, in additive notation for the
center. The voltage of the quotient walk is some multiple of `z`. With
`p^2` signs, the possible total displacements include
`p^2-2k`, `0<=k<=p-1`, which cover all residues mod `p`. Choose signs that
cancel the voltage. The resulting closed walk visits every central fiber
once and every vertex in it once, hence is a simple Hamilton cycle. It uses
`p^2(p-1)` central edges and `p^2` quotient edges.

The automorphism interchanging `a,b` inverts their commutator and therefore
sends `z` to `z^{-1}`. Average the cycle with its image under this
automorphism, then average both over all left translations. The two
noncentral classes now have equal expected counts, whose sum is `p^2`;
the central count is `p^2(p-1)`. Since each class has `p^3` edges, (3)
follows. The construction works at `p=3` as well as at larger primes. ∎

Let `\widehat R(a,b,z)=p R(a,b,z)/(p-1)`. Its loads are
\[
 \ell_z=1,\qquad \ell_a=\ell_b=q_0:=\frac1{2(p-1)}.           \tag{4}
\]
Unlike `R`, this is a nonnegative fractional **multiset** whose total
coefficient need not be 1.

## 3. A low-transverse distribution over an index-`p` subgroup

Let `U` be an order-`p^2` subgroup, let `b notin U`, and let
`g_1,...,g_t in U` represent distinct inverse classes that generate `U`.
There is a probability distribution `L` on Hamilton cycles of the graph
with these `t+1` classes whose edge inclusion probabilities are
\[
 v=\frac1{p^2}\quad\text{on class }b,\qquad
 h=\frac{1-v}{t}\quad\text{on every class }g_i.                \tag{5}
\]

**Proof.** By the elementary-abelian fractional theorem, the Cayley graph
on `U` has an exact fractional Hamilton partition of total coefficient `t`.
Sample a local Hamilton cycle with its coefficient divided by `t`, then
sample one of its `p^2` edges uniformly. Orient that selected edge as
`u_0 -> u_0 g`, where `g` is the positive representative of its class.
Let `P` be the complementary Hamilton path, also oriented from `u_0` to
`u_0g`.

Use the `p` layers `U b^j`, `0<=j<p`. Put
\[
 g_j=b^j g b^{-j},\qquad x_{j+1}=x_j g_j,                    \tag{6}
\]
where `x_0` is uniform in `U`. In layer `U b^j`, take a left translate of
the conjugate `b^j P b^{-j}` so that its path begins at `x_j b^j` and
ends at `x_j g_j b^j`. Join it to the next layer by the `b` edge. The
right labels of all path edges are the original local generator labels.
Since `H_p` has nilpotency class 2 and exponent `p`,
\[
 \prod_{j=0}^{p-1}g_j
 =g^p[b,g]^{p(p-1)/2}=1.                                      \tag{7}
\]
The last `b` edge therefore returns to the first path. Each layer path
covers all `p^2` vertices of its layer, so this is a simple Hamilton cycle.

Each local generator class contains `p^2` edges. The exact local partition
therefore gives expected `p^2/t` edges of any class in the sampled local
cycle, and the selected edge has each class with probability `1/t`. Thus
each layer path has expected `(p^2-1)/t` edges of that class. Conditional on
the sampled cycle and edge, `x_j` is uniform in `U`, so every particular
edge of that class in every layer has inclusion probability `h` from (5).
The construction uses one `b` edge per layer, also uniformly within that
layer, giving `v=1/p^2`. ∎

## 4. Essential generator: index-`p` case

Suppose a connection set generates `H_p`, and deleting a class `b` leaves
an order-`p^2` subgroup `U`. Split the remaining `t` classes into
`r>=1` noncentral classes `a_1,...,a_r` and `s` central classes
`z_1,...,z_s`, so `t=r+s`. The pair `a_i,b` is noncommuting for each `i`.
Let `P_i` be the exact two-Hamilton-cycle partition of these two classes.
Let `L` be (5), and set
\[
 Q=\frac{s}{2(p-1)},\quad
 \lambda=\frac{r-1}{rh-v},\quad
 A=1-\lambda h,\quad d=A\Bigl(1-\frac Qr\Bigr).              \tag{8}
\]
The following multiset is an exact fractional Hamilton partition of all
`t+1` classes:
\[
 \boxed{\quad
 \lambda L
 +A\sum_{j=1}^s\frac1r\sum_{i=1}^r\widehat R(a_i,b,z_j)
 +d\sum_{i=1}^r P_i.\quad}                                    \tag{9}
\]

Indeed `s<=(p-1)/2`, so `Q<=1/4`. Also
`t<=(p^2-1)/2`, and therefore `h=(p^2-1)/(p^2t)>=2v`. Thus
`rh-v>0`, `lambda>=0`, and
\[
 A=\frac{h-v}{rh-v}\ge0,\qquad d\ge0.                         \tag{10}
\]
This includes `r=1`, when `lambda=0`. A central class has load
`lambda h+A=1`. A noncentral class has load
`lambda h+A Q/r+d=1`. The `b`-class has load
\[
 \lambda v+A Q+rd=\lambda v+rA=1,                              \tag{11}
\]
where the last identity is the definition of `lambda`. Each constituent
is supported on actual Hamilton cycles, so (9) is a genuine exact partition.

## 5. Essential generator: cyclic subgroup case

Suppose instead that deleting `b` leaves a noncentral cyclic subgroup
`U=<a>` of order `p`. Let its `r` distinct inverse classes be
`a_1,...,a_r`. Each pair `a_i,b` is noncommuting. If `r=1`, its two-cycle
Hamilton partition already solves the problem. Assume `r>=2`; then `p>=5`
and `r<=(p-1)/2`.

### 5.1 A low-`b` distribution

There is a probability distribution `L` on actual Hamilton cycles with
\[
 v=\frac1p\quad\text{on }b,\qquad
 h=\frac{1-v}{r}\quad\text{on each }a_i.                       \tag{12}
\]

To construct it, fix an ordered pair of distinct classes `a_i,a_j`. An
automorphism sends the standard pair `X=(1,0,0),Y=(0,1,0)` to `a_i,b`.
After choosing the undirected orientation of `a_j`, its preimage is `X^u`,
where `u` is the odd member of `{s,p-s}` for some `s not=0,+/-1`.
Consequently `3<=u<=p-2`.

Start a length-`p` closed walk on the `X` coordinate with the steps
\[
 \bigl(u,\underbrace{1,\ldots,1}_{p-u},
       \underbrace{1,-1,\ldots,1,-1}_{(u-1)/2\ \text{backtracks}}\bigr).
                                                                    \tag{13}
\]
All sums below are in `F_p`, and division by 2 is legitimate. The sum of
the coordinates *after* these steps is
`-(u-1)^2/2`: the first part visits `u,u+1,...,p`, and every backtrack
contributes `1`. Replace the first backtrack, which starts at 0, by either
`(u,-u)` or `(-u,u)`. The two possible new sums differ by `2u not=0`, so
one is nonzero. The walk is still closed, and now has exactly three
`+/-u` steps and `p-3` unit steps.

Repeat this walk `p` times. For each step from coordinate `x` to `x+delta`,
traverse the full `p`-vertex `X`-fiber by `p-1` steps of `-delta`, then take
one positive `Y` edge. In the coordinates of `H_p`, right multiplication by
`Y` maps `(x,y,z)` to `(x,y+1,z+x)`. The nonzero sum of the exit coordinates
in one period makes the central coordinate advance by a nonzero amount every
`p` fibers. Thus the successive `(y,z)` fiber labels are all distinct over
`p` periods; the walk visits every vertex once and closes. It is a simple
Hamilton cycle with exactly `p^2` `Y` edges, and all other edges in the two
chosen `X` classes.

Transport this cycle by the automorphism for every ordered pair `(i,j)`,
average the two orders of each unordered pair, and average over all left
translations. Both orders together use the same number of edges of the two
chosen classes, so the full average has equal inclusion probability on all
`r` inner classes. There are `p^2` `b` edges and `p^3-p^2` inner edges in
each cycle, yielding (12).

### 5.2 Exact load balance

Let `P_i` be the two-Hamilton-cycle partition on `a_i,b`, and define
\[
 \lambda=\frac{r-1}{1-2v},\qquad d=1-\lambda h.              \tag{14}
\]
Since `r<=(p-1)/2`, one has `h>=v`, hence `lambda,d>=0`. Then
\[
 \boxed{\quad \lambda L+d\sum_{i=1}^rP_i\quad}                  \tag{15}
\]
has load `lambda h+d=1` on each inner class and
`lambda v+rd=1` on the `b` class. It is an exact fractional Hamilton
partition.

## 6. Proof of the fractional theorem

Consider first a connection set generating all of `H_p`, and induct on the
number `m` of classes. A connected two-class graph is a noncommuting pair
and has an integral Hamilton partition by the pair lemma. If deleting every
one of the `m` classes leaves the graph connected, apply induction to each
deletion graph and sum its exact partition with coefficient `1/(m-1)`.
Each class occurs in exactly `m-1` deletion graphs, so every edge gets load
1. All cycles remain Hamiltonian in the original graph.

Otherwise choose an essential class `b`. The remaining classes generate a
proper subgroup, which must have order `p` or `p^2` and must contain a
noncentral element. Sections 4 and 5 give an exact fractional Hamilton
partition directly, without assuming any Hamilton decomposition of the
whole graph. This finishes the connected induction.

For a disconnected graph, the components are left cosets of the subgroup
generated by the connection set. It is either cyclic of order `p` or
elementary abelian of order `p^2`; the elementary-abelian theorem gives the
required fractional Hamilton partition componentwise. In every nontrivial
component of order `N`, the original degree `D` satisfies `D<=N-1`, because
the graph is simple. Hence every component Hamilton cycle has original
mass `N/D>1`. Combining the partitions proves (1).

Equivalently, for *any* signed edge vector satisfying `y(C)<=0` for all
original-1-heavy cycles, summing the Hamilton inequalities with the exact
partition coefficients gives `sum_e y_e<=0`. In particular this includes
the unrestricted signed dual with `y_e<=1` and no lower bound.

**Product corollary.** By the Cartesian-product fractional Hamilton lemma in
`HeavyResolution184Research.md`, §5.1, any finite Cartesian product of
nontrivial component graphs covered above, odd-prime elementary-abelian
Cayley graphs, and binary elementary-abelian Cayley graphs of degree at
least 2 again has an exact fractional Hamilton partition and `p_1=0`.
Equivalently this applies to the corresponding direct-product groups with
axis-supported generators. It does **not** cover arbitrary generators mixing
different factors, nor a binary degree-one factor.

## 7. A nonabelian triple switch for integral rounding

**Lemma.** Let `a,b` be noncommuting in `H_p` and let `z` be any nonidentity
central element. The graph on the three classes `a,b,z` decomposes into three
Hamilton cycles of `H_p`.

**Proof for `p>=5`.** Use the two Hamilton factors `P_1,P_2` in the
noncommuting-pair lemma that lift simple quotient Hamilton cycles. Write the
vertices of `P_1` in cyclic order `v_0,...,v_{p^3-1}`. Going `p^2` steps
round the quotient returns to the same quotient vertex and moves by a fixed
nonidentity central voltage `q`. Since the voltage is central, this is true
from every starting point. The center has prime order, so `z=q^k` for some
`1<=k<p`. Consequently the `z` edges have the form
`{v_i,v_{i+k p^2}}`. The union of `P_1` and all `z` edges is exactly the
4-regular connected circulant
\[
 \operatorname{Cay}(\mathbb Z_{p^3},\{\pm1,\pm k p^2\}).
\]
By the four-regular abelian theorem it decomposes into two Hamilton cycles.
Together with `P_2` these partition all three classes.

**Proof for `p=3`.** The three cycles below give a finite certificate for
`a=X`, `b=Y`, `z=Z`; encode `(x,y,z)` by `9x+3y+z` and close each row:

```text
 0  9 10 11 20  2  8 26 17 13 22 21 12 14 23  5  3  4  7  6 24 15 16 25 18 19  1
 0 18 23 22  4  1  2 11 16  7 25 24 20 19 26 21  3 12 13  9 17  8  5 14 10 15  6
 0  2  5  4 13 14 15 17 16 12 11  9 18 20 22 24 26 25 23 21 19 10  1  7  8  6  3
```

Each row contains all 27 vertices and their 81 successive edges partition the
three classes. An automorphism sends `X,Y,Z` to `a,b,[a,b]`; for `p=3`,
`z` is `[a,b]` or its inverse, which is the same undirected class. ∎

For finite checks, the companion verifier also explicitly constructs the
circulant factors by adjacent-fiber switches and checks every edge. The
asymptotic proof above uses the cited four-regular theorem, not an unproved
assumption that those finite switches always work.

## 8. Uniform half-heavy integral refactorization

Let `h=(p-1)/2`, let `s<=h` be the number of central classes, and let
`r=m-s` be the number of noncentral classes. Color each noncentral class by
its projective direction in `H_p/Z`. A color lies in one order-`p^2`
subgroup and has at most `p h` classes. Each cyclic subgroup of order `p`
contains at most `h` classes. Two classes of different colors do not
commute, so the pair lemma covers both classes by two Hamilton cycles.

A maximum matching in the complete multipartite graph on the noncentral
classes leaves
\[
 u=\max\{r\bmod2,\ 2M-r\}                                    \tag{16}
\]
classes, all of one color, where `M` is the largest color size. This is the
elementary maximum-matching formula; equivalently greedily pair two largest
nonempty color classes. If a dominant color has to leave `u>=2` and has
members in two distinct cyclic subgroups, one can choose the `u` leftovers
to include one from each: reserve those two, select the other `u-2`
leftovers arbitrarily, and pair the rest with all classes outside the color.

### 8.1. At most `p` classes

When `m<=p`, partition each generator class into its cycles of length `p`.
Each has original mass `p/(2m)>=1/2`, so no edge is left.

### 8.2. Between `p` and `p^2` classes

Assume `p<m<=p^2`. First match noncentral classes as above, and handle all
central classes simultaneously.

* If `u>=1` and `s>=1`, group the `u` leftover noncentral classes and all
  central classes together. They lie in one order-`p^2` subgroup and span
  it because one member is noncentral and another is central.
* If `u>=2` and `s=0`, then `r=m>p` and the leftover color is dominant.
  Its size is `M>r/2>h`, so it cannot lie in a single cyclic subgroup.
  Choose the leftovers to span the order-`p^2` subgroup, as above.
* If `u=1` and `s=0`, leave that one class uncovered; it has exactly `p^3`
  edges.
* If `u=0` and `s=0`, all classes are paired. If `u=0` and `s=1`, break one
  noncommuting pair and combine it with the central class using the triple
  lemma. If `u=0` and `s>=2`, break one noncommuting pair `a,b`, split the
  central classes into two nonempty parts, and group `a` with one part and
  `b` with the other. Each group spans its own order-`p^2` subgroup. A pair
  is available because `m>p` while `s<=h`.

For every group that spans an order-`p^2` subgroup, the order-`p^2`
Hamilton-decomposition theorem partitions its classes into Hamilton cycles
in each of its `p` cosets. These cycles have length `p^2` and original mass
`p^2/(2m)>=1/2`. Matched noncommuting pairs and the triple use Hamilton
cycles on all `p^3` vertices, which have original mass greater than 1.
Different groups partition the **generator classes**, hence their cycles
are edge-disjoint even though they can overlap at every vertex. At most one
class, with `p^3` edges, is left.

### 8.3. More than `p^2` classes

If `m>p^2`, then
\[
 r=m-s>p^2-h>p(p-1)\ge2M.                                  \tag{17}
\]
Thus a maximum noncommuting matching leaves at most one noncentral class.
It has at least `s` pairs, since `r>2h>=2s`. Assign each central class to a
distinct matched pair and apply the triple lemma; apply the pair lemma to
all other pairs. Every resulting cycle is Hamiltonian and has original mass
`p^3/(2m)>1`; at most one class of `p^3` edges is uncovered. This proves
(2) and the stronger dense-regime assertion.

This is a complete refactorization of the whole generator set. It need not
use any of the cycles in (9) or (15), and it makes no fixed-support claim.
The bound does not assert that its exceptional class is unavoidable.

## 9. Exact checks and remaining gap

From `/workspace/leanproject`, run

```text
python3 -B Submission/HeavyResolution184ResearchHeisenbergVerify.py
python3 -B Submission/HeavyResolution184ResearchHeisenbergIntegralVerify.py
sha256sum Submission/Spec.lean
```

The fractional verifier enumerates all translated actual cycles and checks
rational loads for central-rich distributions at `p=3,5,7`; both essential
subgroup cases; `r=1` with all central classes; disconnected order-`p` and
order-`p^2` components; and the connected deletion average. It tests every
odd walk representative at `p=5,7,11,13,17,19`. The largest displayed
index-`p` example checks 14,406 literal Hamilton cycles with uniform inner
load `16/49` and transverse load `1/49`.

The integral verifier checks the triple switch, including the static `p=3`
certificate and actual switched circulants for `p=5,7`. It exhausts **all
8,192** simple Cayley graphs on `H_3`, checking original-degree half-heavy
weights, actual edge-disjoint cycles and at most 27 uncovered edges. It also
checks explicit `p=5` small, medium, dense, dominant-line, and two-central
examples. The finite tests use no optimizer at runtime, and they do not
replace the proofs or the two cited Hamilton-decomposition inputs.

The universal question remains: no proof here bounds `p_c(G)` by `O(n)`
for an arbitrary even graph at any fixed sufficiently small `c>0`, and no
unrestricted superlinear fractional deficit is exhibited for such a `c`.
The dense negative-saturated cut volume of the companion's signed-dual
inequality remains uncharged. The examples and theorems in this file do not
supply a universal `O(n)` integral rounding theorem.
