# Fractional Hamilton closure under complete-fiber switches

## Main result and limitations

Let `H` be a simple graph of order `N>=3` with an exact fractional partition
into Hamilton cycles. Let `J` be a simple circulant on `q>=2` vertices,
with no involution generator when `q` is even. If `q` is even, assume also
that `N` is even; if `q` is odd, `N` is arbitrary. Then the lexicographic
product `H[J]` has an exact fractional Hamilton partition. Consequently
\[
 \boxed{p_1(H[J])=0.}                                           \tag{1}
\]
If `H` has an **integral** Hamilton decomposition, the construction instead
gives an integral Hamilton decomposition of `H[J]`.

This is a global switching theorem for complete bipartite interfaces. It
requires neither a Cayley structure nor an integral Hamilton decomposition
of `H`. Its proof handles arbitrarily signed dual weights because the final
fractional edge loads are exactly 1. The `q`-parity and involution
hypotheses are used by the construction; no assertion is made that they are
necessary for every product.

There are two further fiber criteria, with **no parity condition**. If `J`
is any graph with an exact fractional Hamilton partition and `d_J<=d_H`,
then `H[J]` has an exact fractional Hamilton partition. Alternatively, if
`J` has an integral Hamilton decomposition, the same conclusion holds with
**no degree comparison**. An involution edge in an even-order fiber is
allowed in either criterion. The first criterion applies even when the fiber
is neither circulant, vertex-transitive, nor integrally decomposable; the
second permits the fiber degree to be much larger than the base degree. If
both factors have integral Hamilton decompositions, an integral Hamilton
decomposition of the product is a classical theorem, not a new claim here.

One consequence is `p_1=0` for every conjugacy-invariant simple Cayley graph
on every odd-prime extraspecial Heisenberg group `H_{p,d}`, **without a
bound on `d`**. The graph may be disconnected; cycles span its connected
components. If the quotient Cayley graph has an integral Hamilton
decomposition in each component, the same holds in the Heisenberg graph.
The hypothesis of conjugacy-invariance is essential to this particular
complete-fiber argument; the note does not establish this theorem for
arbitrary connection sets in higher dimensions.

The universal small-`c` fractional problem and universal `O(n)` integral
rounding remain open here. See `HeavyResolution184Research.md` for the
signed-dual cut reduction and explicit unrestricted quadratic counterexamples
at `c>=1`, and `HeavyResolution184ResearchHeisenberg.md` for the stronger
arbitrary-connection-set result in dimension one. No literature-priority
claim is made. `Submission/Spec.lean` was not altered.

## 1. Setup and input

`H[J]` has vertex set `V(H) x Z_q`: all `q^2` edges join the fibers of each
edge of `H`, and each fiber induces a copy of `J`. Write
\[
 J=\operatorname{Cay}(\mathbb Z_q,\{\pm k:k\in K\}),
 \qquad |K|=s,
\]
where the indicated antipodal pairs are distinct, nonzero, and, for even
`q`, avoid `k=q/2`. Thus `J` has degree `2s`, and `s<q`.
The empty circulant is allowed; when `q=2` it is the only allowed one.

An exact fractional Hamilton partition has coefficients `x_C>=0` on actual
simple Hamilton cycles with `sum_{C contains e}x_C=1` for every edge. It
forces `H` to be `d`-regular, with
\[
 T:=\sum_Cx_C=\frac d2\ge1.                                    \tag{2}
\]
Indeed each Hamilton cycle uses two edges at each vertex. No edge
transitivity is assumed.

We use the established Bermond--Favaron--Mahéo theorem: every connected
4-regular Cayley graph on a finite abelian group has a Hamilton
factorization. It is stated in
`/corpus/src/1801.07638/1801.07638.tex:165-169`. Only a connected
4-regular circulant is needed below.

For the two further criteria in §§4.2--4.3 we also use the classical
Baranyai--Szász lexicographic Hamilton-factorization theorem: if simple
`G` and `J` have integral Hamilton decompositions, then `G[J]` does too.
In addition, `C_N[I_q]` has a Hamilton factorization for all `N>=3` and
`q>=1`. In particular, `C_N[C_q]` has one for all `N,q>=3`. These results
are quoted in `/corpus/src/1505.08121/1505.08121.tex:89-93`. We use them as
external inputs; the fractional time-sharing consequences proved below are
the statements needed here. In §§2--4.1, the explicit translation-property
construction supplies the factorizations instead, but it requires the
stated parity condition.

## 2. A complete-fiber Hamilton factorization

Fix an oriented Hamilton cycle `C=(v_0,...,v_{N-1})` of `H`. The subgraph
`B_C` contains all edges between fibers at consecutive vertices of `C` and
no internal fiber edges. It decomposes into `q` Hamilton cycles, each with
the following additional **translation property**: if it is written in
cyclic order `w_0,...,w_{Nq-1}`, then
\[
 w_{i+N}=(v,z+1)\quad\text{whenever }w_i=(v,z),               \tag{3}
\]
with cycle indices modulo `Nq` and fiber coordinates modulo `q`.

**Proof.** Choose integers `alpha_0,...,alpha_{N-1}` that are units modulo
`q` and sum to zero modulo `q`:

* for even `N`, use pairs `(1,-1)`;
* for odd `N`, the hypothesis makes `q` odd, so use `(1,1,-2)` followed
  by pairs `(1,-1)`.

Take `beta_0=1` and all other `beta_i=0`. For each color `j in Z_q`, on
interface `v_i v_{i+1}` use the perfect matching
\[
 (v_i,z)\longleftrightarrow
 (v_{i+1},z+\alpha_i j+\beta_i),\qquad z\in\mathbb Z_q.         \tag{4}
\]
For each interface, the `q` matchings over all colors partition its
`K_{q,q}`, since `alpha_i` is a unit. In any fixed color, one trip round
`C` adds
`sum_i(alpha_i j+beta_i)=1` to the fiber coordinate. It takes exactly `q`
trips to return, so this color is a single simple Hamilton cycle on the
`Nq` vertices, and (3) follows from the same calculation starting at any
vertex. The `q` colors partition `B_C`. ∎

## 3. Absorbing every internal circulant class

For one Hamilton cycle `P` from §2, label its vertices in cyclic order by
`Z_{Nq}`. By (3), for any step `k in K`, the internal edges
\[
 \{(v,z),(v,z+k)\}\quad(v\in V(H),\ z\in\mathbb Z_q)
\]
are exactly the `+/-kN` edges on this cyclic ordering. These edges and `P`
therefore form the connected 4-regular circulant
\[
 \operatorname{Cay}(\mathbb Z_{Nq},\{\pm1,\pm kN\}).            \tag{5}
\]
There are four distinct neighbors because `N>=3` and `2k not=0 mod q`.
The four-regular abelian theorem decomposes (5) into two Hamilton cycles.
This is valid even when `q` is composite and `k` is not a unit modulo `q`.

Since `s<q`, choose `s` distinct cycles of the §2 bundle and absorb one
internal class into each. Leave the other bundle cycles unchanged. The
result is a partition `A_C` of `B_C` **and all fiber edges of `J`** into
`q+s` actual Hamilton cycles. All replacements use disjoint edge sets.

In the integral case, let `C_1,...,C_t` be an integral Hamilton
partition of `H`. Use `A_{C_1}` and the unaugmented bundle `B_{C_i}` for
`i>=2`. Every cross edge is used once, and the internal fiber edges are
used once, so these are `qt+s` edge-disjoint Hamilton cycles covering all
of `H[J]`.

## 4. Exact fractional comparison

For the general fractional base, give the `q` Hamilton cycles in the
unaugmented bundle over `C` total pattern coefficient
\[
 x_C\left(1-\frac1T\right),
\]
and the `q+s` cycles in `A_C` pattern coefficient `x_C/T`. That is, **each**
cycle in the corresponding factorization receives the displayed
coefficient. Since `T>=1`, all coefficients are nonnegative. A cross edge
lying over base edge `e` receives load
\[
 \sum_{C\ni e}x_C\left(1-\frac1T+\frac1T\right)=1.
\]
An internal edge occurs once in every augmented pattern and never in an
unaugmented one, so its load is
\[
 \sum_C\frac{x_C}{T}=1.
\]
This proves the exact fractional Hamilton partition. A connected nonempty
`H[J]` is `(qd+2s)`-regular, and its `Nq`-vertex Hamilton cycles have
original mass
\[
 \frac{Nq}{qd+2s}>1,                                             \tag{6}
\]
since `d<=N-1` and `2s<=q-1`. Thus (1) follows. Summing the Hamilton-cycle
inequalities also yields `sum_e y_e<=0` for any signed `y` satisfying the
original-1-heavy cycle constraints, without any lower bound on `y`.

### 4.1. An example with no integral base decomposition

Take `H` to be the line graph of the Petersen graph. It is 4-regular on
15 vertices and has no Hamilton decomposition: the companion verifier
exhausts its 160 actual Hamilton cycles and checks that every two share an
edge. Nevertheless it has an exact fractional Hamilton partition. A
Hamilton cycle and its 120 translates under the `S_5` automorphisms give each
of the 30 edges exactly 60 occurrences, so coefficient `1/60` on every
translate gives load 1. The theorem, for example, gives
\[
 p_1(L(\mathrm{Petersen})[K_3])=0,
 \qquad n=45,\quad D=14,\quad W(C)=45/14.
\]
This is not derived from an integral Hamilton decomposition of the base.

For a second contrast, `H=K_4` has odd degree and no integral Hamilton
partition. Its three Hamilton cycles with coefficient `1/2` give the
fractional hypothesis; `K_4[K_3]=K_{12}` is handled exactly, despite odd
original degree. Odd degree is harmless for the fractional statement but
would prevent an integral cycle decomposition.

### 4.2. Arbitrary fractional-Hamilton fibers under degree domination

There is a different criterion which does not require a circulant fiber.
Let `H` and `J` have exact fractional Hamilton partitions, with orders
`N,q>=3` and degrees `d,f`, respectively. Suppose
\[
 f\le d.                                                       \tag{6a}
\]
Then `H[J]` has an exact fractional Hamilton partition; **no parity
hypothesis is needed**.

**Proof.** Let the base coefficients be `x_C`, with `T=sum x_C=d/2`, and
the fiber coefficients be `z_D`, with `R=sum z_D=f/2<=T`. For each pair
`(C,D)`, the Baranyai--Szász theorem gives a Hamilton factorization of
`C[D]`, comprising all cross edges over `C` **plus precisely the copies
of `D`** in the fibers; other edges of `J` are not used. Denote this pattern
by `A_{C,D}`. By the same classical result, the unaugmented graph `C[I_q]`
has a Hamilton factorization `B_C`. These two factorizations exist for all
`N,q>=3`, including odd `N` and even `q`; the explicit translation-property
construction of §§2--3 alone would not cover that parity case.

Give every cycle in `B_C` coefficient `x_C(1-R/T)`, and every cycle in
`A_{C,D}` coefficient `x_C z_D/T`. All coefficients are nonnegative. For
an edge over a base edge `e`, the cross load is
\[
 \sum_{C\ni e}x_C\left(1-R/T+\sum_Dz_D/T\right)=1.
\]
For a fiber edge corresponding to `f_0 in E(J)`, the load is
\[
 \sum_C\sum_{D\ni f_0}\frac{x_Cz_D}{T}
 =\sum_{D\ni f_0}z_D=1.
\]
Thus every edge has load 1. Each support cycle spans `Nq` vertices and has
original mass `Nq/(qd+f)>1` by simplicity.

If both decompositions are integral, `T,R` are integers with `R<=T`.
Assign each fiber Hamilton factor to a different base Hamilton factor, use
its corresponding augmented pattern, and use unaugmented patterns on the
other base factors. The base factors partition the cross edges, and the
fiber factors partition the internal edges, so this is an integral Hamilton
decomposition. ∎

For example, `K_4[K_4]=K_{16}` is covered by (6a), including the internal
involution class forbidden by the circulant-specific statement. The
verifier also checks an integral product whose two degree-4 factors are
non-vertex-transitive, and fractional products with the Petersen line graph
as *either* factor. The degree comparison is a sufficient condition for this
time-sharing argument, not a claimed necessary condition for fractional or
integral decomposability. The verifier checks odd-base/even-fiber cases
`C_3[C_4]` and `C_5[C_4]` by independently checking static Hamilton
factorizations edge by edge.

### 4.3. Integrally Hamilton-decomposable fibers of arbitrary degree

Suppose `H` has an exact fractional Hamilton partition, and an arbitrary
simple `q`-vertex graph `J`, `q>=3`, has an integral Hamilton decomposition.
Then `H[J]` has an exact fractional Hamilton partition, **regardless of
parity and regardless of the relative degrees**. The fiber may be
non-circulant and need not have any symmetry.

**Proof.** Write the coefficients of the base Hamilton cycles as `x_C`
and put `T=sum_C x_C=d_H/2>=1`. For each `C`, Baranyai--Szász gives an
integral Hamilton factorization `A_C` of the entire `C[J]`, and a Hamilton
factorization `B_C` of `C[I_q]`. Give every cycle in `A_C` coefficient
`x_C/T`, and every cycle in `B_C` coefficient `x_C(1-1/T)`. Each edge over
`e in E(H)` is covered once within each pattern associated with `C`, so
its total load is
\[
 \sum_{C\ni e}x_C\left(1/T+1-1/T\right)=1.
\]
Each internal edge occurs exactly once in every `A_C` and never in a
`B_C`, hence its load is `sum_C x_C/T=1`. All coefficients are nonnegative,
and every resulting Hamilton cycle is original-1-heavy as in (6). ∎

For example this applies to `K_4[K_5]`, where the base degree is 3 and the
fiber degree is 4, and the base has no integral Hamilton decomposition.
The verifier independently constructs and checks this case. More generally,
if both inputs have integral Hamilton decompositions, the corresponding
integral product result is precisely the classical Baranyai--Szász theorem;
we do not present it as new. Neither §4.2 nor §4.3 establishes lexicographic
closure for **all pairs** of fractional-Hamilton graphs when the fiber has
larger degree and no integral Hamilton decomposition.

## 5. Full-fiber nonabelian Cayley graphs

For an odd prime `p` and `d>=1`, define
\[
 H_{p,d}=\mathbb F_p^d\times\mathbb F_p^d\times\mathbb F_p,
 \quad (x,y,z)(u,v,w)=(x+u,y+v,z+w+x\cdot v).
\]
Its center has order `p`; the quotient is `Q=F_p^{2d}`. The commutator
form on `Q` is nondegenerate. Let `S` be inverse-closed, omit the identity,
and be conjugacy-invariant. A noncentral element with projection `a!=0`
has all `p` central translates as conjugates: the commutator with a varying
element takes every value in `F_p`. Hence `S` contains either the whole
central fiber over `a` or none of it.

Let `\bar S` be the nonzero projection of `S` and let `J` be the circulant
on the central `p` vertices supplied by the central classes of `S`. For
any two quotient vertices joined in `Cay(Q,\bar S)`, all `p^2` possible
edges occur between their fibers: the full central fiber of `S` offsets the
`x\cdot v` term arbitrarily. Edges over nonadjacent quotient vertices do
not occur, while central edges are precisely the same `J` in every fiber.
Thus, as a graph,
\[
 \operatorname{Cay}(H_{p,d},S)
 \cong \operatorname{Cay}(Q,\bar S)[J].                        \tag{7}
\]

If `\bar S` is nonempty, every quotient component is an odd-prime
elementary-abelian Cayley graph and has an exact fractional Hamilton
partition by `HeavyResolution184Research.md`, §5. Apply the theorem to each
component. If `\bar S` is empty, every nontrivial component is a circulant
on `p` vertices and each central generator class is itself a Hamilton
`p`-cycle. In either case all nontrivial components have exact fractional
Hamilton partitions and each component Hamilton cycle is original-1-heavy.
Therefore
\[
 \boxed{p_1(\operatorname{Cay}(H_{p,d},S))=0
 \quad\text{for every conjugacy-invariant }S.}                 \tag{8}
\]
If the quotient components are integrally Hamilton-decomposable, the
integral part of §3 gives an integral Hamilton decomposition of the full
components. Examples include quotients with independent generators (products
of odd cycles), and connected quotient components of order `p^2` by the
order-`p^2` theorem quoted in
`/corpus/src/1408.5211/1408.5211.tex:52-53`. The general elementary-abelian
Hamilton-decomposition conjecture is **not** assumed.

## 6. Transfer through arbitrary vertex overlap

Suppose a graph `G` has its edges partitioned into `E_0` and edge-disjoint
cells `F_i`, each satisfying the theorem above (or a nontrivial component
of (7)). Cells may share vertices without restriction. Let
\[
 \omega_i=\sum_{v\in V(F_i)}\frac1{d_G(v)},
\]
using the original degrees in `G`. Every support cycle in the exact cell
partition spans the cell, so it has original mass exactly `omega_i`. If
all `omega_i>=c`, their simultaneous fractional partitions give
\[
 p_c(G)\le|E_0|.                                                \tag{9}
\]
If every cell also has an integral Hamilton decomposition, the same bound
holds for `p_c^{int}`. No overlap count or degree-balance hypothesis is
needed. This is an application of the harmonic cell transfer in the main
note, not a deduction that an arbitrary graph has such a cell partition.

## 7. Verification and remaining gap

Run, from `/workspace/leanproject`,

```text
python3 -B Submission/HeavyResolution184ResearchLexicographicVerify.py
sha256sum Submission/Spec.lean
```

The verifier checks 294 actual 4-regular circulant switch factorizations,
including composite fiber orders and nonunit steps; it checks the full
Hamilton cycles and exact `Fraction` edge loads for even and odd base/fiber
orders, non-vertex-transitive bases, the Petersen-line-graph example, and
integer decompositions where claimed. The arbitrary-fiber criterion is
checked with two non-circulant factors, `K_4[K_4]` with its involution,
odd-base/even-fiber products, and the Petersen line graph in either factor.
The no-degree-comparison criterion is illustrated with `K_4[K_5]`; that
finite instance does not replace its classical-factorization-based proof.
The verifier also constructs actual
`H_{3,1}`, `H_{5,1}`, and both connected and disconnected `H_{3,2}` group
graphs and checks equality with the lexicographic graph, original degrees,
and each rational cycle load. No optimizer is invoked. These finite tests
are falsification aids, not proofs of the general assertions.

In particular, a failure to select integral cycles from one fractional
support is not a lower bound for unrestricted rounding. The results here
still neither prove `p_c(G)=O(n)` for all even graphs at any fixed small
`c>0` nor produce an unrestricted superlinear small-`c` deficit.
