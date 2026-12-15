# Long-cycle cones and global refactorization in Cartesian products

## Scope and conclusions

This note gives two **unrestricted global switches** that do not select cycles
from a prescribed fractional support. The first is an exact fractional
closure theorem in which neither factor need have a Hamilton cycle. The
second is an integral 1-heavy decomposition for a broad class of products
of arbitrary bounded-degree regular factors. All cycles are actual **simple**
cycles and all weights use the **original** host degrees. The results are
special-class theorems: they neither prove the universal small-`c` bound nor
construct a small-`c` superlinear fractional deficit. No claim of literature
priority is made. `Submission/Spec.lean` is unchanged.

For a `d`-regular simple graph `H`, `d>=2`, and `alpha>0`, write `P_alpha(H)`
for the existence of an **exact fractional edge partition** into simple
cycles of length at least `1+alpha d`. Isolated vertices, if desired, may be
deleted before applying this definition. The graph may be disconnected. The
main conclusions are:

1. For every `alpha>=1/2`, `P_alpha` is closed under Cartesian products of
   regular graphs of degree at least 2. Thus, if `H` and `K` satisfy this
   hypothesis, their product has `p_alpha=0`. No spanning-cycle assumption,
   edge transitivity, evenness, or lower bound on signed dual entries is used.
2. `P_1` is also closed under a Cartesian `K_2` factor. In particular, for
   **odd** cycle lengths the switch uses actual near-spanning prism cycles;
   demanding Hamilton cycles would be false even for `C_5 square K_2`.
3. Let `F_1,...,F_h` be regular graphs with `2<=d_i<=B`, and suppose each
   odd-degree factor has a perfect matching. For every fixed `B`, when `h`
   is sufficiently large their Cartesian product admits a 1-heavy integral
   packing leaving **zero** edges if its degree is even, and exactly `n/2`
   edges if its degree is odd. Section 3 gives explicit finite inequalities
   in place of the phrase sufficiently large. The construction repacks edge
   classes globally, with no reference to an LP support.
4. As a concrete shared-gadget example, take Cartesian powers of the
   non-Hamiltonian Petersen graph. Each vertex belongs to `h` edge-disjoint
   Petersen cells. For every fixed `c>0` all cell-contained cycles become
   `c`-light as `h` grows, so a cell-restricted support leaves every edge.
   Nevertheless the even powers have a full unrestricted 1-heavy integral
   partition. Thus the apparent `Theta(n log n)` support deficit is **not**
   a fractional or integral counterexample.

The integral proof uses the classical Hamilton decomposition of Cartesian
products of cycles, explicitly cited in §3. The optimizer-free finite checker
is `HeavyResolution184ResearchProductsVerify.py`; finite checks are
falsification aids, not substitutes for that external theorem or the proofs.

The further follow-up `HeavyResolution184ResearchSubcubes.md` proves a
complementary, stronger-in-a-different-direction result: regular factors need
not have *any* initial long-cycle partition or perfect matching for exact
fractional `c`-heavy coverage when `k max d_i<=sum d_i`, with
`k=max{2,ceil(log_2(c sum d_i))}`. It also gives an unrestricted
`O_{B,c}(n)` integral remainder for products of **arbitrary**, possibly
nonregular, factors of maximum degree at most fixed `B`. It gives a separate
exact integral theorem with unbounded regular base degrees and sufficiently
many `K_2` axes. Its method uses balanced matchings and subcubes; it does not
imply the exact integral remainder (13) below, or any universal graph theorem.

## 1. A fractional long-cycle product theorem

Let `H,K` have degrees `d,e>=2`, and suppose they satisfy `P_alpha` for a
fixed `alpha>=1/2`. Then
\[
 \boxed{\quad P_\alpha(H\square K),\qquad p_\alpha(H\square K)=0.\quad}
                                                                  \tag{1}
\]
Here the product degree is `d+e`, so every output cycle has original mass
at least `(1+alpha(d+e))/(d+e)>alpha`. More strongly, summing its exact
fractional partition against heavy-cycle inequalities gives
`sum_e y_e<=0` for every signed assignment satisfying those inequalities,
without using `y_e<=1`.

### 1.1. Two actual torus patterns

Interchange the factors if needed so `d>=e`. Fix support cycles
`C_ell subset H`, `C_m subset K`, with
\[
 \ell\ge 1+\alpha d,\qquad m\ge 1+\alpha e,\qquad \ell,m\ge3.
\]
Call the `C_ell` direction horizontal. The subgraph
`C_ell square C_m` has `ell*m` edges of each direction.

* **Pattern A:** in two adjacent `C_ell` layers, delete the same horizontal
  cycle edge and join the two resulting Hamilton paths with the two matching
  edges at their endpoints. This is a simple cycle of length `2ell`, with
  `2(ell-1)` horizontal and 2 vertical edges.
* **Pattern B:** use `ell` vertical layers, one for each horizontal coordinate.
  If `ell` is odd, choose a closed length-`ell` walk in `C_m` with one stay
  and `ell-1` steps, which exists because `ell-1` is even. In a step layer
  use the Hamilton path of `C_m` obtained by deleting the edge between the
  step's endpoints; in the stay layer use the single stay vertex. Connect
  successive layers by one horizontal edge. This is a simple cycle of length
  `(ell-1)m+1`, with `ell` horizontal and `(ell-1)(m-1)` vertical edges.
  If `ell` is even, use an alternating closed walk with no stay instead;
  the resulting simple cycle has length `ell*m`, with `ell` horizontal and
  `ell(m-1)` vertical edges.

Uniform cyclic translations make each horizontal edge have a common
inclusion probability `h_A` or `h_B`, and each vertical edge a common
probability `v_A` or `v_B`. Their ratios obey
\[
 \frac{v_A}{h_A}=\frac1{\ell-1},\qquad
 \frac{v_B}{h_B}\ge\frac{(\ell-1)(m-1)}{\ell}.               \tag{2}
\]
The first ratio is at most `e/d` because
`ell-1>=alpha d>=d/2` and `e>=2`. For the second, if `d>=3`,
\[
 \frac{(\ell-1)(m-1)}\ell
 \ge \frac23\alpha e\ge\frac e3\ge\frac ed.
\]
If `d=2`, then `e=2` and the ratio is at least `4/3>e/d`.
Consequently a mixture of the two translation averages has positive
marginals `h,v` satisfying
\[
                     \frac vh=\frac ed.                         \tag{3}
\]
Both patterns are long enough for the **original product**:
\[
 2\ell\ge1+\alpha(d+e),\qquad
 (\ell-1)m+1\ge1+\alpha(d+e).                                 \tag{4}
\]
The first inequality uses `d>=e`; for the second use
`ell-1>=alpha d`, `m>=1+alpha e`, and `alpha d>=1`.

### 1.2. Exact global loads

Let `x_C` and `z_D` be exact fractional partitions of the factors. At
**every** vertex, including when the support cycles are nonspanning,
\[
 \sum_{C\ni u}x_C=d/2,\qquad \sum_{D\ni v}z_D=e/2.            \tag{5}
\]
For each pair `(C,D)`, with its own length-dependent mixture in (3), give
that distribution total coefficient `2 x_C z_D/(e h)`. A horizontal edge
`(uv,w)` then receives load
\[
 \sum_{C\ni uv}\sum_{D\ni w}\frac{2x_Cz_D}{e}=1,
\]
and a vertical edge `(u,vw)` receives load
\[
 \sum_{C\ni u}\sum_{D\ni vw}
 \frac{2x_Cz_D}{e}\frac vh=1.
\]
Every term is an actual simple cycle of (4). This proves (1); duplicate
cycles from different pairs simply receive the sum of their coefficients. ∎

**Bridgeless high-girth factors.** A standard theorem of Seymour describes
the cone generated by simple-cycle incidence vectors: a nonnegative edge
vector belongs to it exactly when, for every cut and every edge in that cut,
the edge's value is at most the sum on the other cut edges. The theorem is
stated, for example, in `/corpus/src/2111.05749/TDD.tex:411`. In particular,
the all-ones vector has an exact fractional cycle partition in every
bridgeless graph. Thus a bridgeless `d`-regular factor of girth at least
`1+alpha d` satisfies `P_alpha`, even if it is non-Hamiltonian and has odd
degree. It follows that **any Cartesian product of bridgeless regular
factors of degrees 2, 3, or 4 has `p_{1/2}=0`**. If all factors are cubic,
the same argument gives `p_{2/3}=0`. This corollary uses the cited
cycle-cone theorem as an external input; the product switch itself does not.

### 1.3. A stronger length bound for `P_1`

If `alpha=1`, both directions may instead use the stay/snake construction
of Pattern B. The horizontal-priority pattern uses one stay when `m` is odd
and an ordinary snake when `m` is even. It has length at least
`ell(m-1)+1` and ratio at most
`m/[(m-1)(ell-1)]<=3/(2d)<e/d`. The vertical-priority pattern has length
at least `m(ell-1)+1` and ratio at least `(2/3)e>e/d`. Mix them as before.
If the two input supports have minimum lengths `L_H,L_K`, the output cycles
then all have length at least
\[
 \boxed{L_H L_K-\max\{L_H,L_K\}+1.}                            \tag{6}
\]
This is a non-Hamilton analogue of the fractional Hamilton product switch
in `HeavyResolution184Research.md`, §5.1. In contrast with that switch, its
input cycles can omit vertices and need not all have the same length.

## 2. The odd-prism switch

Let a `d`-regular simple graph `H`, `d>=2`, satisfy `P_1`, with minimum
support length `L`. Then
\[
 \boxed{P_1(H\square K_2),\quad p_1(H\square K_2)=0,\quad
        L_{\rm out}\ge2L-1.}                                   \tag{7}
\]
The `K_2` factor has no cycle, so (7) is not an application of (1).

For each input cycle `C_ell`, use its prism. Pattern A deletes the same rim
edge in each layer and joins the two paths by the two corresponding matching
edges. It is Hamiltonian in the prism, and after averaging over deleted
edges its rim and matching marginals are
\[
 h_A=(\ell-1)/\ell,\qquad v_A=2/\ell.                         \tag{8}
\]
For pattern B, if `ell` is even, alternate the two rim perfect matchings
and use all matching edges. If `ell` is odd, put `q=ell-1`, use the `q`
matching edges at indices `0,...,q-1`, the top rim edges
`(0,1),(2,3),...,(q-2,q-1)`, the bottom rim edges
`(1,2),(3,4),...,(q-3,q-2)`, and the bottom path `(q-1,q,0)`.
These edges form one simple cycle, omitting only the top vertex of index
`q`. In both parity cases it has exactly `ell` rim edges; its matching
count is `ell` if even and `ell-1` if odd. Average over rotations and layer
interchange, giving
\[
 h_B=1/2,\qquad
 v_B=\begin{cases}1,&\ell\text{ even},\\(\ell-1)/\ell,&\ell\text{ odd}.
       \end{cases}                                              \tag{9}
\]
Since `ell-1>=d>=2`, `v_A/h_A<=2/d<=v_B/h_B`. Mix the two patterns so
`v/h=2/d`, and give the distribution over the prism of `C` total
coefficient `x_C/h`. Every rim edge has load 1, and every matching edge has
load `(v/h) sum_{C contains its vertex}x_C=(2/d)(d/2)=1`. The cycles have
length at least `2ell-1>=2d+1>=d+2`, proving (7). ∎

Iterating (7) through `k` independent `K_2` axes gives an exact fractional
partition of `H square Q_k` into cycles of length at least
`2^k(L-1)+1`, and hence `p_1=0`. This includes a single involution factor
beside an odd-order Hamilton-partitioned factor, a case excluded by the
Hamilton-only prism lemma in the main note. It does **not** assert that an
odd prism has a fractional Hamilton partition.

## 3. A genuinely integral global product construction

We use the classical theorem that a Cartesian product of any finite number
of cycles has a Hamilton-cycle decomposition; for a single cycle the
statement is trivial. Kotzig's two-cycle theorem and the extension by
Aubert--Schneider are summarized in
`/corpus/src/1905.10114/1905.10114.tex:107-111`. An even-dimensional
hypercube is a product of 4-cycles and has such a decomposition as well.
These are external inputs, not consequences of a fractional packing.

### 3.1. Explicit criterion

Let `F_i` be finite nonempty simple `d_i`-regular graphs with
`2<=d_i<=B`, and suppose a perfect matching is supplied in each odd-degree
factor. Set
\[
 G=\mathop{\square}_{i=1}^h F_i,\quad n=|V(G)|,\quad
 D=\sum_i d_i,\quad s=|\{i:d_i\text{ odd}\}|,\quad
 t=s-(s\bmod2),\quad K=\lfloor B/2\rfloor,\quad
 L=\lceil\log_3 D\rceil.                                       \tag{10}
\]
Define
\[
 R=\begin{cases}(t/2)L,&t\ge2\text{ and }2^t<D,\\0,&\text{otherwise}.
 \end{cases}                                                    \tag{11}
\]
If
\[
                    h-s\ge R,\qquad h-R\ge KL,                 \tag{12}
\]
then the following exact, unrestricted integral result holds:
\[
 \boxed{p^{\rm int}_1(G)=
  \begin{cases}0,&D\text{ even},\\n/2,&D\text{ odd}.\end{cases}}\tag{13}
\]
In the odd case `n` is even because some factor has a perfect matching.
The lower bound `n/2` follows from odd residual degree at every vertex.

**Proof.** In an even-degree factor, decompose the edges into spanning
2-factors. In an odd-degree factor, remove its specified perfect matching
and 2-factorize what remains. For completeness, a `2k`-regular graph has
such a factorization: orient an Euler tour in each component, form the
`k`-regular bipartite graph of tails and heads, and decompose it into `k`
perfect matchings by Hall's theorem. Each matching maps back to a spanning
2-factor; simplicity prevents directed 2-cycles. Every factor contributes
between 1 and `K` 2-factors.

Leave one of the `s` matching directions uncovered if `s` is odd. The other
`t` matching directions form disjoint `Q_t` components, with all other
coordinates fixed. If `t>=2`, decompose each `Q_t` into `t/2` Hamilton
cycles, consistently under the matching-edge bit labels. If `2^t>=D`,
these cycles are already 1-heavy.

If instead `t>=2` and `2^t<D`, use (12) to reserve `R=(t/2)L` **distinct
 even-degree factor axes**, with one 2-factor from each, and give `L` of them
to each of the `t/2` hypercube Hamilton factors. For fixed remaining
coordinates, each such group is a Cartesian product of one `2^t`-cycle
and `L` cycles of length at least 3. Its Hamilton factors exist by the
cited product theorem and have length at least `2^t 3^L>=D`. These groups
partition the selected matching edges and the reserved 2-factor edges.
There is no requirement that the original factors themselves be Hamiltonian.

There remain at least `h-R` 2-factor tokens, at most `K` per factor axis.
Assign each axis's tokens to consecutive slots modulo `K`, continuing a
single running slot count. No axis occurs twice in one slot class, and the
`K` class sizes differ by at most 1. By (12) each class has at least `L`
axes. The subgraph for any class has components that are products of at
least `L` cycles and hence Hamilton decompositions with cycle length at
least `3^L>=D`. Different classes have disjoint edges. All displayed cycles
are original-1-heavy, and the only unused edges are the single matching
direction when `s` is odd. Since `D mod 2=s mod 2`, (13) follows. ∎

For every fixed `B`, the hypotheses eventually hold. Explicitly, put
`b=ceil(log_2(Bh))` and `ell=ceil(log_3(Bh))`. The sufficient numerical
condition
\[
                  h\ge b+(b/2+K)\ell                           \tag{14}
\]
implies (12): if `2^t<D`, then `s<=b` and `R<=b ell/2`; otherwise `R=0`.
The right side is `O_B(log^2 h)`. For example, `B=4` and `h>=256` always
satisfy (14). Indeed, `K=2`, `ell<=b`, `b>=10`, and the definition of `b`
gives `h>2^{b-3}`. An elementary induction from `b=10` yields
`2^{b-3}>=b^2/2+3b`, which bounds the right side of (14). This gives a
uniform exact integral result for products of arbitrary 2-, 3-, and
4-regular factors with perfect matchings in the cubic factors; no factor is
assumed vertex-transitive or Hamiltonian.

## 4. Non-Hamiltonian, globally overlapping Petersen gadgets

Let `P` be the Petersen graph. It is 3-regular, has the perfect matching of
five spokes, and deleting those spokes leaves two 5-cycles. It has no
Hamilton cycle. One direct proof uses the usual two 5-rims and spokes: a
Hamilton cycle would use an even number of spokes. With two, the two spoke
indices would have to be adjacent in both the outer 5-cycle and the inner
step-2 5-cycle, which is impossible. With four, the unique unused spoke
forces the same pairing of the four used endpoints in both rims, producing
two cycles. Thus the number cannot be 0, 2, or 4.

Nevertheless `P_1(P)` holds. Represent `P` as the Kneser graph of 2-subsets
of `{0,1,2,3,4}`, adjacent when disjoint. The following is an actual
9-cycle:
\[
 (01,23,04,12,03,14,02,13,24).
\]
The `S_5` action is edge-transitive. Averaging this cycle over all 120
permutations gives each of the 15 edges exactly 72 occurrences; coefficient
`1/72` on each occurrence gives load 1. In particular the factor has an exact
fractional long-cycle partition but **no** fractional Hamilton partition.

Now let `G_h=P square ... square P` (`h` factors). Then
\[
 n=10^h,\qquad D=3h,\qquad |E|=3hn/2.
\]
Each vertex belongs to one Petersen cell in each coordinate direction; the
`h` cells share that vertex but have disjoint edges. Every cell-contained
cycle has at most 10 vertices and original mass at most `10/(3h)`. For
fixed `c>0`, if `h>10/(3c)` the support restricted to individual cells
contains **no** `c`-heavy cycle, and leaves all `Theta(n log n)` edges.

This is not an unrestricted deficit. The fractional product theorem gives
`p_1(G_h)=0` for every `h`. In fact the integral construction is especially
simple. The non-spoke directions form disjoint copies of `C_5^h`, and the
spoke directions form disjoint copies of `Q_h`. For even `h>=4`, both
families have Hamilton decompositions and their lengths `5^h` and `2^h`
are at least `3h`. Hence
\[
 \boxed{p_1^{\rm int}(G_h)=0\qquad(h\ge4\text{ even}).}       \tag{15}
\]
For odd `h>=5`, discard one spoke direction and decompose the remaining
`Q_{h-1}` components; `2^{h-1}>=3h`, so the resulting remainder is the
perfect matching of size `n/2`, which is also the parity lower bound.
These are new cycles crossing many overlapping cells, not a selection from
the failed cell support.

## 5. Verification and remaining gap

The companion verifier enumerates the actual Petersen cycles and checks the
120-permutation orbit, torus/prism marginal identities with exact rational
arithmetic, product certificates using nonspanning support, and literal
integral cycles for overlapping product instances. It verifies original
host degrees and edge loads. The product-of-cycles Hamilton theorem remains
an explicitly cited external input for the general integral statement.

No argument here proves that an arbitrary even graph has a fractional
`c`-heavy packing with `O(n)` uncovered mass, nor gives general
additive-`O(n)` integral rounding. In particular, being able to globally
refactor these shared gadgets does not rule out every other potential
counterexample. See the main `HeavyResolution184Research.md` and
`HeavyResolution184ResearchMerger.md` for the signed-dual cut and weak-credit
reductions and the actual unresolved gaps.
