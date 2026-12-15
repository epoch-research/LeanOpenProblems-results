# Long-factor merging: 2-cut and 4-edge-connected counterexamples

## Status and main result

The proposed universal half-contraction with an error of order
`n/L^(1+epsilon)` is **false**, even with substantially stronger hypotheses
than those in the question. The counterexamples below use actual edge
partitions of simple graphs; the lower bounds range over **all** undirected
refactorizations, with no orientation, locality, or bounded-switch-support
restriction. They do **not** disprove Erdős 184: the graphs themselves have
very small cycle decompositions, and the strengthened general
`O(n)`-factorization question remains open. The arguments are mathematical
proofs, not Lean theorems. `Submission/Spec.lean` was not changed.

For a simple 4-regular graph `G`, write

\[
  f(G)=\min\{c(F_1)+c(F_2): E(G)=E(F_1)\dot\cup E(F_2),\
                   \ F_1,F_2\text{ spanning 2-factors}\}.
\]

Here `c(F)` is the number of cycle components. In a 4-regular graph, a
partition into two degree-at-most-two factors is automatically spanning.

**Theorem A (4-edge-connected counterexamples, exact optimum).** For every
integer `r>=3` and every `s>=5` with `gcd(s,6)=1`, put `h=2s-1`. There is
a connected, 4-edge-connected simple 4-regular graph `G_{r,s}` with

\[
 n=87rh
\]

and two specified edge-disjoint spanning 2-factors such that **each** factor
has `3r` cycles of length `21h` and `r` cycles of length `24h`. Thus

\[
 L=21h,\qquad a=b=4r,\qquad L\le |C|\le(8/7)L
\quad\text{for every original component }C.
\]

Nevertheless,

\[
 \boxed{f(G_{r,s})=6r+2,\qquad
        f(G_{r,s})-\frac{a+b}{2}
          =2r+2=\frac{14}{29}\frac nL+2.}                  \tag{1}
\]

The equality is supported below by both a lower bound and an explicit
simple-graph refactorization attaining it. The same graphs also have a
**globally rigid** balanced input with `a=b=3r+1` and every component of
length at least `9h`: no refactorization can reduce its `6r+2` components
at all. Those rigid inputs have one much longer cycle per factor, whereas
the `8r`-component inputs in the theorem have *all* lengths within `8/7`.
Both pairs of factors have identical length multisets across their colors.

In particular, fix any `C` and `epsilon>0`, and take `r=s -> infinity`
along integers coprime to 6. Since
`n/L=(29/7)r`, the alleged upper bound would require

\[
 2+2/r\le (29C/7)L^{-\epsilon},
\]

which is impossible. The same family also refutes a version allowing an
additional absolute `O(1)` error. Both input counts and `n/L` tend to
infinity, the input factors have identical length distributions, and their
cycle lengths are all within a factor `8/7` of each other. The counterexample
persists if the refactorization is allowed to create short cycles: imposing a
minimum or typical output length cannot help the false count bound.

For a pair of spanning factors the sum of component lengths is `2n`, so this
family's best possible increase in mean component length is a factor
`8r/(6r+2) < 4/3`, rather than the factor 2 suggested by halving the count.
A 4-regular 4-edge-connected graph has no cut vertex: each component of a
cut-vertex deletion would require four of that vertex's four incident edges.
Thus these examples are also 2-connected, and have no 2-edge cut.

Before the stronger construction, the next section gives a particularly
transparent exact 2-cut obstruction. The prior notes
`FactorSwitchGlobal184Research.md`, §§2.3 and 2.6, prove parallel switches
for two triangle factors and for two square factors; §2.7 records failures
of a particular one-edge-per-component rule at lengths 5 and 6. Those
positive switches do not imply a switch for the long factors constructed
here. `TwoFactor184Research.md`, §2, gives a logarithmic-size improving
switch for triangle factors, while its §3 gives bounded-support freezing in
other triangle systems. Neither establishes long-component halving. The
present theorem is a lower bound on **every** refactorization, not merely a
failure of a particular rule or of a bounded-support search.

## 1. An exactly rigid balanced chain of 2-edge cuts

Fix odd `q>=5` and odd `m>=3`. In each of `m` disjoint blocks indexed
`i=0,...,m-1`, let

* red be the Hamilton cycle with edges `x--(x+1)` on `Z_q`;
* blue be the Hamilton cycle with edges `x--(x+2)` on `Z_q`.

The two cycles are edge-disjoint; the block graph `H_q` is simple,
4-regular, and 2-connected. Use red port `{0,1}` and blue port `{2,4}`.
For each link `i--(i+1)`, use the red port if `i` is even and the blue
port if `i` is odd. Delete that port edge in each of the two blocks and
add the two edges joining corresponding port endpoints across the blocks.
The two port edges at any interior block have different colors, so no edge
is deleted twice. The four ends of each link are distinct; no loop or
parallel edge is introduced.

Every splice joins two monochromatic Hamilton paths to make one simple
cycle of length `2q`; any untouched block cycle has length `q`. Each color
is still a spanning 2-factor. Since the links alternate colors and `m` is
odd, each color has `(m+1)/2` components. Hence the initial total is
`m+1`, all components have length `q` or `2q`, and `n=mq`.

Every prefix/suffix boundary is a 2-edge cut. For any 2-factorization of
the chain, each color meets a cut evenly, so both cut edges have the same
color and lie on the same simple cycle. Delete them and add back the deleted
port edge on each side. The cycle splits into two simple cycles, one on each
side; the other factor components are unchanged. The cap edges were absent,
so this produces genuine simple-graph factor partitions. Conversely, after
possibly exchanging the two color names on one side, any two capped
factorizations splice back across the cut. Consequently the two-factor
optimum is additive with a `-1` correction at each splice. Iterating,

\[
 f(G)=\sum_{i=1}^m f(H_q)-(m-1)=2m-(m-1)=m+1.              \tag{2}
\]

Thus the input is **globally optimal**: even changing arbitrarily many edges
cannot improve it. Taking `m=q -> infinity` gives `L=q`, `n=q^2`, balanced
`a=b=(q+1)/2`, and a gap `(q+1)/2 = Omega(n/L)` above half the input.

The chain is also 2-connected. More generally, a two-edge splice of two
2-connected graphs as above is 2-connected. After deleting a vertex on one
side, that side has at most two components, each containing a surviving
port endpoint; the other side with its port edge deleted is connected, and
the surviving cross edges reconnect them. If the deleted vertex is itself a
port endpoint, the remaining cross edge suffices. This proves the claim by
induction, without identifying the two sides' vertices.

## 2. A triangle switch and two connectivity lemmas

We record the elementary facts needed for the 4-edge-connected example.

### 2.1 Line graphs of cubic bipartite graphs

If `X` is connected, simple, cubic, and bipartite, then `Q=L(X)` is simple,
4-regular, and 4-edge-connected. For completeness: a cubic bipartite graph
has three edge-disjoint perfect matchings. If it had a bridge, either side
of the bridge would have odd order, and every perfect matching would have
to contain that bridge, a contradiction. A connected bridgeless cubic graph
has no cut vertex: otherwise one component after deleting that vertex would
have only one edge back to it.

A nontrivial cut of `L(X)` partitions the edges of `X` into two nonempty
sets. A vertex of `X` incident to both sets contributes exactly two edges
to the line-graph cut. There must be at least two such mixed vertices;
otherwise the unique mixed vertex would be a cut vertex of `X`. Thus every
nontrivial cut of `L(X)` has at least four edges. Degree 4 gives equality
for its edge connectivity.

The stars of the vertices on each bipartition side of `X` give two
edge-disjoint spanning triangle factors of `L(X)`. For a perfect matching
`M` of `X`, write `Z=X-M`. At every vertex of `X`, take the line-graph edge
joining its two incident `Z`-edges, and exchange that edge's color. The
chosen line-graph edges form vertex-disjoint alternating cycles: a vertex
corresponding to an edge of `Z` has one selected edge of each color, and a
vertex corresponding to an edge of `M` has none. Thus this is an actual
2-factor switch. A `2t`-cycle of `Z` yields one `3t`-cycle in each new
factor: each of its `t` old triangles of a given color leaves a two-edge
path, and the `t` opposite-color edges join those paths cyclically.

### 2.2 Four-edge vertex sums

Let `A,B` be disjoint simple 4-regular 4-edge-connected graphs. Delete a
vertex from each, and join their four respective neighbors by any matching.
The result is simple, 4-regular, and 4-edge-connected.

To prove the last assertion, let a cut meet the two remaining vertex sets
in `S_A,S_B`. If `S_A` is nonempty and proper, let `d_A` be the number of
cut edges internal to `A` minus its deleted vertex, and let `p` be the
number of its four port neighbors in `S_A`. The two cuts of the original
`A` imply

\[
 d_A+p\ge4,\qquad d_A+(4-p)\ge4,\qquad d_A\ge2.             \tag{3}
\]

The analogous inequalities hold on `B`. If both sides are partial, their
internal cut edges already contribute at least four. If only `A` is
partial, `S_B` is either empty or full, so the new matching contributes
respectively `p` or `4-p`; (3) gives four. If neither is partial, a
nontrivial cut uses all four new matching edges. This proves the lemma.
Repeating it replaces any collection of vertices by such four-port gadgets,
in any order. Simplicity is preserved because the graphs being joined are
disjoint and their four port neighbors are distinct.

## 3. The 30-vertex pocket

Construct a connected cubic bipartite graph `X_*` with left vertices
`alpha,a_{j,i}` and right vertices `beta,b_{j,i}`, where `j,i=0,1,2`.
For each `j`, use the eight edges of `K_{3,3}` between the `a_{j,i}` and
`b_{j,i}`, except `a_{j,0}b_{j,0}`. Add

\[
 alpha b_{j,0},\qquad a_{j,0} beta \quad (j=0,1,2).
\]

It has 20 vertices and 30 edges. Let `Q=L(X_*)`; by §2.1 it is simple,
4-regular, and 4-edge-connected. Its vertices are the displayed edges of
`X_*`. Set

\[
 x_j=alpha b_{j,0},\qquad y_j=a_{j,0}beta,\qquad
 S_j=\{a_{j,i}b_{j,k}:(i,k)\ne(0,0)\}.
\]

The `x_j` form a triangle, as do the `y_j`. The only edges leaving `S_j`
are two to `x_j` and two to `y_j`. Finally define

\[
 w=a_{0,1}b_{0,1}\in S_0.                                 \tag{4}
\]

All four neighbors of `w` are in `S_0`, and `w` is not adjacent to `x_0`
or `y_0`.

### 3.1 Two non-Hamiltonian graphs and a stronger path obstruction

**Lemma 3.1.** Neither `Q` nor `Q-w` has a Hamilton cycle.

**Proof.** In either graph the three nonempty lobes are `S_j`, deleting `w`
from `S_0` when appropriate. Their cuts still have exactly two edges to
`x_j` and two to `y_j`. A Hamilton cycle meets each such cut in a positive
even number. If it uses all four, both `x_j,y_j` are saturated by lobe
edges, isolating the cycle from the other lobes. If it uses two edges both
at one port, that port is saturated and again the cycle is confined to the
lobe and that port. Neither can span the graph. It must therefore use one
lobe edge at each of `x_j,y_j`. Every `x_j` then needs exactly one edge of
the central `x`-triangle, which would be a perfect matching on three
vertices. This is impossible. ∎

**Lemma 3.2.** In `P=Q-w`, there is no spanning union of two vertex-disjoint
paths whose four endpoints are the four neighbors of `w`.

**Proof.** All four endpoints lie in `S_0`. Suppose such a path union exists.
For each intact lobe `S_1,S_2`, the path union has no endpoint inside it and
no cycle. It must use precisely two edges of its four-edge boundary, one to
`x_j` and one to `y_j`: zero would leave a cycle inside, while four or two
at the same port would again leave a closed degree-two subgraph. With no
cycle inside, the lobe therefore gives a path from `x_j` to `y_j`.

At `x_1,x_2`, exactly one path-union edge goes to the corresponding lobe,
so each has exactly one edge in the central `x`-triangle. The degree at
`x_0` in that triangle is even, hence either the edge `x_1x_2` is used or
both `x_0x_1,x_0x_2` are used. In either case there is a path from `x_1`
to `x_2` in the triangle. The same holds for `y_1,y_2`. Together with the
two lobe paths these central paths make a cycle, contradicting the assumed
path union. ∎

### 3.2 Explicit factorizations for all port pairings

We need two properties of `Q`: an input factorization with a 9-cycle
through `w` in **each** color, and a four-component factorization for every
possible pairing of the four edges incident to `w`. Both follow from the
triangle switch in §2.1.

For a compact, independently checkable table, label the left vertices

\[
 0=alpha,\quad 1+3j+i=a_{j,i},
\]

and the right vertices

\[
 10=beta,\quad 11+3j+i=b_{j,i}.
\]

Thus `w=(2,12)` as an edge of `X_*`; its four line-graph neighbors are

\[
 p_0=(1,12),\quad p_1=(2,11),\quad p_2=(2,13),\quad p_3=(3,12).
\]

In each row below, the ten numbers give the right mate in `M` of left
vertices `0,1,...,9`, in that order. Every row is a perfect matching of
`X_*`. The 6- and 14-cycles of `X_*-M` are also given; parentheses denote
cyclic vertex orders, not line-graph edges.

| row | right mates of `0,...,9` | 6-cycle of `X_*-M` | 14-cycle of `X_*-M` | a color's two neighbors of `w` |
|---|---|---|---|---|
| I | `14 12 13 11 10 15 16 18 17 19` | `(4,15,6,14,5,16)` | `(0,11,2,12,3,13,1,10,7,19,8,18,9,17)` | `p_0,p_1` |
| II | `11 10 13 12 15 14 16 18 17 19` | `(1,12,2,11,3,13)` | `(0,14,6,15,5,16,4,10,7,19,8,18,9,17)` | `p_0,p_2` |
| III | `11 10 12 13 15 14 16 18 17 19` | `(1,12,3,11,2,13)` | `(0,14,6,15,5,16,4,10,7,19,8,18,9,17)` | `p_0,p_3` |

Apply the §2.1 switch to each row. Each output factor has one 9-cycle and
one 21-cycle. The indicated pair is the red pair after possibly exchanging
the two color names; the other two port edges have the other color. The
three rows and their color exchanges therefore realize all six choices of
two red ports. In row III, the matching contains `w=(2,12)`, and both its
endpoints lie on the displayed 6-cycle. Thus `w` lies on the 9-cycle of
**both** output factors. Use this row-III factorization as the specified
input factorization of the pocket.

Every assertion in the table can be checked directly from the displayed
edges and the switch rule. The companion verifier also constructs all six
edge partitions and verifies their degrees and cycle lengths.

## 4. A 4-edge-connected seed with exact cost `6r+2`

For `r>=3`, let `X_r` have bipartition `A_i,B_i`, `i in Z_r`, and edges

\[
 A_iB_{i+d}\quad(d=0,1,2).
\]

It is connected, simple, cubic, and bipartite. Its line graph `H_r` is
4-edge-connected by §2.1 and has `3r` vertices. Its two natural triangle
factors have `r` components each. Moreover, the matching of offset `2` has
complement a single `2r`-cycle, so the triangle switch of §2.1 gives two
Hamilton factors of `H_r`.

Replace each vertex of `H_r` by a disjoint copy of the pocket `P=Q-w`.
For the **initial** factors, match the two incident red host edges to the
two red neighbors of `w` in row III, and match blue similarly. For each
host edge, join its two assigned pocket terminals by an edge. Call the
result `T_r`. This is an iterated four-edge vertex sum, so `T_r` is simple,
4-regular, and 4-edge-connected. There are `m=3r` pockets and

\[
 |V(T_r)|=29m=87r.
\]

Deleting `w` from either row-III factor leaves a path on 8 vertices and a
21-cycle. A host triangle joins three such paths to form a simple 24-cycle.
Consequently each initial factor of `T_r` has `3r` cycles of length 21 and
`r` cycles of length 24: exactly `8r` components in the two factors.

**Lower bound.** Consider any two spanning 2-factors of `T_r`. The four
external edges of each pocket are distributed as `2+2` or `0+4`, by cut
parity.

* In the `2+2` case, restore `w` and assign each of its four original
  incident edges the color of the corresponding external edge. The two
  restrictions become genuine spanning 2-factors of `Q`. By Lemma 3.1,
  each has at least two cycles, and at most one of its cycles contains
  `w`. Thus the pocket contains at least **two** cycles wholly inside it,
  one of each color.
* In the `0+4` case, the zero-boundary color is a spanning 2-factor of
  `Q-w` and has at least two cycles by Lemma 3.1. The other color, restricted
  to the pocket, has four degree-one vertices, all neighbors of `w`, and
  degree two elsewhere. If it had no internal cycle it would be the two
  spanning paths forbidden by Lemma 3.2. Thus this pocket contains at
  least **three** internal cycles in total.

Cycles wholly inside different pockets are distinct. If all pockets are
`2+2`, each color has at least one further cycle using external edges, so
there are at least `2m+2` cycles. If any pocket is `0+4`, there are at least
`2m+1` internal cycles and at least one external cycle, again giving
`2m+2`. Therefore

\[
 f(T_r)\ge2m+2=6r+2.                                         \tag{5}
\]

**Matching upper bound.** Use the two Hamilton factors of `H_r`. At each
host vertex, their red edges specify two of the four existing pocket
terminals. The table in §3.2 supplies a factorization of `Q` with exactly
that red port pair and two cycles per color. Delete `w`, retaining one
internal cycle and one terminal-to-terminal path per color in the pocket.
Join the paths along the two host Hamilton cycles. This gives `m` internal
cycles plus one external cycle per color, i.e. exactly `2m+2` cycles. The
actual graph edges are unchanged: only their colors are reassigned, and
all terminal matchings are those already present in `T_r`. Thus

\[
 \boxed{f(T_r)=6r+2.}                                       \tag{6}
\]

This upper bound is not inferred from the lower bound or from a relaxed
cycle cover; the verifier literally builds its two disjoint edge sets.

## 5. Stretching all input cycles without losing the lower bound

This step turns the fixed cycle lengths 21 and 24 into arbitrarily large
lengths while keeping 4-edge connectivity and preserving the exact optimum.
It is also a general useful gadget lemma.

For `s>=4`, let `K_s` be the simple 4-regular bipartite graph with parts
`U_i,V_i` for `i in Z_s`, and edges

\[
 U_iV_{i+d}\quad(d=0,1,2,3).
\]

The offset pairs `{0,1}` and `{2,3}` are two edge-disjoint Hamilton cycles:
in either pair, alternating the two offsets moves the `U` index by 1.
Therefore `K_s` is 4-edge-connected, since every cut meets each Hamilton
cycle at least twice. Delete `V_0`. Its four distinct neighbors are
`U_0,U_{-1},U_{-2},U_{-3}`; the remaining gadget has `s` vertices in `U`,
`s-1` in `V`, and `h=2s-1` vertices in total.

Given any simple 4-regular graph `H`, replace each vertex by a copy of
`K_s-V_0`, connecting its four terminal vertices bijectively to the four
incident base edges. Denote the result by `Stretch_s(H)`. If `H` is
4-edge-connected, so is the result, by repeated §2.2 sums. It is simple and
4-regular for every choice of bijections.

**Projection.** In any 2-factorization of `Stretch_s(H)`, a color cannot
use zero external edges of a gadget: its restriction would be a spanning
2-factor of a bipartite graph with unequal part sizes, impossible because
all its cycles have equal numbers of `U` and `V` vertices. Cut parity and
the four total external edges force exactly two external edges of each
color. Their two terminal endpoints are distinct and both lie in `U`.
Restricting either color to a gadget gives one path joining its terminals,
plus possibly internal cycles. Contracting each gadget therefore produces
an actual 2-factorization of the **simple** base `H`. Each base cycle lifts
to one external-using cycle, and the remaining cycles are internal, so

\[
 c(F_1)+c(F_2)\ge f(H).                                     \tag{7}
\]

**Lifting.** If `gcd(s,6)=1`, any two of the four offset matchings form a
Hamilton cycle: their offset difference is 1, 2, or 3 and hence coprime to
`s`. Given *any* base 2-factorization, assign the two offsets corresponding
to its two red incident edges to red inside each gadget, and the remaining
two offsets to blue. Deleting `V_0` gives two edge-disjoint spanning
Hamilton paths with exactly the required terminal pairs. Connect them along
the base edges. Every base cycle of length `k` becomes one simple cycle of
length `kh`, and no internal cycle is created. Combined with projection,

\[
 \boxed{f(\operatorname{Stretch}_s(H))=f(H)
        \quad\text{when }\gcd(s,6)=1.}                      \tag{8}
\]

Apply this to `H=T_r`, assigning the `{0,1}` terminals to its specified red
factor and `{2,3}` to blue. The original 21- and 24-cycles become cycles of
length `21h` and `24h`; (6) and (8) give the exact optimum in Theorem A.
The lower bound in (7), and hence the failure of half-contraction, also
holds for all `s>=4` without the coprimality assumption; coprimality is
used to obtain the matching upper bound.

For the rigid-input assertion in §Status, stretch the *optimal* `T_r`
coloring from the upper bound in §4 instead. In every pocket the cycle not
containing `w` has length 9 or 21, and the host Hamilton cycle joins `3r`
paths with at least 8 vertices each. Hence every resulting component has
length at least `9h`, and each factor has `3r+1` components. The two local
cycles through `w` have the same length for each of the three rows in §3.2:
21 in row I and 9 in rows II and III. Thus the two colors have identical
multisets of private cycle lengths, and their single external cycles have
equal lengths as well. Equation (8) says this input is globally optimal.
With `L'=9h` its gap above half is

\[
 3r+1=\frac{9}{29}\frac{n}{L'}+1.                            \tag{9}
\]

## 6. Verification, scope, and remaining gap

From `/workspace/leanproject`, run

```text
python3 Submission/FactorMerge184ResearchVerify.py --large
sha256sum Submission/Spec.lean
```

The standard-library verifier:

* constructs the 2-cut chains with literal edge ownership, checks their
  factor degrees and lengths, and checks 2-connectivity on the small cases;
  for `m=3,q=5` it exhausts all 2-factorizations with the first edge's
  color fixed and finds `216`, all with exactly four components;
* builds `Q`, the three displayed matching switches, all six terminal
  pairings, and the odd-center cut structure for both `Q` and `Q-w`;
  independently exhausts all `51,630` zero-boundary pocket factors and
  confirms at least three private cycles in that case;
* verifies edge connectivity by unit-capacity max flows from a fixed root to
  **every** other vertex for `Q`, the small hosts, `T_3`, and inflated
  `T_3` examples with 1,827 and 2,349 vertices. The proof of 4-edge
  connectivity for all parameters is the cut argument above, not
  extrapolation from this test;
* constructs the initial and the alternative optimum partitions of `T_r`
  edge by edge, then constructs and checks their lifts through the stretching
  gadget, including the exact projection/component identity. A separate
  actual alternating 4-cycle switch in a stretching gadget produces one
  new internal cycle in each color, as the projection lemma predicts.

The `--large` run includes `r=32,s=35`: `n=192096`, `L=1449`, each input
factor has 128 components, and the proved and explicitly attained optimum
is 194, not the proposed half-count 128. The default run also checks
`r=3,s=5`: `n=2349`, `L=189`, `a=b=12`, optimum 20. These finite checks
are not substitutes for the all-parameter proofs above.

The recorded `Spec.lean` SHA-256 is
`c1afa54ceb49494295ad14da9e3b78a9ecfc3da9955c1ab7deb05c520d24c72d`.

**Remaining gap.** The counterexamples rule out the stated *universal*
two-factor contraction, including under 4-edge connectivity and near-equal
long component lengths. They do not rule out a different strategy using
more colors, specially chosen pairs, structural 4-cut accounting, or a
weaker error controlled by a global potential. Nor do they provide a graph
with superlinear minimum cycle count: here the exact two-factor optimum is
`Theta(n/L)`. No universal `O(n)` decomposition theorem or disproof of
Erdős 184 is claimed.
