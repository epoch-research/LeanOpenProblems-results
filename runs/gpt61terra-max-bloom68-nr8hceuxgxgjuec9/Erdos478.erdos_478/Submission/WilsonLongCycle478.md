# Wilson orbit graph: a degree-four reduction and the long-switch obstruction

## Status

No asymptotic linear lower bound for the actual factorial deficit is proved. In particular, none of the finite calculations below proves `D_p >= c p` for infinitely many primes. The main all-prime results are an exact occupancy/degree identity, a stronger frustration inequality, a bounded-degree reduction in the small-deficit regime, and an explicit sublinear vertex cover for **all single-interval odd walks**. The latter is a limitation on one proposed proof strategy, not an upper bound for the odd-cycle transversal of the full graph.

The finite spectral certificates establish linear frustration against *all* Boolean cuts, not just low-frequency ones. Separately, explicit disjoint odd cycles survive the all-interval cover for `5003<=p<=100,000`, and the integer degree certificate extends a stronger finite deficit bound to one million. These are exhaustive computer-assisted finite statements, and are not extrapolated.

No change was made to `Submission/Spec.lean`.

## 1. Definitions and Wilson's exact degree identity

Let `p` be an odd prime, `q=p-1`, `m=q/2`, and

\[
 f_i=i!\pmod p\quad(0\le i\le q),\quad
 r(a)=\#\{1\le i\le q:f_i=a\},\quad
 D=q-|\{f_i:1\le i\le q\}|=\sum_a(r(a)-1)_+.
\]

For `a != 0`, write `[a]={a,-a,a^(-1),-a^(-1)}`. The **half graph** `H` has one physical, undirected edge `e_i=[f_(i-1)]--[f_i]` for `1<=i<=m`. Keep loops and parallel edges, and count a loop twice in the degree. Wilson's identity

\[
 f_i f_{q-i}=(-1)^{i+1}                                  \tag{1}
\]

makes the full `q`-edge graph exactly two copies of `H`. In particular, both graphs have the same odd-cycle transversal number `tau`, while `beta_full=2 beta_H`, where `beta` is the minimum number of uncut edges over all two-colorings.

Let `V` be **all** value orbits, including those not visited by the path. There is one exceptional orbit of size 2 when `p=3 mod 4`, and two when `p=1 mod 4`; call their number `s` (`s<=2`). All other orbits have size 4. The endpoints `f_0`, `f_m`, and `f_q` are exceptional. Put `d_v=deg_H(v)` and `R_v=sum_(a in v) r(a)`. The following identity is exact:

\[
 \boxed{d_v=R_v\quad\text{for every orbit }v.}             \tag{2}
\]

Indeed `[f_i]=[f_(q-i)]`, `[f_0]=[f_q]`, so both sides are

\[
 1_{[f_0]=v}+1_{[f_m]=v}+
 2\sum_{1\le i<m}1_{[f_i]=v}.
\]

In particular a generic orbit has even degree. Define the explicitly computable **degree overload**

\[
 L_p=\sum_{v\in V}(d_v-|v|)_+.
\]

Since `sum_v d_v=sum_v |v|=q`, the positive and negative deviations are equal. Also, on each orbit, `(sum r(a)-|v|)_+ <= sum (r(a)-1)_+`. Thus

\[
 \boxed{D\ge L_p=\tfrac12\sum_v|d_v-|v||.}              \tag{3}
\]

Consequently at most `L_p` generic orbits have degree different from four. More importantly, let `T={v:d_v>4}`. A generic member of `T` has even degree at least 6, so `d_v<=3(d_v-4)`. An exceptional member has size 2 and `d_v>=5`, so `d_v<=3(d_v-2)`. Therefore

\[
 \boxed{\sum_{v\in T}d_v\le3L_p\le3D,\qquad
        |T|\le L_p/2\le D/2.}                            \tag{4}
\]

Let `J_4` be the graph induced after deleting `T`. Its maximum degree is at most 4, and at most `sum_T d_v` edges were lost, giving

\[
 \boxed{|E(J_4)|\ge m-3L_p\ge m-3D.}                   \tag{5}
\]

Thus either `D >= m/6=(p-1)/12`, or there is a **canonically defined degree-4 subgraph with more than `m/2` edges**. This completes the bounded-degree/linear-edge extraction in exactly the regime in which the desired deficit is not already known. It does not prove any spectral gap or non-bipartiteness of that subgraph.

## 2. A sharper frustration inequality and a precise spectral target

Let `beta_H` count half-edges, loops included. We prove

\[
 \boxed{\beta_H\le2D+2s,\qquad
        D\ge\beta_H/2-s\ge\beta_{\rm full}/4-2.}        \tag{6}
\]

This improves the factor in the previously used `beta_full <= 8D+8` bound. For a generic orbit `v`, let `t_0,t_1` be the numbers of its occurrences in the half word `[f_0],...,[f_m]` at even and odd indices, respectively, and put
`E_v=sum_(a in v)(r(a)-1)_+`. We claim `min(t_0,t_1)<=E_v`. This is immediate if one count vanishes. If both are positive and `t_0+t_1=2`, Wilson gives the four original-list values

\[
 \{a,-a^{-1}\},\qquad\{b,b^{-1}\},
\]

one pair from each parity. On a generic four-orbit these two pairs intersect, so among the four distinct indices at least one value repeats and `E_v>=1`. If `t_0+t_1=t>=3`, then `d_v=2t` and at most four values are occupied, so `E_v>=2t-4>=min(t_0,t_1)`.

Color each generic orbit by the majority index parity in its half-word occurrences. An uncut edge with two generic endpoints has at least one minority-parity endpoint; each such occurrence touches at most two half-edges. Hence these edges number at most `2 sum_generic E_v`. Charge an edge touching an exceptional orbit to its degree: the total exceptional degree is at most `2s+sum_exceptional E_v` by (2). This gives a coloring with at most `2D+2s` uncut edges, proving (6). The usual parity-homogeneous-orbit deletion also gives `tau<=D+s<=D+2`.

For any subgraph `J` of `H`, let `A_J` be its adjacency matrix with loops doubled and let `D_J` be the diagonal degree matrix, restricted to nonisolated vertices. If

\[
 \lambda_{\min}(D_J^{-1/2}A_JD_J^{-1/2})\ge-1+\varepsilon,
\]

then every two-coloring has at least `epsilon |E(J)|/2` uncut edges in `J`. Indeed `x^T(D_J+A_J)x` is four times the uncut count and `x^TD_Jx=2|E(J)|` for `x in {+1,-1}^V`. Therefore, **without any degree bound**,

\[
 \boxed{D\ge\varepsilon|E(J)|/4-s.}                      \tag{7}
\]

If `J` has maximum degree `Delta`, an odd-cycle vertex transversal, after extending a bipartite coloring, can cover at most `Delta` uncut `J` edges per removed vertex; hence

\[
 \tau\ge\varepsilon |E(J)|/(2\Delta).                   \tag{8}
\]

For instance a fixed negative-eigenvalue gap for `J_4` would imply

\[
 D\ge {\varepsilon m-4s\over 4+3\varepsilon},             \tag{9}
\]

by inserting (5) into (7). **But a uniform gap for all of `J_4` is already false.** At `p=197`, after deleting degree-`>4` vertices, `{30,38}` is a separate one-edge component: original degrees are 4 and 2, the surviving edge has index 63, and all other incident edges meet high-degree vertices. This component is bipartite and contributes eigenvalue `-1`.

A correct weakened target is to find, in the branch `L_p<m/6`, a linear-edge subgraph of `J_4` with a fixed negative gap, or to show a linear **edge-weighted sum of component gaps**. For components `C` of `J_4`, put `epsilon_C=1+lambda_min(S_C)`. Then

\[
 D\ge \frac14\sum_C\epsilon_C|E(C)|-s.                   \tag{10}
\]

Bipartite components have `epsilon_C=0` and do not invalidate (10). None of the required linear gap estimates is proved here.

## 3. All contiguous odd walks have a sublinear vertex cover

This all-prime result uses the actual ordered factorial recurrence. Let `F(x)=x! mod p` for the least representative `0<=x<p`, set `t=floor(p^(1/3))`, and put

\[
 B=2+{p\over t+1}+t(t+1).
\]

For every `b in F_p` and `lambda != 0`,

\[
 \#\{x\in\mathbb F_p:F(x)=\lambda F(b-x)\}\le B.      \tag{11}
\]

Here the argument of `F` is again the least representative. To prove (11), split the interval `[0,p-1]` into at most two parts on which the representative of `b-x` decreases without wrapping. If two solutions in one part differ by `h<=t`, their quotient obeys

\[
 \prod_{j=1}^h(x+j)\prod_{j=0}^{h-1}(b-x-j)=1.
\]

This is a nonzero polynomial of degree `2h<p`, with at most `2h` roots across **both** parts. Count consecutive solution gaps: at most two initial solutions, at most `p/(t+1)` gaps longer than `t`, and at most `sum_(h<=t)2h=t(t+1)` shorter gaps. This proves (11). Since `t+1>p^(1/3)` and `t(t+1)<=p^(2/3)+p^(1/3)`, for every `p>=67` one has `B<=2p^(2/3)+p^(1/3)+2<=3p^(2/3)`.

Let `w_i=[f_i]` for `0<=i<=q`. For `d>=1`, let

\[
 N_d=\#\{0\le i\le q-d:w_i=w_{i+d}\}.
\]

If `f_(i+d)=+/-f_i`, the monic degree-`d` equations `P_d(i)=+/-1`, `P_d(X)=prod_(j=1)^d(X+j)`, contribute at most `2d` solutions. If `f_(i+d)=+/-f_i^(-1)`, (1) makes `F(i)=+/-F(q-d-i)`; applying (11) to the two signs gives

\[
 \boxed{N_d\le2d+2B.}                                    \tag{12}
\]

**Contiguous-walk cover theorem.** For every odd prime `p>=67`, there is a set `S_odd` of at most `6 p^(5/6)` orbit vertices intersecting every odd closed walk of the form

\[
 w_i,w_{i+1},\ldots,w_j,\qquad w_i=w_j,\quad j-i\text{ odd}. \tag{13}
\]

Moreover there is a set `S_all` of at most `7 p^(5/6)` orbit vertices intersecting **every** positive-length closed interval of the factorial word, odd or even. After deleting `S_all`, every maximal consecutive run of surviving word positions is a simple path with at most `floor(p^(1/6))` vertices.

*Proof.* Put `h_0=floor(p^(1/6))`, `x=p^(1/6)>=2`, and `L=h_0+1`. Include `w_(kL)` for `0<=kL<=m`, and also `w_m`, in both sets. By `w_i=w_(q-i)` these same vertices occur at the reflected grid positions. The midpoint sample makes successive sampled positions in the full word at most `L` apart. Hence every interval of length `>h_0` contains one, and the symmetric grid uses at most `m/L+2 <= p^(5/6)/2+2` distinct vertices. For `S_odd`, add `w_i` for every odd `d<=h_0` with `w_i=w_(i+d)`; for `S_all`, do so for every `d<=h_0`.

There are at most `(h_0+1)^2/2+B(h_0+1)` odd short intervals by (12), and at most `h_0(h_0+1)+2B*h_0` short intervals of either parity. Since `h_0<=x`, `h_0+1<=3x/2`, `B<=3p^(2/3)`, and `x>=2`, the grid plus these two respective bounds are at most `5x^5+9x^2/8+2 < 6x^5` and `13x^5/2+3x^2/2+2 < 7x^5`. This proves the cover claims. The grid bounds the length of a surviving run, and the extra deletion removes every repetition within such a run, so the run is a simple path.  □

In particular, for any `delta>0` and `p>(6/delta)^6`, (13)'s **entire family** has a vertex cover of size `<delta p`. For example the cutoff for `delta=1/100` is `600^6=46,656,000,000,000,000`. Thus neither packing nor an ingenious overlap/cover argument restricted to single contiguous odd intervals can prove a positive-proportion transversal. This does **not** mean `tau(H)<=6p^(5/6)`: odd cycles in the graph can splice edges from many different time intervals, and may survive even when every single contiguous closed walk meets the deleted set.

This distinction occurs in the actual factorial graph at `p=1009`. The explicit `S_all` construction with `h_0=3` uses 99 vertices, but the 13-cycle

```
404,273,145,50,307,267,156,65,104,236,66,338,119,404
```

survives. In that order its physical half-edge indices are

```
146,186,187,458,206,82,406,303,410,27,158,475,39.
```

The cycle's vertices are canonical orbit representatives; the script verifies the cover, every listed edge, the distinctness of its vertices, and its odd length exactly.

### Many spliced cycles, but no oddness

Combine `S_all` with the high-degree deletion (4). In the remaining half-graph the maximum degree is 4; it has at least `m-3D-28p^(5/6)` edges. The total number of orbit vertices is `q/4+s/2<=q/4+1`. Its binary cycle-space dimension is consequently at least

\[
 \boxed{{q\over4}-3D-28p^{5/6}-1.}                      \tag{14}
\]

The deleted vertex set has size at most `D/2+7p^(5/6)`. Every remaining consecutive time segment is a simple path, so each simple cycle in a cycle-space basis must splice at least two different surviving segments. The statement counts physical half-edges: parallel-edge two-cycles are not automatically excluded.

For a fully explicit dichotomy, if `p>=700^6=117,649,000,000,000,000` and `D<(p-1)/24`, then (14) is at least `(p-1)/12`. Thus either `D >= (p-1)/24`, or there are at least `(p-1)/12` linearly independent globally spliced cycles after the stated deletion. This is unconditional, but it **does not say these cycles are odd**. Large cycle rank alone cannot solve the task.

In fact, in a graph of cycle-space dimension `r` with an odd cycle, exactly `2^(r-1)` of its mod-2 cycle-space vectors have odd edge count. Yet a connected bipartite 4-regular graph with a single loop added has `tau=1`: every such odd vector contains that loop. Counting exponentially many odd closed edge-subgraphs, without a cover-number estimate, is therefore insufficient.

## 4. Near switches and the hard ordered algebra

For any integer `R>=1`, a transition of a graph walk from distinct half-edges `e_r` to `e_s` is a **nontrivial R-near switch** if `|r-s|<=R` and it is not the forced shared position `w_min(r,s)` when `|r-s|=1`. Let `U_R` count ordered triples `(r,s,shared vertex)` of such switches in the full half-graph. Each switch matches endpoints `w_i=w_j` with `1<=j-i<=R+1`; there are four endpoint choices and two orientations. By (12),

\[
 \boxed{U_R\le8(R+1)(R+2+2B).}                           \tag{15}
\]

In any degree-`Delta` subgraph the number of length-`k` closed walks containing such a switch is at most `k U_R Delta^(k-2)`: fix the switch position and choose the remaining edges one at a time. For fixed `k,Delta` and `R=o(p^(1/3))` this is `o(p)`. This estimate is not useful by itself for `k=O(log p)`, where `Delta^k` grows, and it excludes neither the forced time-neighbor joins nor widely separated switches. After deleting `S_all` of Section 3, a non-forced switch in any surviving simple cycle must join edge indices at separation at least `h_0`: if the edge indices were closer, any two distinct endpoint occurrences would be at distance at most `h_0` and would have been deleted.

The exact multiplier structure is

\[
 {f_i\over f_{i-1}}=i,\qquad
 {i+h\over i}=1+{h\over i}.                              \tag{16}
\]

For each fixed nonzero `h` the latter map is injective, giving full modular Costas in the discrete logarithms. Nevertheless the quotient graph joins involve **products of consecutive multipliers**, not just two multipliers. More precisely, for `0<=a<=b<=m`, Wilson gives the exact equivalence

\[
 [f_a]=[f_b]
 \iff P_{b-a}(a)\in\{\pm1\}\quad\text{or}\quad
       P_{q-a-b}(a)\in\{\pm1\},                         \tag{17}
\]

with `P_0=1`. A `k`-edge spliced closed walk imposes `k` simultaneous equations of type (17), with endpoints from the various edge indices. Their gaps and targets are coupled; the relevant gaps may be `Theta(p)`. Fixed-gap root bounds, full Costas, and individual character sums do not presently count these coupled solutions for `k` of logarithmic size.

A concrete illustration appears already when two *different* half-edges share both orbit endpoints. Write their indices `r,s`, and put `x=f_(r-1)`. In the same orientation, if the two endpoint identifications are

\[
 f_{s-1}=\epsilon x^\sigma,\qquad
 f_s=\epsilon'(rx)^\tau,
 \quad\epsilon,\epsilon',\sigma,\tau\in\{\pm1\},
\]

then the true multiplication ratio forces

\[
 s=\epsilon\epsilon' r^\tau x^{\tau-\sigma}.             \tag{18}
\]

When `sigma=tau`, distinct half-indices rule out `s=+/-r` and leave `s=+/-r^(-1)`, **together with** the factorial correlation `f_(s-1)=+/-f_(r-1)^(-1)`. When `sigma!=tau`, the right side contains the adaptive factor `x^2` or `x^(-2)`, and a second factorial equality remains. The reverse orientation has the analogous equations. The needed correlation along a variable Möbius index, or the adaptive factorial-square equation, is not controlled by (16); the lag varies with `r`.

Equivalently, a normalized-adjacency trace proof would have to estimate the whole sum of these coupled long-switch tuples, e.g. establish a nonprincipal `2k`-walk bound for `k` comparable to `log p`. Uniform small character matrix entries test fixed Fourier directions; they do not bound an eigenvector chosen after the entire sparse graph is known. Ordinary expansion is also insufficient: a bipartite expander has minimum normalized eigenvalue `-1`.

There is an explicit infinite nonfactorial warning. For every prime `p=4h+1=5 mod 8` with odd `h>=3`, put `q=4h`, `t=2h`, let `c(k)` be the centered residue of `k mod h`, and define exponents mod `4h` by

\[
 s_0=0,\quad s_{2k+1}=[c(k)]_{2h},\quad
 s_{2k+2}=h-c(k+1)+2h\,1_{c(k+1)<0}\quad(0\le k<h),
\]

`s_q=2h`, and `s_(q-i)=(i+1)2h-s_i` for `1<=i<t`. With a primitive root `g`, `x_i=g^(s_i)` has the exact Wilson reflection, all `q` distinct nonzero multipliers, `D=1`, and only the orbit `[1]` is parity-mixed; hence its orbit graph has `tau=1` and `beta_full=2`. Its prefix multiset has only 0 repeated and only exponent `3h` missing. The centered representatives make the first-half increments a transversal modulo `2h`; reflection supplies the other half. This is **not** the factorial word: writing `v_i=s_i-s_(i-1)`, one has

\[
 v_{h+1}-v_h=v_{h+2}-v_{h+1}=1-h\pmod{4h},
\]

violating even lag-one Costas. Thus Wilson reflection and multiplier permutation alone cannot supply the missing expansion. This construction is also checked and proved in `Submission/FactorialGraphFrustration478.md`, Section 4.

## 5. Fully verified finite results, not asymptotics

### Degree certificate through one million

For every prime `5<=p<=1,000,000`, exhaustive exact integer computation gives

\[
 \boxed{D_p\ge L_p\ge 5p/41.}                            \tag{19}
\]

There are 78,496 primes in this range; the minimum `L_p/p` is `5/41` at `p=41`, and the last prime is 999983. This is a **finite** theorem, with no claim for larger primes. The program independently counts the actual factorial image as a cross-check; in this finite range its smallest directly computed `D_p/p` is `1/5` at `p=5`, but (19) uses the degree-overload certificate alone.

### Constructively packed spliced odd cycles through 100,000

For every prime `5003<=p<=100,000`, use the symmetric-grid `S_all` constructed in Section 3. An exhaustive exact calculation constructs at least `p/800` **vertex-disjoint simple odd cycles** in `H-S_all`. Thus, on this finite range,

\[
 |S_{\rm all}|\le 87p/1000,\qquad
 \boxed{\tau(H-S_{\rm all})\ge p/800,\quad
        \tau(H)\ge p/800,\quad D\ge p/800-2.}          \tag{20a}
\]

Each cycle is checked to use at least two switches between distinct occurrences of the same orbit whose time indices differ by more than `h_0=floor(p^(1/6))`. Thus these are actual globally spliced cycles, not single factorial intervals. Their disjointness is an explicit cover-number certificate: each requires a different transversal vertex. It also gives `beta_full>=p/400` in this range.

The check covers 8,923 primes, from 5003 through 99991. The smallest certified cycle count divided by `p` is `10/7901`, and the largest `|S_all|/p` is `662/7621 < 87/1000`. All found cycles have length at most 221. Consequently their disjoint union is itself a degree-2 subgraph with at least `3p/800` edges and negative normalized-eigenvalue gap at least `1-cos(pi/221)`. **None of these finite bounds is asserted beyond 100,000**: in particular the fixed length cap does not overcome the sparse-random-graph obstruction asymptotically.

`Submission/check_wilson_spliced_pack_478.py` builds the symmetric cover, verifies that every surviving contiguous run is simple and has at most `h_0` vertices, then uses BFS parity conflicts and vertex deletion to find the cycles. It independently verifies each listed cycle's physical half-edge indices, oddness, vertex-disjointness, segment changes, and long switches. A deterministic descending-root fallback is used only at `p=7019`. The aggregate data are in `Submission/wilson_spliced_pack_range_478.csv` (SHA256 `ffc4ede0fdcbe1340b93f8af9e9488a7746d2e755f44c4d49b0d64fcf7a63ef2`). The CSV records aggregate certificates; the program reconstructs and checks the individual cycles on rerun. Full vertex-and-edge witnesses for the worst-ratio prime `p=7901` and the fallback `p=7019` are saved in `Submission/wilson_spliced_examples_478.json`; `Submission/check_wilson_spliced_examples_478.py` verifies them independently using direct factorials and modular inverses.

### Spectral frustration through 10007

For each prime `101<=p<=10007` form a subgraph by deleting half-graph vertices whose original degree exceeds a cap, then recursively deleting vertices of current degree below 3. The cap is 12 except at `p=3881` (cap 14) and `p=7951` (cap 20). For **each** of the 1,205 primes, exact matrix certificates prove

\[
 \Delta(J)\le20,\quad |E(J)|\ge p/5,\quad
 \lambda_{\min}(S_J)>-7/8.                               \tag{20}
\]

For `907<=p<=10007`, `|E(J)|>=p/4`. Equations (6)--(8) therefore yield, on these finite ranges,

\[
 \begin{array}{ll}
 101\le p\le10007:&\beta_{\rm full}\ge p/40,\quad \tau\ge p/1600,\\[2mm]
 907\le p\le10007:&\beta_{\rm full}\ge p/32,\quad \tau\ge p/1280,
                   \quad D\ge p/128-2\ge p/200.
 \end{array}                                             \tag{21}
\]

The smallest certified `|E(J)|/p` overall is `23/101`; for `p>=907` it is `264/1021`. These bounds apply to unrestricted, adaptive Boolean colorings. They still cover **only a finite range**.

For reproducibility, `Submission/check_wilson_long_cycle_478.py` constructs the multigraph and matrix `K=8A_J+7D_J`. Numerical Cholesky is used only to propose an integral nonsingular upper-triangular matrix `B`. All acceptance checks are exact: signed-64-bit overflow bounds are verified first, then `B^T K B` is computed in integer arithmetic and checked symmetric, strictly diagonally dominant, and positive on the diagonal. Gershgorin and congruence prove `K` positive definite, equivalent to the last inequality in (20). No floating-point eigenvalue is used to accept a certificate. An independent FLINT fraction-free LU check verifies sample matrices at `p=101,197,331,619,1009`.

The cap-12 cutoff really fails the `1/8` gap at `p=3881,7951`: exact integer vectors with `z^T(8A+7D)z=-4058970799472` and `-3819943306624` respectively are in `Submission/wilson_cap12_negative_478.json` and independently checked by the script. The fallback caps are not cosmetic. The row data and exact margins are in `Submission/wilson_spectral_range_478.csv` (SHA256 `5a00168c8c49d149b384d50abb39f8cbc668d4b31f61d8a18d9783e761c4bb7c`).

Commands and checks:

```
g++ -std=c++17 -O3 -fopenmp Submission/check_wilson_degree_range_478.cpp -o /tmp/wilson-degree-478
OMP_NUM_THREADS=32 /tmp/wilson-degree-478 1000000
OPENBLAS_NUM_THREADS=1 python3 Submission/check_wilson_long_cycle_478.py
python3 Submission/check_wilson_spliced_examples_478.py
OPENBLAS_NUM_THREADS=1 python3 Submission/check_wilson_long_cycle_478.py --spectral --low 101 --high 10007 --workers 24 --csv /tmp/wilson_spectral_range_478.csv
OPENBLAS_NUM_THREADS=1 python3 Submission/check_wilson_spliced_pack_478.py --low 5003 --high 100000 --workers 12 --csv /tmp/wilson_spliced_pack_range_478.csv
```

The quick Python checks also verify the degree identity, the majority coloring, the all-interval cover, and the full-Costas ratios on small actual primes, and independently test 948 reflected-factorial `(p,b,lambda)` cases. The mathematical bounds (2)--(18) are proved above, rather than inferred from these samples.
