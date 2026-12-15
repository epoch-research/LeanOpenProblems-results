# Parabola-invisible prefix traps and a spectral obstruction

All representation counts in this note are **ordered**.  The results are
finite, deterministic counterexamples to particular proposed invariants;
they do not prove or disprove Erdős 66.  In particular, they do not rule
out selecting a different prefix adaptively or enforcing an invariant that
controls the complete future self-convolution.  `Spec.lean` is unchanged.

## 1. An obstruction invisible to every parabola test

Let `p` be an odd prime, `M=p^2`, and identify an integer
`x+p*y` in `[0,M)` with `(x,y)` in `F_p^2`.  Put

```
L = log M,   H = floor(M^(3/4)),   J = floor(M^(1/8)),
a = (M-1)/2,   t_j = M + 2H + j       (1 <= j <= J).
```

For a finite set `B`, let `r_B` denote ordinary integer self-convolution,
and `D_B(h)=|{b in B : b+h in B}|`.  The graph dictionary contains **all**

```
G_{alpha,beta,delta} = {(x, alpha*x^2+beta*x+delta) : x in F_p},
    alpha != 0.
```

The dictionary may be examined after `B` is chosen, shifted arbitrarily,
and masked arbitrarily.  A field cross-count uses addition in `F_p^2`;
ordinary and cyclic cross-counts use encoded integers in `Z` and `Z/MZ`.

### Deterministic planting theorem

Fix `K,kappa>0`.  For every sufficiently large `p` and **every**
`B subset [0,M)` satisfying

```
max_{0 <= n < 2M} r_B(n) <= K L,                                      (1)
```

there is a finite deterministic search producing pairwise-disjoint sets
`T_1,...,T_J subset (M/2,M) \ B`, each of size `2m`, where
`m=ceil(kappa L)`, with the following simultaneous properties.  Put
`T=union T_j` and `B_S=B union (union_{j in S} T_j)` for any `S subset [J]`.
The constants below are absolute; the necessary lower bound on `p` may
depend on `K,kappa`.

* For **all** `S` and `0 <= n < 2M`,

  ```
  |r_{B_S}(n) - r_B(n) - 2m * 1_{n=t_j for some j in S}| <= 10000.    (2)
  ```

* For **all** `S`, `n<M`, and arbitrary sectors `U,V subset [0,M)`,

  ```
  0 <= r_{B_S cap U, B_S cap V}(n) - r_{B cap U, B cap V}(n) <= 80.   (3)
  ```

  There is no change for `n <= a`.

* For all `S` and `1 <= h < M`,

  ```
  0 <= D_{B_S}(h)-D_B(h) <= 10000.                                    (4)
  ```

* Every integer interval of length at most `p`, every residue class
  modulo `p`, and every parabola in the above dictionary meets **the entire
  set** `T` in at most 40 points.  Therefore, simultaneously for every
  `S`, arbitrary sector `U`, dictionary graph `G`, mask `P subset G`, and
  every target, the change in

  ```
  r_{B_S cap U, P} - r_{B cap U, P}
  ```

  is at most 40 for field addition and at most 80 for ordinary integer or
  cyclic addition.  The ordinary/cyclic assertion includes all digit
  carries.  A union of `s_M` masked graphs causes change at most `80 s_M`.

* `|T|=2mJ=O(M^(1/8) log M)=o(sqrt(M log M))`.

The numerical constants are not optimized.  Here and below `r_{X,Y}` is
one-orientation cross-convolution, not its doubled contribution to a
self-convolution.

### Consequence for extension invariants

Suppose a candidate `B` also has its old representations near `c log n`,
with a common vanishing-relative error, and whatever old-sector and
parabola tests are desired, with errors `o(L)`.  The same tests hold for
every `B_S`, up to adding 80 to old sector errors and `80 s_M=o(L)` to
cross errors for graph unions with `s_M=o(L)`.  If the cross-test target is
the usual random-incidence value `|B cap U|*|P|/M`, its change is at most
`|T| s_M/p=o(1)` in this range.  The ordinary mass profile changes by at
most `o(sqrt(M log M))`; all nonzero difference counts change by `O(1)`.

Choose `kappa>c/2`.  For every nonempty `S`, and any `j in S`,
`r_{B_S}(t_j) >= 2m > (c+epsilon)L` for some fixed `epsilon>0`, whereas
`log t_j=L+o(1)`.  Consequently **no** `C subset [0,M)` can make

```
r_{B_S}(M+t) + 2 r_{B_S,C}(t) = c log M + o(log M)
```

at all `0<=t<M`.  The target `t_j-M=2H+j` lies inside that range, and the
second term is nonnegative.  This remains true for arbitrary later
continuations.  Thus old representation counts, all old sector-sector
convolutions, individual digit-sector counts, all nonzero differences,
and *all* translated/masked parabola cross-tests do not by themselves
certify an extension.  Equation (2) also shows that all future self-sum
checks **outside** the `J` listed targets change by only `O(1)`.

This conclusion is conditional on having a starting `B` with the desired
old law and tests; the planting theorem itself is unconditional under
(1).  It is not an assertion that such starting prefixes exist at
arbitrarily large scales.  If an Erdős-66 set existed, its prefixes would
satisfy (1), and would provide such starting prefixes for their own tests.
Full future old-only headroom at every target detects the planted spike;
therefore this result does **not** refute an invariant explicitly requiring
that headroom.  Such headroom alone is also not sufficient, as the exact
row-conflict examples in `CompatibleBooleanPrefixes.md` show.  A bound
with `o(L)` absolute accuracy on the mass of *every* interval, including
one containing all of `T`, could detect the insertion as well; only the
stated local/relative sector tests are asserted to survive.

### Proof of the planting theorem

All constants below may depend on the fixed `K,kappa`.  The proof is
probabilistic but yields a deterministic finite search: enumerate all
candidate arrays of seed choices lexicographically and output the first
that passes the finitely many explicit tests below.

First, (1) implies that every integer interval `I subset [0,M)` of length
at most `H` obeys

```
|B cap I| <= D := sqrt((2H-1) K L) = O(sqrt(H L)).                    (5)
```

Indeed all its ordered pairs have fewer than `2H` possible sums below
`2M`.  For each group `j`, take `m` independent uniform seeds `u` in
`{1,...,H}`.  Seed `(j,u)` has the two endpoints

```
x = a+u,      y = a+2H+1+j-u,      x+y = t_j.                        (6)
```

All these points lie in `(M/2,M)` for large `p`.  There are
`s=Jm=O(M^(1/8)L)` seeds.  A seed meets `B` with probability
`O(D/H)=O(M^(-3/8) sqrt L)`; two distinct seeds have a common endpoint
with probability `O(1/H)`.  The expected number of these accidents is

```
O(s D/H + s^2/H) = O(M^(-1/4)L^(3/2) + M^(-1/2)L^2) = o(1).       (7)
```

Thus with probability `1-o(1)` all endpoints are distinct and outside
`B`, yielding exactly `2m` points per group.

For a fixed integer sum `n`, a seed has an endpoint with a partner in `B`
with probability `O(D/H)`: the possible partners lie in two intervals of
length `H`.  For a fixed nonzero difference, allowing either sign gives
four such intervals.  The number of hit seeds is a sum of independent
indicators with mean `O(M^(-1/4)L^(3/2))`.  For `q=20`, the elementary
factorial-moment tail bound

```
P(X >= q) <= (e E X / q)^q                                             (8)
```

and a union bound over `O(M)` sums and differences show that every such
count is below 20, with probability `1-o(1)`.  Each hit seed contributes
at most two mixed pairs to a sum, and at most four mixed pairs to a
positive difference.  Consequently `r_{B,T}(n)<=40` and the total mixed
nonzero-difference contribution is at most 80, for the full `T` and all
its subfamilies.

For the sector and graph assertions, each endpoint of a seed ranges over
an interval of length `H`.  Each affine nondegenerate parabola has at most
two points in each horizontal `p`-digit fiber, so a seed hits a fixed
parabola with probability `O(1/p)`.  The expected number of hit seeds is
`O(M^(-3/8)L)`; union-bounding (8) over fewer than `p^3=M^(3/2)` graphs
gives fewer than 20 hit seeds per graph.  Every interval of length `p`
hits a fixed seed with probability `O(p/H)`, hence its expected hit count
is `O(M^(-1/8)L)`; a union bound over `O(M)` intervals again gives fewer
than 20 hit seeds.  For a low-digit residue class the probability is
`O(1/p)`, and a union bound over `p` classes works as well.  Each hit seed
has only two endpoints, giving the bound 40 for the whole `T`.

For a field target `z`, the translate `z-G` is another dictionary
parabola.  For an ordinary or cyclic integer target, `n-G` is contained in
the union of two dictionary parabolas: the low-digit subtraction has at
most two carry/borrow branches, and each branch has a nonzero quadratic
coefficient.  This proves the factor 80 even for arbitrary graph masks and
sectors.

It remains to control `T+T` and `T-T`.  For each possible sum `n`, make a
graph on the `s` seeds, connecting two distinct seeds if any of their
endpoints sum to `n`; make analogous graphs for nonzero differences.  Given
one seed, any other seed creates an edge with conditional probability
`O(1/H)`, independently over the other seeds.  A binomial tail and a union
bound over `O(Ms)` choices give maximum degree below 20 in every such
graph with probability `1-o(1)`.  A matching of 20 edges uses disjoint
seed variables, so its edge events are independent.  A union bound over
all sums/differences and candidate matchings is

```
O(M (s^2/H)^20) = M^(-9+o(1)) = o(1).                               (9)
```

Thus no such graph has a 20-edge matching.  A maximal matching then has
fewer than 20 edges, and every graph edge meets one of its fewer than 40
endpoints; its total number of edges is below 800.  Each seed-edge
contributes at most 8 ordered representations, so all **different-seed**
contributions to any sum or difference are at most 6400.

For the same seed, the two distinct endpoints contribute exactly the two
ordered pairs at `t_j`.  Distinct endpoints give at most one diagonal
representation at any sum.  For any fixed positive difference, the
same-seed equation in `u` has at most one solution per seed.  Its mean is
`O(s/H)=O(M^(-5/8)L)`, so the 20-hit tail and a union bound over `M`
differences make this contribution at most 20 everywhere.  Combining the
mixed and different-seed bounds proves (2) and (4), even for all
subfamilies.  Below `M` no two added points can sum to the target; (3)
follows by restricting the at-most-40 mixed pairs, with either orientation.
The conjunction of the displayed high-probability events has positive
probability, so the finite lexicographic search terminates.  This proves
the theorem.

The exponents are not special: taking `H=M^beta`, `J=M^gamma` with
`1/2<beta<1` and `0<gamma<beta-1/2` gives the same conclusions with
constants depending on the exponents.  The `p`-length sector bound is the
reason for the latter condition.

### Exact-mass refinement

Suppose additionally that, for some fixed `0<c_1<=c_2` and `n_0`, the old
counts satisfy `c_1 log n <= r_B(n) <= c_2 log n` for `n_0<=n<M`.
For all sufficiently large `p` there is another deterministic finite
search producing a prefix `B_bal` with

* `|B_bal|=|B|` **exactly**;
* every old sector-sector convolution changes by at most 120, every
  interval of length `p` and every low-digit residue count by at most 60,
  and every one-graph field/ordinary/cyclic masked cross-count by at most
  60/120/120, respectively;
* every nonzero difference count changes by at most `8m=O(L)`;
* for `t_1=M+2H+1`, `r_{B_bal}(t_1)>=2m`, and every other old-only
  self-sum below `2M` changes by `O(1)`.

Consequently the same old law, all the listed `o(L)` graph tests, the
`log^2`-scale difference information, and even **exact total mass** survive,
but `B_bal` cannot meet the next-block target if `kappa>c/2`.  A sufficiently
accurate count of an interval containing the planted points can still
detect the change.

To prove the refinement, let `X=ceil(M^(2/3))` and take a fixed, sufficiently
large integer `Q`.  The two-sided old law implies, by pair counting as in
(16), that `F=B cap [X,QX)` has
`N=|F| >> M^(1/3) sqrt(L)`; the band lies below `M/2` for large `M`.
Take one planted group `T_1` from the theorem and sample `2m` points
uniformly without replacement from `F`, calling the sample `D`.

For each `n<2M`, at most `r_B(n)+|T_1|=O(L)` candidates `d in F` have
`n-d in B union T_1`.  The expected sample hits are thus
`O(M^(-1/3)L^(3/2))`.  Each parabola meets the band in `O(M^(1/6))`
points, giving `O(M^(-1/6)sqrt L)` expected hits; the same bound holds for
a low-digit residue class.  Finally (1) and pair counting bound the
number of `B` points in any interval of length `p` by
`O(M^(1/4)sqrt L)`, giving `O(M^(-1/12)L)` expected sample hits.
The 20-hit tail (8) also holds for sampling without replacement, by the
same factorial-moment calculation.  With union bounds over `O(M)` sums or
intervals and at most `p^3` graphs, the failure probability is `o(1)` in
every case.  Hence one choice of `D` meets each such test in at most 20
points and has at most 20 mixed partners at each sum.

Set `B_bal=(B\D) union T_1`.  The sets removed and added have equal size,
so the mass is exact.  Removing `D` changes any self-sum by at most 40;
adding `T_1` has the bounds already proved.  Since `T_1+T_1` has no old
sums, the old restricted sector-sector bound follows as well.  Every
nonzero difference pair involving a changed point can be charged to one
of the `4m` changed points, at most twice per point, proving the `8m`
bound.  The planted pairs remain after the deletion, so the spike is
unavoidable.  Exhaustive search over the finitely many samples makes the
construction deterministic.

## 2. An exact finite, non-vacuous example

The included verifier gives the following completely explicit example,
using exact rational bounds for logarithms and square roots.  Let `p=31`,
`M=961`, and let `B` be the members below 961 of the saved witness
`tight_1023_extension` in `compatible_prefix_witnesses.json`.  It has 90
members.  Set

```
E = {569, 612, 649, 727, 768, 800},
D = {302, 377, 409, 610, 771, 807},    B_bal = (B \ D) union E.
```

Both `B` and `B_bal` have exactly 90 points and satisfy

```
|r(n)-log n| <= (9/4) sqrt(log n)     (64 <= n < 961).                (10)
```

Moreover the following next-block offsets genuinely extend **B** through
1921 under the very same envelope:

```
C = {20,24,40,81,121,135,174,208,246,286,317,346,381,418,462,
     500,529,545,566,597,619,641,677,717,754,791,833,845,878,905,926}.
```

On the other hand `r_B(1305)=2`, `r_{B_bal}(1305)=14`, and the exact upper
integer bound at 1305 is 13.  Thus no continuation of `B_bal` can meet
(10) at 1305.  This is an old-only obstruction, not an inconclusive solver
result.

The absolute change in every old representation count is at most 6; the
same is true of every old sector-sector convolution.  Each of `E,D` meets
every interval of length 31 and every residue class modulo 31 in at most
one point.  Exhaustive evaluation shows that each meets any nondegenerate
affine field parabola in at most 4 points, and that each has ordinary and
cyclic parabola cross-counts at most 4 over all shifts and graph
parameters.  Thus even with arbitrary sector restrictions or graph masks,
the corresponding signed changes are at most 4.  Every nonzero difference
multiplicity changes by at most 4.  These small-scale figures do not prove
an asymptotic statement; the theorem in Section 1 supplies that statement.

## 3. A spectral flatness identity

Let `k=|B|`, and let `m_x` be the number of points of `B` with low digit
`x`.  For any complete nondegenerate affine parabola `G`, write
`R(u,v)=r^{F_p^2}_{B,G}(u,v)`.  The exact identity is

```
(1/p^2) sum_{u,v} (R(u,v)-k/p)^2
       = (1/p^2) sum_x m_x (p-m_x).                                  (11)
```

For proof use the unnormalized Fourier transform.  The transform of `G`
is `p` at `(0,0)`, zero at `(xi,0)` with `xi!=0`, and has squared modulus
`p` at every `(xi,eta)` with `eta!=0`, by the quadratic Gauss sum.  Parseval
and `sum_x m_x^2 = (1/p) sum_xi |Bhat(xi,0)|^2` give (11).

An exactly flat cross-correlation therefore forces each `m_x` to be zero
or `p`: `B` must be a union of complete vertical fibers.  Any nonempty
such fiber gives `r_B(2x+p(p-2))>=p-1` at an integer below `M`, violating
an `O(log M)` old cap for large `p`.  So exact per-graph flatness is not a
viable self-preserving invariant.

There is a quantitative version.  If `max_{n<M} r_B(n)<=K L`, the part of
one fiber with `0<=y<=(p-3)/2` has squared size at most `(p-2)K L`,
because all its self-pair sums lie below `M` and there are at most `p-2`
of them.  Hence

```
m_x <= (p+1)/2 + sqrt((p-2)K L) = (1/2+o(1))p.
```

By (11), for **every** nondegenerate parabola

```
max_{u,v} |R(u,v)-k/p| >= (1/2-o(1))^(1/2) sqrt(k/p).                (12)
```

If the old law supplies `k >> p sqrt(L)`, this lower bound is
`Omega(L^(1/4))`.  It rules out overly accurate per-graph invariants, but
is far smaller than the permitted `o(L)` error and does not rule out an
approximate extension.

## 4. Few distinct-curvature graph covers are impossible

Assume, for fixed `0<c_1<=c_2` and fixed `n_0`, that a family of prefixes
`B subset [0,M)` satisfies

```
c_1 log n <= r_B(n) <= c_2 log n          (n_0 <= n < M).             (13)
```

Then, with `p=sqrt(M)`,

```
max_{1<=h<p} D_B(h) >= d(c_1,c_2) (log M)^2                           (14)
```

for some positive constant and every large `M`.  In particular, if `B`
is covered by `k` arbitrarily masked graphs
`y=alpha_i x^2+beta_i x+delta_i` with **pairwise distinct nonzero**
`alpha_i`, then

```
k >= d'(c_1,c_2) log M.                                               (15)
```

Thus the natural invariant that an all-scale prefix is covered by only
`O(sqrt(log M))` mutually difference-orthogonal parabola graphs is
impossible, even with adaptive masks and offsets.  Allowing repeated
curvatures with strong cross-difference correlations, many more graphs, or
no graph-cover requirement is not excluded.

For (14), write `A_B(X)=|B cap [0,X)|`.  For `2X<M`, pair counting and
(13) give fixed `a,b>0` such that

```
a X log X <= A_B(X)^2 <= b X log X.                                   (16)
```

Choose a fixed integer `Q>4b/a`.  For each geometric band
`[X,QX)`, (16) gives `|B cap [X,QX)| >> sqrt(X log X)`.  Take the disjoint
bands with `M^(2/3) <= X` and `QX <= M^(5/6)`; there are `Omega(log M)`.
Divide each band into intervals of length `p`.  There are `O(X/p)` bins
in a band, so Cauchy gives `sum_bin |B cap bin|^2 >> p log M` in each
band.  Summing bands and subtracting diagonals, which total at most
`A_B(M^(5/6))=O(M^(5/12) sqrt(log M))=o(p)`, leaves
`Omega(p log^2 M)` ordered pairs whose two entries lie in the same bin.
Their nonzero differences are below `p`; pigeonholing gives (14).

For (15), encode graphs in `[0,p^2)`.  Fix any nonzero integer difference
`h<p^2`.  Splitting low-digit subtraction into two borrow branches, a
cross-pair of distinct-curvature graphs must solve a nonzero quadratic
congruence on each branch, hence has at most four representations.  For a
single graph, a nonzero low-digit difference gives a nonconstant linear
congruence; a zero low-digit difference and nonzero high-digit difference
has no representation.  Thus `D_B(h)<=4k^2` for all nonzero `h<M`, even
with arbitrary graph masks and overlaps.  Combine this with (14).

## 5. Literature and verification

* Cilleruelo, Ruzsa, Vinuesa, [Generalized Sidon sets](https://arxiv.org/abs/0909.5024), construct dense finite-group `g`-Sidon sets using quadratic-field structure; these are one-sided representation caps, not a causal prefix extension.
* Matoušek, [The determinant bound for discrepancy is almost tight](https://arxiv.org/abs/1101.0767), reviews the Lovász--Spencer--Vesztergombi determinant lower bound for **hereditary** discrepancy.  A generic hereditary-rounding hypothesis is too strong for the relevant Toeplitz matrix; `CompatibleBooleanPrefixes.md` gives a quantitative lower bound.  This does not exclude special right-hand-side rounding.
* Potukuchi, [A spectral bound on hypergraph discrepancy](https://arxiv.org/abs/1907.04117), proves `O(sqrt(t)+lambda)` for `t`-regular incidence systems.  The causal Toeplitz matrix is not regular.  Even the direct cyclic regular comparison has `t=|B|` on the order of `sqrt(M log M)`, so its displayed general upper bound is much larger than `log M`.
* Sándor, [Additive representation functions and discrete convolutions](https://arxiv.org/abs/2009.03392), quotes the Erdős--Sárközy obstruction to `o(sqrt(log n))` error for a `c log n` target.  This does not rule out `o(log n)`.
* Táfula, [An extension of the Erdős--Tetali theorem](https://arxiv.org/abs/1807.10200), gives order-of-magnitude representation results, not a common leading constant or a self-preserving extension.

The local paper texts were inspected; network lookup was unavailable, so no
claim of literature priority or exhaustive search is made.  Run

```
python3 Submission/check_parabola_extension_obstruction.py
```

to check the finite example, the exact spectral identity for several
small fields, the graph difference bound, and the carry inclusions.  The
finite computations are sanity checks of the separate asymptotic proofs.
