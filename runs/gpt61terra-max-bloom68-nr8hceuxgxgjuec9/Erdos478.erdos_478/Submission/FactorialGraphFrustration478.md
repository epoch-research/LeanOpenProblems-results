# Factorial orbit graphs: structured frustration and the adaptive-cut obstruction

## Scope and principal conclusions

Let `p` be an odd prime, `q=p-1`, `m=q/2`, `f_n=n! (mod p)` for
`0<=n<=q`, and `A={f_n:1<=n<=q}`. Put `D=q-|A|`. A vertex is an orbit
`[a]={a,-a,a^(-1),-a^(-1)}`. The **full graph** has one edge
`[f_n]--[f_(n+1)]` for each `0<=n<q`; loops and multiplicities count.
Let `tau` be its odd-cycle transversal number and `beta` its minimum
number of uncut edges over all vertex two-colorings.

The following are proved below.

* `D>=tau-2` and `D>=(beta-8)/8`. The full graph is exactly two copies of
  the half-path `([f_0],...,[f_m])`. Any given pair of vertices supports
  at most four half-edges (three if it is a loop).
* **Actual-factorial structured frustration.** For arbitrary multiplicative
  characters `chi,psi`,
  \[
  \sum_{n=0}^{q-1}\chi(f_n)\psi(f_{n+1})=
  \begin{cases}
  q,&\chi=\psi=1,\\
  0,&\chi\psi=1,\ \chi\ne1,\\
  O(p^{7/8}),&\chi\psi\ne1,
  \end{cases}                                               \tag{1}
  \]
  with an absolute implied constant, uniformly over **all** characters.
  Consequently, if a Boolean coloring `h` on `F_p^*` has multiplicative
  Fourier `l1` norm `L(h)` and mean `mu`, and `beta(h)` counts its uncut
  edges along the full word, then
  \[
  \beta(h)={q\over2}(1+\mu^2)+O\big(p^{7/8}L(h)^2\big).  \tag{2}
  \]
  In particular every coloring supported on `K=o(p^(1/8))` characters has
  at least `(1/2-o(1))q` uncut full edges. This is a genuine linear
  frustration result for a restricted class, **not** a lower bound on the
  unrestricted `beta`.
* **Actual-factorial obstruction to contiguous short-walk certificates.**
  Uniformly in `1<=d<=q`,
  \[
  \#\{0\le n\le q-d:[f_n]=[f_{n+d}]\}
     \ll d+p^{2/3}.                                        \tag{3}
  \]
  Thus all odd closed walks formed by single contiguous factorial
  intervals of length at most `H=o(p^(1/3))` number `o(p)` in total.
  In particular the total number of loops is `O(p^(2/3))`. This does
  **not** bound arbitrary short graph cycles assembled from several index
  intervals.
* Two rigorous nonfactorial models pinpoint the gap. One has exact Wilson
  reflection, a permutation of all nonzero multipliers, every zero-target
  fixed-gap bound, and yet `tau=1`, `beta=2`, `D=1` for infinitely many
  primes. It fails the actual lag-one Costas/order condition. The other
  has `tau=1`, `beta=2`, ordinary edge expansion, a Fourier-flat Boolean
  cut, and square-root cancellation for **every** fixed-length tuple of
  multiplicative character tests; it fails the multiplier permutation.
  Its same orbit graph can have `D=1` or `D~p/2`. Neither is asserted to
  be a factorial word.
* A bounded-degree subgraph with linearly many edges and a constant
  **negative** normalized-eigenvalue gap would imply `tau>>p`. This is an
  explicit sufficient target; it is not established for the factorial
  graph. A direct opposite-parity collision moment criterion is also given.

Thus no unrestricted `tau>=delta p`, `beta>=delta p`, or `D>=delta p` is
proved here. The literature in `/corpus/src/2204.01153/2204.01153.tex`
states that even the all-prime strengthening of the forced `1!=(p-2)!`
collision is open. A positive-proportion deficit with an arbitrary small
constant would in any case be compatible with the `1-1/e` limit in the
Spec; disproving that limit needs an appropriately stronger constant or
another mechanism. No modification of `Submission/Spec.lean` was made.

## 1. Exact graph reductions

Wilson gives
\[
 f_n f_{q-n}=(-1)^{n+1}\quad(0\le n\le q).                 \tag{4}
\]
Hence `[f_n]=[f_(q-n)]`, and edge `n` equals edge `q-1-n`. Since `q` is
even, these are distinct indices. The half-graph consists of edges
`0<=n<m` and the full graph is their doubled multigraph. In particular
`tau` is unchanged by this reduction and `beta_full=2 beta_half`.

For any two orbit vertices `[a],[b]`, an edge multiplier, modulo sign,
must lie among
\[
 b/a,\quad ab,\quad (ab)^{-1},\quad a/b.
\]
The half-path uses the multipliers `1,...,m`, one representative of each
sign-pair. Thus there are at most four half-edges between any two given
vertices. For `[a]=[b]` only `1,a^2,a^(-2)` are possible, so at most three
half-loops occur there. Full multiplicity bounds are twice these.

For `r(a)=#{1<=n<=q:f_n=a}` let `B={a:r(a)!=1}`. There are `D` missing
values and at most `D` values of multiplicity greater than one, so
`|B|<=2D`. Reflection of sign-pairs, with the exchanged endpoints `1,-1`
in the same sign-pair, gives
\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                         \tag{5}
\]
A generic four-orbit that is not made up entirely of multiplicity-one
values contains at least two members of `B`. There are consequently at
most `D` bad generic orbits and at most two exceptional orbits.

In a good generic orbit all occurrence indices have the same parity.
For example, if `n` is even, `j` odd, `a=f_n`, and `b=f_j`, the four
possibilities `b=a,-a,a^(-1),-a^(-1)` each give a repeated generic value
using (4); the relevant reflected indices are distinct because their
parities differ. Color each good orbit by this common parity and delete
all other vertices. All remaining edges are cut. Hence `tau<=D+2`.

There are at least `q-4D-4` good labels, each occurring once, so at most
`4D+4` of the `q` indices `1,...,q` are in bad or exceptional orbits.
The same holds for indices `0,...,q-1`, because the exchanged endpoints
belong to the same orbit. Arbitrarily coloring the deleted vertices leaves
at most `8D+8` edges uncut, proving `beta<=8D+8` and the stated bounds.

## 2. Uniform actual-factorial edge-character mixing

Let `chi,psi` be multiplicative characters, extended by zero at zero, and
put `lambda=chi psi`. Since `f_(n+1)=(n+1)f_n`,
\[
 T(\chi,\psi)=\sum_{n=0}^{q-1}\lambda(f_n)\psi(n+1).      \tag{6}
\]
If `lambda=1`, this is exactly `q` for `psi=1` and exactly zero otherwise,
by the complete sum over `1,...,q`.

Suppose `lambda!=1`. Let `P_j(X)=prod_(r=1)^j(X+r)`, `P_0=1`, and average
`K=floor(p^(1/4))` shifts of (6), extending the summand by zero outside
its range. The boundary error is `O(K^2)`. Cauchy gives
\[
 K|T|\le\sqrt p\left(\sum_{x\in F_p}
       \left|\sum_{0\le j<K}\lambda(P_j(x))\psi(x+j+1)\right|^2
       \right)^{1/2}+O(K^2).                              \tag{7}
\]
The diagonal contributes at most `Kp`. For `j>k`, the off-diagonal
character, apart from `O(k+1)` excluded zeroes, is
\[
 \lambda\!\left(\prod_{r=k+1}^j(x+r)\right)
 \psi\!\left({x+j+1\over x+k+1}\right).                    \tag{8}
\]
It is nontrivial: if `psi!=1`, the factor at `x=-j-1` has nontrivial
character; if `psi=1`, the factor at `x=-k-1` has nontrivial `lambda`.
Expressing both characters as powers of a generator and applying the
Weil bound for a nontrivial rational-function character sum yields
`O((j-k+1)sqrt(p)+k)`, uniformly in both characters. Thus the square in
(7) is `O(Kp+K^3 sqrt(p)+K^3)`, and
\[
 |T|\ll p/\sqrt K+p^{3/4}\sqrt K+K\ll p^{7/8}.
\]
This proves (1). It uses the **numeric order** `n+1`; permutation alone
is insufficient for the off-diagonal estimate.

For a real Boolean `h`, let `beta(h)=#{0<=n<q:h(f_n)=h(f_(n+1))}`;
when `h` is orbit-invariant this is precisely the graph's uncut-edge
count. Expand `h(a)=sum_chi c_chi chi(a)` with
`c_chi=q^(-1)sum_a h(a)overline(chi(a))`; put `L(h)=sum|c_chi|` and
`mu=c_1`. By Parseval `sum|c_chi|^2=1`. Applying (1) termwise gives
\[
 \sum_{n=0}^{q-1}h(f_n)h(f_{n+1})
   =q\mu^2+O(p^{7/8}L(h)^2).
\]
Since this sum equals `2 beta(h)-q`, (2) follows. If at most `K` Fourier
coefficients are nonzero then `L(h)^2<=K`. In particular the conclusion
applies to any coloring that factors through a multiplicative quotient of
index `K`, whether or not it is orbit invariant.

The quantifier is essential: the minimizer of `beta` can have all `q`
Fourier modes and `L(h)^2` as large as `q`. A coloring with
`beta(h)<= (1/2-epsilon)q` must have `L(h)^2 >>_epsilon p^(1/8)`, but this
is not a contradiction. An elementary matrix warning is that a matrix of
size `M` can have diagonal zero, every entry `O(1/M)`, and eigenvalue
`-1`: take `-(J-I)/(M-1)`. The explicit Boolean graph construction in
Section 5 shows this is not merely a linear-algebra artifact.

## 3. An actual arithmetic obstruction to short interval cycles

Write `F(x)=x! mod p` for the least representative `0<=x<p`. Uniformly in
`b` and nonzero `lambda`,
\[
 \#\{x:F(x)=\lambda F([b-x]_p)\}\ll p^{2/3}.              \tag{9}
\]
A self-contained proof gives a quantitative bound. Partition `0,...,p-1`
into at most two intervals on which `y=[b-x]_p` decreases without wrapping.
Suppose two solutions in one interval differ by `h>0`. Their quotient
identity yields
\[
 \prod_{j=1}^h(x+j)\prod_{j=0}^{h-1}(b-x-j)=1.            \tag{10}
\]
For `2h<p` this is a nonzero degree-`2h` polynomial in `x`. For each
`h<=H`, there are at most `2h` short-gap starting points across both
intervals. Consecutive solution gaps greater than `H` number at most
`p/(H+1)`, and there are at most two first solutions. Thus for
`H=floor(p^(1/3))` and large `p`, the left side of (9) is at most
\[
 2+{p\over H+1}+H(H+1).                                    \tag{11}
\]
Small primes are absorbed in the implicit constant.

For a closed index interval `[f_n]=[f_(n+d)]`, either
`f_(n+d)=+/-f_n`, which gives at most `2d` roots of the degree-`d`
polynomials `P_d(X) +/- 1`; or `f_(n+d)=+/-f_n^(-1)`. In the second case
(4) puts `x=n+d`, `b=d-1`, and gives
`F(x)=+/- F([b-x]_p)`, so (9) applies twice. This proves (3), uniformly in
`d`. Summing over odd `d<=H` gives `O(H^2+Hp^(2/3))`.

This count only sees walks that follow the factorial path consecutively.
An arbitrary triangle or longer graph cycle can join edges from widely
separated path positions; (3) does not count those. Trace or nonbacktracking
walk expansions have sums over **tuples** of arbitrary edge indices and
require joint orbit equalities. Also the full graph contains Wilson's two
copies of every edge; counting them as independent nonbacktracking edges
creates artificial two-edge returns. One should first use the half-graph,
or explicitly identify those mirror copies.

## 4. An explicit near-bipartite model with a multiplier permutation

For every prime `p=4h+1=5 (mod 8)` with odd `h>=3`, choose a primitive
root `g`, set `t=2h`, `q=4h`, and let `c(k)` be the representative of
`k mod h` in `[-(h-1)/2,(h-1)/2]`. Work modulo `q`. Define `s_0=0` and
for `0<=k<h`
\[
 s_{2k+1}=[c(k)]_{2h},\qquad
 s_{2k+2}=h-c(k+1)+2h\,1_{c(k+1)<0},                      \tag{12}
\]
where the first bracket is the representative in `0,...,2h-1`. Set
`s_q=2h` and, for `1<=n<2h`,
\[
 s_{q-n}=(n+1)2h-s_n,\qquad x_n=g^{s_n}.                  \tag{13}
\]
The midpoint is `s_(2h)=h`, so Wilson's relation holds also there and at
both endpoints.

The first-half prefix residues modulo `2h` are a permutation: the odd
prefixes form `{0,+/-1,...,+/-(h-1)/2}` and the even prefixes its
translate by `h`. Every nonexceptional sign-pair in this quotient occurs
at indices of one parity. Inspecting the lifts in (12) and their Wilson
mirrors gives every exponent except `3h` once, with exponent zero twice.
Hence `D=1`, and every zero-target gap has at most one collision.

The first-half increment residues modulo `2h` are also a permutation. For
`1<=k<h`, the odd-index increments `2c(k)-h` give all odd residues other
than `h`. The even-index increments `h-c(k)-c(k+1)`, `0<=k<h`, are
pairwise distinct modulo `h`; the unique odd one is `h`, at the central
step, while the rest are the nonzero even residues. Together with the
initial increment zero they form a transversal modulo `2h`. Reflection
makes the second-half increments their translates by `2h`, so all `q`
multipliers `x_n/x_(n-1)` form a permutation of `F_p^*`.

Only the orbit `{1,-1}` has mixed index parity. Deleting it makes the graph
bipartite; its self-loop forces `tau=1`. The corresponding parity coloring
has exactly the two Wilson-copy loops uncut, so `beta=2`. Dirichlet gives
infinitely many primes in this congruence class.

This is not a factorial sequence. Its increments `v_i=s_i-s_(i-1)` obey
`v_h=-1`, `v_(h+1)=-h`, `v_(h+2)=2h+1`, so two consecutive differences
are equal. Actual factorial multipliers instead satisfy
`(n+1)/n=1+1/n`, an injection in `n`. The full actual Costas/order
constraint, and the mixed character estimates it supplies, are missing.

## 5. A Fourier-flat, expanding, near-bipartite graph model

This second construction is stronger in the Fourier direction and weaker
in the multiplier direction. It shows that even **all** scalar local
character correlations, a flat Boolean coloring, and ordinary edge
expansion cannot by themselves establish unrestricted frustration.

### The theorem

Fix `L>=2`. For all sufficiently large primes `p=8N+5`, there are two
words `x_0,...,x_q` and `y_0,...,y_q` with the following properties.

1. Both satisfy `x_0=x_1=y_0=y_1=1`, endpoint `-1`, and exact Wilson
   reflection `(4)`; their orbit words, and therefore their graphs, are
   identical.
2. Their full graph is a connected bounded-degree ordinary edge expander,
   with `tau=1`, `beta=2`, and `lambda_min<=-1+4/q` for its normalized
   adjacency. All Wilson-copy edge multiplicities are at most eight.
3. Their deficits are respectively `D(x)=1` and
   `D(y)=4N+1=q/2-1`; in both words the even- and odd-index value sets on
   `1,...,q` are disjoint.
4. The common orbit-invariant Boolean coloring `h` has
   `|sum_a h(a)chi(a)| << sqrt(q log q)` for **all** multiplicative
   characters. For each `1<=s<=L` and all character tuples not all
   principal, both words satisfy
   \[
   \left|\sum_{n=0}^{q-s+1}\prod_{j=0}^{s-1}\chi_j(x_{n+j})\right|
       \ll_L \sqrt{q\log q},                                \tag{14}
   \]
   and the same bound with `y` in place of `x`. All characters, including
   high-order ones and those chosen after the word, are included.

The omitted property is crucial: these words generally do **not** have a
permutation of multipliers, let alone the actual numeric order. The theorem
does not disprove a factorial graph estimate.

### Construction of the orbit path

For `p=8N+5`, the generic four-orbits number `2N`; there are also the two
exceptional orbits `{1,-1}` and `{i,-i}`, with `i^2=-1`.

Take a connected 4-regular bipartite multigraph `H` with `N` vertices on
each side, ordinary edge expansion bounded below, and at most `O_L(log N)`
cycles of length at most `L` (including parallel-edge two-cycles). Such an
`H` exists for all large `N`: use four independent uniformly random
perfect matchings. A proof of the needed elementary properties is at the
end of this section. Remove one edge `uv`. It is not a bridge: a component
of a putative bridge deletion would have left/right degree sums differing
by one, but both sums are divisible by four before the bridge is removed.
The resulting graph has an Euler trail from `u` to `v`, and every generic
vertex occurs exactly twice in the trail. Its occurrences have the same
index parity because the trail is bipartite.

Assign the `2N` arithmetic generic orbits bijectively to the vertices of
`H`. Let the first half of the orbit word be
\[
 [1],[1],\quad \text{the Euler-trail vertices},\quad [i].
\]
It has `m+1=4N+3` entries. The Euler trail occupies indices `2,...,m-1`.
At each generic vertex, let the two indices have parity `e` and put
`J_e(a)=-a^(-1)` for even `e`, `J_e(a)=a^(-1)` for odd `e`. Both
involutions split its four-orbit into two pairs.

Choose one value `a` uniformly from the orbit. For the near-injective
word, choose the value at the second occurrence uniformly from the other
`J_e` pair; for the deficient word, choose it uniformly from the same
pair. Use Wilson reflection to define the second half; set `x_m=y_m=i`.
Every generic orbit contributes four distinct values in the first word,
and only two (each twice) in the second. The exceptional orbit `{1,-1}`
contributes `1` twice and `-1` once, while the midpoint contributes `i`
and omits `-i`. The deficits and parity-disjointness in item 3 follow.

The half-graph is `H-uv`, with one leaf `{1,-1}` attached at `u`, one
leaf `{i,-i}` attached at `v`, and one loop on the first leaf. Delete the
first leaf and it is bipartite, so `tau=1`. Coloring it by index parity
leaves just the loop uncut, yielding `beta_half=1`, `beta=2`. Its Rayleigh
quotient gives `lambda_min<=-1+4/q`. Since `H` was an expander, deleting
one nonbridge edge and adding the two leaves preserves a positive edge
expansion constant: large sets lose at most one boundary edge, and a
connected graph supplies at least one boundary edge for every small proper
set. The full graph only doubles all edge weights.

### Fourier and local-test bounds

Choose the bijection of generic orbits to graph vertices uniformly at
random, and make the independent value choices just described. The generic
left and right sides have equal size, so the expected generic Fourier
coefficient of the parity coloring is zero. Changing a vertex label by a
transposition changes at most two four-orbits, hence any unnormalized
coefficient by `O(1)`. Azuma's inequality for a random permutation, a
union bound over `q` characters, and the at most four exceptional values
show that all coefficients are `O(sqrt(q log q))` simultaneously.

For (14), call a length-`s` window good if its generic orbit vertices are
all distinct and it avoids the `O(s)` exceptional end/midpoint windows.
A repeated vertex in an Euler-trail segment of length at most `L` contains
a cycle of length at most `L`; because each trail edge is used once, the
number of bad windows is `O_L(log q)`. In a good window, independent
uniform orbit labels sampled with replacement would make each chosen value
uniform among generic residues. At least one nonprincipal character then
has mean `O(1/q)`. Sampling orbit labels without replacement changes this
expectation by `O_L(1/q)`. Hence the expected sum in (14) is
`O_L(log q)`.

Changing a vertex's independent choice affects at most its four full-word
positions, and changing two orbit labels affects at most eight positions.
Each such position lies in at most `L` windows, so a bounded-difference
martingale gives a tail `exp(-c_L t^2/q)` for every fixed character tuple.
A union bound over at most `q^L` tuples proves (14) simultaneously, for
both words. Choosing one realization satisfying all the stated conditions
completes the proof.

### Elementary existence of the required bipartite expanders

Let `H` be the union of four independent uniformly random bijections from
an `N`-element left side to an `N`-element right side. It is 4-regular.
For every fixed `L`, counting vertex and matching-color choices shows that
the expected number of cycles of length at most `L` is `O_L(1)`; Markov
therefore gives `O_L(log N)` such cycles with probability `1-o(1)`.

For expansion, fix a set `S` with `a` left and `b` right vertices,
`a>=b` and `a+b<=N`. Let `epsilon=10^(-4)`. If its boundary has fewer
than `epsilon(a+b)` edges, each matching sends all but at most
`t=floor(2 epsilon a)` of the `a` selected left vertices into the chosen
right set. If `t=0` this forces `a=b`. Otherwise, for a fixed pair of sets,
the probability for one matching is at most
\[
 {\sum_{r<=t}{b\choose a-r}{N-b\choose r}\over {N\choose a}}
 \le {(t+1)(e^2 aN/t^2)^t\over {N\choose a}},             \tag{15}
\]
where terms with invalid binomial indices vanish. Here `a-b<=t` and
`t<=b/2`. Also `b<=min(a,N-a)`, so the number of set pairs is at most
`{N choose a}^2`. Independence of the four matchings and
`{N choose a}>=(N/a)^a`, together with `N/a>=2(1-epsilon)`, bound the
union probability for these sizes by `(a/N)^(3a/2)` for this `epsilon`.
Summing over `a,b` tends to zero; the `t=0` cases contribute
`sum {N choose a}^(-2)=o(1)`. This proves the claimed positive expansion
with probability `1-o(1)`. Connectedness follows, and the short-cycle
condition can be imposed simultaneously.

## 6. Why odd-cycle packing is not a linear alternative

There are bounded-degree graphs `G_n` with `tau(G_n)>=c n` and odd girth
tending to infinity. Thus even a fractional packing of odd cycles with
vertex load at most one has total weight at most `n/girth=o(n)`. A proof
requiring `Omega(n)` vertex-disjoint or bounded-load odd cycles cannot
certify their linear transversal number.

One elementary construction starts with the union of four independent
uniform perfect matchings on an even `n` vertices. For a fixed coloring,
if one matching has exactly `j` uncut edges, its probability is at most
\[
 \frac{{n\choose 2j}(2j-1)!!\,(n/2-j)!}{(n-1)!!}.
\]
The `j=0` upper bound is `2^(n/2)/{n choose n/2}`. For `j<=n/4`, the
ratio to that bound is at most `(2e^2 n/j)^j`. Consequently, for a small
absolute `alpha>0`, four independent matchings and a union bound over all
`2^n` colorings show `beta>=alpha n` with probability tending to one.
For any fixed `L`, the expected number of cycles of length at most `L` is
`O_L(1)`. Delete one edge from each short cycle; only `O_L(log n)` edges
are deleted with high probability, so `beta` remains linear. Diagonalize
in `L`, and use maximum degree four to obtain `tau>=beta/4>>n` while
`girth->infinity`. This is an existence argument, not a statement about
factorial graphs.

## 7. Concrete sufficient targets that remain open

### A negative-spectrum or trace certificate

Let `J` be a subgraph of the **half** factorial graph, with at least
`eta p` edges and maximum degree at most a constant `Delta`. With loops
contributing two to degree, let
`S_J=Deg(J)^(-1/2) Adj(J) Deg(J)^(-1/2)`, after removing isolated vertices.
If
\[
 \lambda_{min}(S_J)\ge-1+\epsilon                         \tag{16}
\]
for fixed positive `eta,epsilon`, then every two-coloring leaves at least
`epsilon |E(J)|/2` edges of `J` uncut. Any vertex transversal meets all
these edges after extending a bipartite coloring, and therefore
\[
 \tau(G_p)\ge{\epsilon\eta\over2\Delta}p.                \tag{17}
\]
This yields `D>=tau-2`. Even without a degree bound, (16) on a linear-edge
subgraph yields `beta_full>=epsilon|E(J)|` and hence
`D>=epsilon|E(J)|/8-1`.

For the whole nonisolated half-graph, which is connected, a stronger
trace-sufficient condition is
\[
 \operatorname{tr}(S^{2k})-1\le(1-\epsilon)^{2k}            \tag{18}
\]
for some `k=O(log p)`. It controls *all* nonprincipal eigenvalues, not
only individual Fourier entries; the subtracted `1` is the principal
stationary eigenvalue. No estimate (16) or (18) is known here. Ordinary
edge expansion alone is insufficient, as Section 5 demonstrates.

### Opposite-parity collision moments

Define `r_e(a)` and `r_o(a)` using even and odd indices in `1,...,q`, and
put
\[
 C=\sum_a r_e(a)r_o(a),\qquad
 Q=\sum_a\big(r_e(a)r_o(a)\big)^2.
\]
Every residue counted in both parities contributes at least one to `D`,
and Cauchy yields
\[
 D\ge |\{a:r_e(a)r_o(a)>0\}|\ge C^2/Q                    \tag{19}
\]
when `Q>0`. Thus the explicit pair of estimates `C>=c p` and `Q<=C_0 p`
would imply `D>=c^2 p/C_0`. Neither is established. A linear number of
collision pairs **alone** is insufficient because collisions may
concentrate in large fibers; the known `O(p^(2/3))` maximum-fiber bound
would turn `C>>p` into only `D>>p^(1/3)`.

As a different unconditional, but sublinear, alternative, the prime-field
Chebotarev argument in `Submission/DensityOneDeficit.md` gives
`D_p -> infinity` in prime density. It does not imply a fixed positive
fraction and does not resolve the graph estimate.

## 8. Checks and limitations

`python3 Submission/check_factorial_graph_frustration.py` checks the actual
Wilson graph and edge multiplicity at all 94 odd primes below 500, 6,162
fixed-reflection instances at small primes, the exact terrace model at
109 primes below 3,000, and both Euler-trail models at `p=101,197,1013`.
At `p=1013` the latter models have the same graph, deficits `1` and `505`,
and `beta=2`; the near-injective model has only 654 of the 1,012 distinct
multipliers, showing explicitly what it does not preserve. The script also
checks exact inverse-character orthogonality for small actual primes and
computes actual graph optima by CP-SAT, requiring `OPTIMAL` status:

| `p` | visited vertices | `D` | `tau` | full-graph `beta` |
|---:|---:|---:|---:|---:|
| 19 | 4 | 7 | 2 | 6 |
| 31 | 7 | 10 | 2 | 6 |
| 101 | 24 | 36 | 5 | 22 |
| 197 | 43 | 77 | 9 | 30 |

These are finite sanity checks; the asymptotic statements above use the
separate proofs. `Submission/Spec.lean` was not touched.
