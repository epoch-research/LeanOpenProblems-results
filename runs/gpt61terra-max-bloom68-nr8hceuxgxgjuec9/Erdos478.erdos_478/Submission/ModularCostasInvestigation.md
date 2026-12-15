# Full modular Costas words, reflection, and factorial prefix sums

## Conclusion and scope

For the exact model in the question I found **no non-Welch infinite family, no
asymptotically different prefix-density family, and no classification
beyond the finite search below**. In particular, nothing here proves or
refutes Erdős 478. There is a precise reduction to a known inverse problem
about singly periodic Costas arrays, and a substantially stronger
counterexample for a *weaker* model: for every `m ≡ 4 (mod 8)`, `m >= 12`,
there is an explicit normalized reflected permutation with all zero-target
factorial-style gap bounds, only **one** prefix collision, and range `m-1`.
It violates lag-one Costas; it is **not** a counterexample to the full model.
For the full model I prove the universal bounds
`R >= (sqrt(7)/2-o(1))*sqrt(m)` and `C2 <= m^2/16+O(m^(5/3))`; these are
still far too weak to settle a positive-density or Poisson limit.

Write `m=2t`, `v_1=0`, and `S_0=0`, `S_n=sum_{i=1}^n v_i` in `Z/(2t)`.
The exact assumptions are

* `v_{m+1-i}=v_i+t` for every `i`; and
* for every `1<=h<m`, `D_h={v_{i+h}-v_i:1<=i<=m-h}` has `m-h` elements.

Let `A={S_1,...,S_m}`, `R=|A|`, and `C2=sum_x binom(r(x),2)` for the
prefix multiplicities `r(x)`. Since `S_0=S_1`, `S_0` is also in `A`.

## 1. Structural facts and the literature connection

### 1.1 Permutation and exact pair-sum rigidity

Full lag and nonzero reflection force `v` to be a permutation. Indeed if
`i<j` and `v_i=v_j`, reflecting the two endpoints produces a second
zero-difference pair at the same lag. Full lag forces the pair to be its own
reflection, i.e. `j=m+1-i`, contradicting `v_j=v_i+t != v_i`.

The difference rows have much more symmetry:

\[
 D_h=-D_h,\qquad t\in D_h\iff h\text{ is odd}.              \tag{1}
\]

The reflected start is `m+1-h-i` and has difference `-Delta_h(i)`.
An unpaired (central) start exists precisely when `h` is odd, and then its
endpoints are mirrors, so its difference is `t`; a noncentral occurrence of
`t` would repeat its reflection. In particular `D_1=Z_m\{0}` and
`D_2=Z_m\{0,t}` (when `m>=4`). For any nontrivial character `chi` of `Z_m`,

\[
 \left|\sum_{i=1}^{m-h}\chi(v_{i+h}-v_i)\right|\le h,\qquad
 \sum_i\chi(v_{i+1}-v_i)=-1.                               \tag{2}
\]

The first bound follows by summing the missing `h` residues; it is two-point
information and does not control longer products in a prefix collision.

For `d>=0` and valid `i,j`, full lag plus reflection gives the exact rule

\[
 v_i+v_{i+d}=v_j+v_{j+d}
 \quad\Longleftrightarrow\quad
 j=i\ \text{or}\ j=m+1-d-i.                                \tag{3}
\]

For the nontrivial direction take `i<j`, put `h=j-i`, and note that equality
says `Delta_h(i+d)=v_i-v_j`. Reflection says
`Delta_h(m+1-j)=v_i-v_j`; injectivity gives `i+d=m+1-j`. The reverse direction
uses `2t=0`. Conversely, assuming reflection, this pair-sum rigidity implies
full lag: if `Delta_h(i)=Delta_h(j)`, reflect the second pair to a start `k`
whose difference is its negative, and apply the displayed rigidity to
`v_i+v_k=v_{i+h}+v_{k+h}`. The result is `i+k+h=m+1`, hence `i=j`.
These statements, in more general abelian groups, are also proved without
`sorry` in `Submission/CostasStructure.lean`.

### 1.2 Exactly a directed terrace; inverse is singly periodic

A permutation satisfying full lag is called a **directed `T_{m-1}` terrace**
of the cyclic group, or a Vatican singleton, in the quotient-triangle
terminology of Ollis, arXiv:1911.12403, especially lines 140--150. It is also
an `m x m` modular sonar sequence in Ruiz--Trujillo--Caicedo,
arXiv:1311.1679, lines 33--65. Sonar sequences in general need **not** be
permutations, unlike the present nontrivially reflected model.

Define the inverse bijection `f:Z_m -> {1,...,m}` by `f(v_i)=i`. Full lag is
equivalent to this cyclic-difference condition, with differences on the
right interpreted as ordinary integers:

\[
 f(x+k)-f(x)\quad(x\in Z_m)\quad\text{are all distinct for each }k\ne0.
 \tag{4}
\]

For example, if two of the differences in (4) equal the positive integer
`h`, they give two equal lag-`h` differences of `v`; negative `h` is handled
by reversing both pairs. The converse is immediate by inverting the pairs.
Condition (4) says every cyclic shift of `f` is an ordinary Costas array, so
`f` is **singly periodic** in the sense of Dinitz--Östergård--Stinson,
arXiv:1102.1332, lines 274--289.

Conversely, every singly periodic Costas permutation satisfies (4): for
`k<m/2`, if two cyclic `k`-differences were equal, a cut avoiding the two
length-`k` arcs exists, making both differences visible in one ordinary
Costas window. For `k=m/2` the only case in which the two arcs cover every
edge has antipodal starts and opposite differences, which cannot be equal for
a permutation. For `k>m/2`, reverse the two pairs and use `m-k`.
Thus the inverse relation is an equivalence, not merely an analogy.
The extra reflection and normalization are exactly

\[
 f(x+t)=m+1-f(x),\qquad f(0)=1.                             \tag{5}
\]

For context, even without reflection, full lag plus permutation already
forces `m` even when `m>1`: the lag-one differences are all nonzero
residues, so `v_m-v_1=sum_{a!=0}a`, which is zero for odd `m`, contradicting
injectivity. For even `m` the same calculation gives the endpoint relation
`v_m=v_1+t`; it does not by itself prove the full reflection (5).

Drakakis, arXiv:1102.5727, §“Single periodicity” (lines 430--447), asks
whether every singly periodic Costas array is Welch. This is stated there as
an open inverse question **as of 2011**. Our classification is the
additional anti-reflective, normalized subcase (5); the corpus search did
not establish its current general solution. If the corresponding Welch
uniqueness conjecture holds, then all our words have `m+1` prime and are
`log_g(i)` for a primitive `g`. All normalized Welch words for one `m` are
unit multiples of each other, so have identical `R` and `C2`.

A **circular Costas** permutation in that survey imposes the stronger
condition that the `m` differences in (4) are distinct *modulo `m+1`*, not
merely as integers. The survey reports that its existence forces `m+1`
prime. One may not invoke this conclusion for the present model without an
additional proof. Explicitly, with reflection the circular condition is
exactly

\[
 D_h\cap D_{m+1-h}=\varnothing\quad(1\le h<m),               \tag{6}
\]

with `D_m=empty`. Integer differences at fixed `k` are already distinct;
two can coincide modulo `m+1` only when one is `h` and the other is
`-(m+1-h)`. Reflection makes the two relevant difference sets invariant
under negation. Equation (6) held in every finite example found, but it has
**not** been deduced from the assumptions.

## 2. Exhaustive finite enumeration of the exact model

`Submission/enumerate_modular_costas.py` uses OR-Tools CP-SAT 9.15.6755;
its completed classifications run through `m=26`. The later rows are from
independent exhaustive bitset backtracking: a Python implementation through
`m=30`, and a compiled implementation through `m=38`. The table counts all
normalized words, not merely unit orbits. `R` and `C2` are common to all
words in each nonempty row. An empty row means a complete finite search
proved infeasibility, not merely that none was found before a cutoff.

| `m` | `m+1` | exact # words | Welch # | `R` | `C2` |
|---:|---:|---:|---:|---:|---:|
| 2 | 3 | 1 | 1 | 2 | 0 |
| 4 | 5 | 2 | 2 | 3 | 1 |
| 6 | 7 | 2 | 2 | 4 | 2 |
| 8 | 9 | 0 | 0 | – | – |
| 10 | 11 | 4 | 4 | 5 | 6 |
| 12 | 13 | 4 | 4 | 9 | 3 |
| 14 | 15 | 0 | 0 | – | – |
| 16 | 17 | 8 | 8 | 11 | 8 |
| 18 | 19 | 6 | 6 | 11 | 7 |
| 20 | 21 | 0 | 0 | – | – |
| 22 | 23 | 10 | 10 | 16 | 13 |
| 24 | 25 | 0 | 0 | – | – |
| 26 | 27 | 0 | 0 | – | – |
| 28 | 29 | 12 | 12 | 18 | 15 |
| 30 | 31 | 8 | 8 | 20 | 13 |
| 32 | 33 | 0 | 0 | – | – |
| 34 | 35 | 0 | 0 | – | – |
| 36 | 37 | 12 | 12 | 25 | 11 |
| 38 | 39 | 0 | 0 | – | – |

All these words are circular in the sense above. All nonempty solution sets
consist exactly of all primitive-root logarithms. This is finite evidence
only, not a proof that circularity or `m+1` primality follows in general.
For `m=22`, the optimized all-solution search returned `OPTIMAL`;
`Submission/costas_sat_22.log` records the run. For `m=24,26`, the pair
shards all returned `INFEASIBLE`; the 114 shard statuses and branch counts
are in `Submission/costas_sat_24_26.log`. An attempted non-Welch search at
`m=28` was interrupted: of 35 reported pair shards, 9 were `INFEASIBLE` and
26 were `UNKNOWN`, and 27 shards were not completed. That CP-SAT attempt
alone gives **no** classification at 28; its partial log is
`Submission/costas_sat_28_partial.log`. The independent backtracker did
exhaust `m=28` and `m=30`; see `Submission/costas_backtracking_28.log`
and `Submission/costas_backtracking_30.log`.

The optimized encoding is exact, not an odd-lag relaxation: at lag `h`, the
`m-h` starts pair under reflection and their differences are negatives. For
one representative per noncentral pair, impose all-different on
`min(d,m-d)` in `1,...,t-1`; the central difference is automatically `t`.
The script independently verifies every solution against every original
signed modular lag. Unit scaling preserves all assumptions, because every
unit mod `2t` is odd and fixes `t`; the lexicographically smallest possible
`(v_2,v_3)` is imposed, and each solution is expanded through the full unit
group into a set. Every unit orbit has a canonical representative; expansion
therefore accounts for stabilizers correctly. The search was cross-checked
against the direct signed-difference CP-SAT model, with no symmetry pruning,
through `m=12`, and against the direct older encoding through `m=16`.

The independent backtracker assigns only the first half `x_0,...,x_{t-1}`,
choosing exactly one member of every coset modulo `t`. For assigned `i<k`,
let `c=min((x_k-x_i) mod m,(x_i-x_k) mod m)`. The same-half pair contributes
class `c` at lag `k-i`; the cross-half pair contributes class `t-c` at lag
`m-1-k-i`. These, with their reflected negatives and the central pairs of
difference `t`, are all pair orbits. Bitsets reject repeated classes at every
lag, and each complete word is rechecked using the original signed definition.
The Python method agrees with CP-SAT through `m=26` (without any unit
symmetry through `m=24`), and then exhausts `m=28,30` after unit pruning.
`Submission/enumerate_modular_costas.cpp` is a separately implemented,
parallel compiled version of the same bitset/orbit search; it agrees with
both methods through `m=30` and then completes `m=32,34,36,38`.
`Submission/summarize_compiled_costas.py` checks that the output has a
`COMPLETE` footer and exactly the full independently generated canonical
shard list, verifies every emitted word at every signed lag, expands unit
orbits, and compares with Welch words. Raw outputs and summaries are
`Submission/costas_compiled_<m>.out` and `.summary`. The `m=36` run, for
example, exhausts 124 shards and 1,509,286,818 search nodes.

To expose the danger of dropping the reflection/permutation hypotheses, the
backtracker's `--sonar` mode exhausts **full-lag but otherwise unrestricted**
normalized words: for `m=2,4,6,8` the totals are respectively `2,24,204,1600`,
but only `1,2,2,0` are permutations. For instance `(0,0,3,0)` at `m=4`
satisfies every modular lag but is neither a permutation nor reflected.
The square modular sonar example `[5,0,4,0,0,3]` in
Ruiz--Trujillo--Caicedo, arXiv:1311.1679, likewise is not a permutation; its
availability does not produce an example for our exact model.

Finite contrast: at `m=10` the range fraction is `1/2`, whereas at `m=12`
it is `3/4`. Neither establishes any limiting behavior.

## 3. What global bounds follow, and what does not

The permutation and reflection give the exact Wilson relation

\[
 S_{m-n}+S_n=(n+1)t\pmod {2t}\quad(0\le n\le m),             \tag{7}
\]

because `S_m=sum_{x in Z_m}x=t`. In particular `0,t in A` and `A-A=Z_m`:
every `v_i` is `S_i-S_{i-1}`. Since the nonzero involution `t` has at least
two ordered representations `(t,0),(0,t)`,

\[
 R(R-1)\ge m.                                               \tag{8}
\]

The parity of prefix indices improves the constant, still using only
permutation, normalization and reflection. Let `E` and `O` be the sets of
prefix values at even and odd indices respectively, `B=E intersect O`,
`e=|E|`, `o=|O|`, and `k=|B|`. The interval includes indices `0,...,m`;
because `S_0=S_1`, its union has size `R`. By (7), `E=t-E` and `O=-O`.
Every increment is represented as a difference in the cross-pair set
`C=(E x O) union (O x E)`, so its difference set has all `m` residues and
`|C|=2eo-k^2`. Now `U=-B` is contained in `O`, `V=t-B=U+t` is contained
in `E`, and simultaneous translation by `t` sends `U x V` to `V x U` while
preserving differences. These two sets have union of size at least `k^2`;
the translation has no fixed ordered pair, so it identifies at least
`k^2/2` pairs of elements of `C` with the same difference. Hence

\[
 m\le 2eo-\tfrac32k^2
 \le \tfrac12(R+k)^2-\tfrac32 k^2
 =\tfrac34 R^2-(k-R/2)^2.
\]

Therefore every exact model, and even every normalized reflected permutation,
satisfies

\[
 R\ge \left\lceil\sqrt{4m/3}\right\rceil.                    \tag{8a}
\]

There are further universal improvements. First, in fact

\[
 m\le \tfrac23R^2.                                           \tag{8b}
\]

For a proof, let `D=B intersect (B+t)` and `b=|D|`. The set `D` is invariant
under both `x -> -x` and `x -> t-x`: if `x,x+t` are in both `E` and `O`,
apply the two symmetries. Also `U intersect V=D`. Define
`E_*=E\(B union V)` and `O_*=O\(B union U)`. They are invariant under
`t-x` and `-x`, respectively. The following subsets of `C` are disjoint:

* `P_0=(U x V) union (V x U)`;
* `P_1=(E_* x D) union (D x E_*)`;
* `P_2=(O_* x D) union (D x O_*)`.

In these three sets, respectively, the fixed-point-free involutions
`(a,c)->(a+t,c+t)`, `(a,c)->(t-c,t-a)` and `(a,c)->(-c,-a)` preserve the
difference `a-c`. Each matched pair therefore costs one potential distinct
difference. Since `|P_0|=2k^2-b^2`, `|P_1|=2b|E_*|`, and
`|P_2|=2b|O_*|`,

\[
\begin{aligned}
 m&\le2eo-2k^2+\tfrac12b^2-b(|E_*|+|O_*|)\\
 &\le\tfrac12(R+k)^2-2k^2+\tfrac12b^2
       -b\max(0,R-3k+2b)\\
 &\le \tfrac23R^2-\tfrac38(k-R/3)^2
       -\tfrac12\bigl(b-(3k-R)/2\bigr)^2.
\end{aligned}
\]

Here `|E_*|>=max(0,e-2k+b)`, similarly for `O_*`, and the last line uses
`max(0,z)>=z/2`. Thus `R>=ceil(sqrt(3m/2))` for every normalized reflected
permutation, with no Costas assumption.

A second orbit count gives an even better *asymptotic* constant:

\[
 m\le \tfrac47R^2+6R+4,\qquad
 R\ge (\tfrac{\sqrt7}{2}-o(1))\sqrt m.                       \tag{8c}
\]

Indeed, the group generated by `x -> -x` and `x -> x+t` has at most four
exceptional residues in orbits of size 2; all other orbits have the form
`Q_a={a,-a,a+t,-a+t}`. Classify each generic orbit meeting `A` according
to whether it meets only `E`, only `O`, or both, and let the counts be
`n_E,n_O,n_M`. Because `E=t-E` and `O=-O`, a one-color orbit contributes at
least two values to `A`, and a two-color orbit at least three. Therefore
`2(n_E+n_O)+3n_M<=R`. Between two different generic orbits all differences
are among the eight values `+/-a +/-b + {0,t}`; two one-color orbits of
the same color cannot supply any cross pair. Within one generic orbit only
four differences besides `0,t` can appear; pairs involving exceptional
orbits contribute at most eight differences per generic orbit, and the
exceptional-exceptional pairs at most four. Thus

\[
 m\le 8\{n_E n_O+n_M(n_E+n_O)+\tbinom{n_M}{2}\}
        +12(n_E+n_O+n_M)+4.
\]

The first term is at most `4R^2/7`: use `n_E n_O<=(n_E+n_O)^2/4`, put
`alpha=2(n_E+n_O)/R`, `beta=3n_M/R`, and maximize
`alpha^2/2+4 alpha beta/3+4 beta^2/9` subject to
`alpha,beta>=0, alpha+beta<=1`. The linear term is at most `6R`.
`Submission/check_reflected_range_bounds.py` exhaustively checks these
bounds for every normalized reflected permutation through `m=14`; the
arguments above, rather than the checks, prove them.

All these range bounds remain of square-root order.

The full pair-sum rigidity also gives a weak universal global collision
bound. For `1<=d<m` let `B_d={n:1<=n<=m-d, S_n=S_{n+d}}` and
`c_d=|B_d|`. Consecutive elements of `B_d` are impossible, since they would
make two increments equal. If both `n,n+2` lie in `B_d`, the two length-two
increment sums agree; (3) gives the unique possibility
`2n+d=m-2`. Consequently at most one successive gap in `B_d` can be 2, all
other gaps being at least 3, and

\[
 c_d\le\left\lfloor\frac{m-d+3}{3}\right\rfloor,\qquad
 C_2=\sum_{d=1}^{m-1}c_d\le\frac{m(m-1)}6+(m-1).             \tag{9}
\]

For odd `d` there is a better fixed-gap bound. Set
`F_d(n)=S_{n+d}-S_n` for `0<=n<=m-d`. Reflection gives
`F_d(m-d-n)=F_d(n)+t`; thus the numbers of zeros and `t`'s are equal.
Neighboring `F_d` values cannot both belong to `{0,t}` except at the unique
central occurrence of difference `t` in `D_d` (difference 0 is impossible).
The interval has `m-d+1` points, so this spacing and the equal counts give

\[
 c_d\le\left\lfloor\frac{m-d+3}{4}\right\rfloor\quad(d\text{ odd}). \tag{9a}
\]

A stronger *global* bound follows by combining pair-sum rigidity with the
permutation of increments. Let `k=max_x r(x)` and, for `m>=8`, let
`L=floor((m+4)/3)`. There are at most two indices `i` with
`v_i+v_{i+1}=0`, by (3). Occurrences of any prefix value are never adjacent,
and a gap of two requires such a zero adjacent-pair sum. Hence at most two
of the gaps in a fiber have length 2, and all others have length at least 3;
thus `k<=L`. Moreover `k<=R`: for a prefix value `x`, each occurrence before
the endpoint leads to a **distinct** next value in `A\{x}`, because the
increments are a permutation and `v_1` is their only zero. All but possibly
the last occurrence of `x` have such a successor. Consequently

\[
 C_2=\tfrac12\sum_x r(x)(r(x)-1)
 \le \tfrac{k}{2}(m-R)
 \le \tfrac{k}{2}(m-k)
 \le \tfrac{L(m-L)}{2}
 =\left(\tfrac19+o(1)\right)m^2.                          \tag{9b}
\]

A heavy-fiber argument improves the quadratic constant to one that is sharp
for the odd-lag relaxation in §5. For any integer `K>=1`, let
`H={x:r(x)>K}`, `h=|H|`, and `N=m+4+h(h-1)`. Then

\[
 C_2\le \frac{N^2}{16}+\frac{Km-m}{2}.                     \tag{9c}
\]

To prove this, list the `M=sum_{x in H}r(x)` prefix positions having values
in `H`, and let `k=max_{x in H}r(x)` (the empty case is immediate). At most
`h(h-1)` consecutive entries in this list can also be consecutive *time*
positions: each such transition is a distinct ordered pair of different
values of `H`, since nonzero increments are distinct. Let `b` be the number
of consecutive entries of the `H`-list carrying the same value. Their time
gaps are at least 3, apart from the at most two zero adjacent-pair sums proved
above. Counting gaps and using `b>=max(0,2k-M-1)` gives
`2M+delta<=N`, where `delta=max(0,2k-M)<=M`. Also

\[
 \sum_{x\in H}r(x)^2
 \le\frac{M^2+\delta^2}{2}
 \le\frac{(2M+\delta)^2}{8}\le\frac{N^2}{8}.
\]

The first inequality follows by bounding each `r(x)` by `M/2` when
`k<=M/2`, and otherwise isolating the largest fiber; the second uses
`delta<=M`. On the complement, `sum r(x)^2<=Km`. Since
`2C_2=sum r(x)^2-m`, this proves (9c). Taking `K=ceil(m^{2/3})` gives
`h<=m/K=O(m^{1/3})` and hence

\[
 C_2\le \tfrac1{16}m^2+O(m^{5/3}).                          \tag{9d}
\]

This is still `O(m^2)`, not the `O(m)` needed for a Poisson-like second
moment. It cannot be made subquadratic using only the properties in the
heavy-fiber proof: the reflected permutation in §5 has all odd Costas lags,
at most two zero adjacent-pair sums, and exactly `C2=m^2/16`, although it
fails the even lag 2.

Another exact (but asymptotically weak) restriction: for `m>=4`, `S_1` and
`S_{m-1}` are both 0, hence `R<=m-1`. If `R=m-1`, then necessarily
`m ≡ 4 (mod 8)`. To prove it, the multiplicities modulo `t` are symmetric
under negation by (7), so the missing residue must be `-S_t`, and `t` must
be even. Indeed if `t` is odd then the midpoint gives `S_t=0` or `t`,
creating another collision. If `t` is even, `2S_t=t`; symmetry of quotient
counts forces the missing residue into the coset `t/2`, and it is the one
not occupied by `S_t`, namely `-S_t`. Summing the prefix values gives both
`sum S_n=t+S_t` (all residues except `-S_t`, with an extra 0) and
`sum S_n=S_t+t*t*(t+1)/2` from paired increments. Thus `t*(t+1)/2` is odd,
so `t ≡ 2 (mod 4)`. For actual primes this matches the classical necessary
`p ≡ 5 (mod 8)` condition for a socialist prime; see
`/corpus/src/1603.04086/1603.04086.tex`.

For the actual factorial word there is an additional algebraic fact, **not
proved here from Costas and reflection**: for each gap `d`, the equation
`S_{n+d}=S_n` is the degree-`d` equation
`(n+1)...(n+d)=1` over `F_p`, so `c_d<=d`. A standard window Cauchy--Schwarz
argument yields, for every `1<=H<=m`,

\[
 H^2(m+2C_2)\le(m+H-1)\left(mH+\frac{H^3-H}{3}\right),
 \qquad C_2\le(1/\sqrt3+o(1))m^{3/2}.                      \tag{10}
\]

For completeness, take the `m+H-1` length-`H` integer windows intersected
with `[1,m]`. Each index lies in `H` windows and each pair at gap `d<H`
lies in `H-d`; apply Cauchy--Schwarz to each residue's window counts.
The exponent `3/2` was already obtained in the factorial literature:
Garaev--Luca--Shparlinski, `/corpus/src/math_0403422/math0403422.tex`,
Theorem `thm:AverValues` with `ell=1`. The stronger known factorial range
bound is `|A_p| >= (sqrt(2)+o(1)) sqrt(p)` in
`/corpus/src/2204.01153/2204.01153.tex`. Neither bound gives positive
factorial density, let alone the specified constant `1-1/e`.

## 4. New explicit extremal family for the weaker model

This construction proves that even *permutation + exact Wilson + all
zero-target bounds `c_d<=d`* give no positive-proportion upper deficit, and
no lower bound of order `m` on collision energy. It does **not** satisfy full
lag Costas.

Let `q=2r+1>=3` be any odd integer, set `t=2q`, `m=4q`, and let `c(k)` be
the unique representative of `k (mod q)` in `[-r,r]`. Set `S_0=0` and,
for `0<=k<q`, define the first half by

\[
 S_{2k+1}=[c(k)]_{2q},\qquad
 S_{2k+2}=q-c(k+1)+2q\,1_{c(k+1)<0}.                       \tag{11}
\]

The even terms in (11) are already in `[0,4q)`. Define `S_m=t` and
`S_{m-i}=(i+1)t-S_i (mod m)` for `1<=i<t`. Here `S_t=q`, and it satisfies
`2S_t=t=(t+1)t (mod m)`, so (7) holds also at the midpoint. Set
`v_i=S_i-S_{i-1}`. Subtracting adjacent instances of (7) gives
`v_{m+1-i}=v_i+t`, and `v_1=0`.

To prove `v` is a permutation, reduce the first-half prefixes modulo `t` and
write them as `x_i`. Their successive differences are

\[
 x_{2k+2}-x_{2k+1}=q-c(k+1)-c(k),\qquad
 x_{2k+3}-x_{2k+2}=2c(k+1)-q.                               \tag{12}
\]

The first expression, `0<=k<q`, takes every nonzero even residue mod `2q`
once, together with `q`: at the one wrap `c(k)=r,c(k+1)=-r` it is `q`,
and otherwise `c(k)` runs from `-r` to `r-1` and the values are
`2,4,...,2q-2`. The second expression, `0<=k<q-1`, takes every odd residue
except `q` once, since `c(k+1)` runs over all nonzero centered residues.
With `v_1=0`, the first `t` increments therefore form a transversal mod
`t`; their mirrors supply the other member of every `{a,a+t}` coset.
Hence `v` is a permutation of `Z_m`.

The image and energy are exact. The special values are 0 twice, `q` once at
the midpoint, `2q` once at the endpoint, and the missing value `3q`. For
each `1<=a<=r`, odd anchor positions and their mirrors yield

\[
 \{a,\ 2q-a,\ 2q+a,\ 4q-a\},
\]

and even anchor positions and their mirrors yield

\[
 \{q-a,\ q+a,\ 3q-a,\ 3q+a\}.
\]

These sets partition all remaining residues, so

\[
 R=m-1,\qquad C_2=1,\qquad c_{m-2}=1,\quad c_d=0\ (d\ne m-2). \tag{13}
\]

In particular every zero-target bound `c_d<=d` holds and `R/m -> 1`.
There are infinitely many prime moduli `p=m+1 ≡ 5 (mod 8)` by Dirichlet,
so the countermodel also exists on an infinite subsequence of the exact
factorial moduli. This is not a factorial construction.

Most importantly, it fails the requested full lag condition, already at
lag one. Directly from (11),

\[
 v_q=-1,\quad v_{q+1}=-q,\quad v_{q+2}=2q+1\pmod{4q},
\]

so `v_{q+1}-v_q=v_{q+2}-v_{q+1}=1-q`. The degree bound for **every**
nonzero block-sum target is not claimed and can also fail at gap 2. Thus
(11)--(13) do not refute any conclusion that genuinely uses full Costas.

## 5. Further complementary weakened models

1. For every `m=4r` with `r>=3`, set `t=2r`, `F(k)=1_{k>r}` and
   \[
   v_{2k-1}=k-1+tF(k),\qquad v_{2k}=t-k+tF(k)\quad(1<=k<=t).
   \]
   This is a normalized reflected permutation and satisfies Costas at
   **every odd lag**, yet `R=t+1` and `C2=r^2=m^2/16`. For an odd lag
   `h=2s+1`, the differences at odd/even starting positions are
   \[
   \begin{aligned}
   D^o_k&=t-2k-s+1+t(F(k+s)-F(k)), &1\le k\le t-s,\\
   D^e_k&=2k+s-t+t(F(k+s+1)-F(k)), &1\le k\le t-s-1.
   \end{aligned}
   \]
   They have opposite parity. Two terms within one family can agree only
   when their `k` indices differ by `r`; the allowed ranges then put both
   evaluations of each `F` on the same side of `r`, and the base terms
   differ by `t`, not 0. For the density, each adjacent pair sums to
   `t-1`, so `S_{2k}=k(t-1)` are `t` distinct values containing `t` but not
   0, while `S_{2k-1}=t(k-1+F(k))` takes only 0 and `t`; direct counting
   gives `C2=r^2`. The adjacent-pair sums in the other parity equal `t`
   except at `k=r`, where the sum is 0; hence there is exactly one zero
   adjacent-pair sum. It fails even lag 2: `v_3-v_1=v_5-v_3=1`.
   See also `Submission/CostasObstructions.md`, §4. A simpler, less
   constrained odd-lag family exists for every even `m=2t`: the Walecki word
   `v_{2k-1}=1-k`, `v_{2k}=k` has `S_{2k-1}=0`, `S_{2k}=k`, so `R=t+1`
   and `C2=binom(t,2)`. Reflection and permutation are immediate. For
   `h=2s+1`, the odd- and even-start differences are respectively
   `2k+s-1` and `-2k-s`; each is injective on its allowed range and the two
   sets have opposite parity. It fails lag 2 for `t>=3` and has `t-1` zero
   adjacent-pair sums, unlike the sharper family above.

2. For every odd prime `q>=5`, the word `v_i=3i(i-1) (mod q)` has
   **cyclic** full lag, because each nonzero-lag difference is an affine
   bijection of `i`. Its prefixes are `S_n=n^3-n`, and its range is exactly
   `(2q+chi(-3))/3`, hence density `2/3`. Indeed distinct `x,y` have equal
   cubic images iff `x^2+xy+y^2=1`. That conic has `N=q-chi(-3)` ordered
   points, `D=1+chi(3)` on the diagonal, and exactly `2D` further ordered
   pairs for which the third cubic root repeats. Thus
   `C2=(N-D)/2`, `C3=(N-3D)/6`, and no fiber has more than 3 points;
   inclusion-exclusion gives the range formula. Nevertheless this is
   **not** a full-model example: the modulus is odd, `v_1=v_q=0`, and its
   reflection shift is zero. It shows why even perfect two-point difference
   behavior without the required permutation/reflection cannot settle the
   factorial density.

`Submission/check_costas_extremal.py` verifies many finite instances of
(11)--(13) and the cubic formula; `Submission/check_costas_models.py`
checks the odd-lag family and the factorial window bound. Computation is
only a sanity check; the displayed arguments are the proofs of the infinite
families.

## 6. The actual factorial question

For an odd prime `p=m+1`, primitive `g`, and `v_i=log_g i`, all exact
assumptions hold: `(i+h)/i=1+h/i` is injective in `i` over `F_p`, and
`log_g(-i)=log_g(i)+t`. Also `S_n=log_g(n!)`, so the range in the exact model
is exactly the factorial residue range. Thus a proof that **all** exact
models have the prescribed limiting density along `m=p-1` would solve the
specified Erdős problem. A proof of Welch uniqueness alone would not do so:
it would identify every admissible word with the factorial example, while
leaving the factorial range asymptotic itself open. The work above supplies
no such asymptotic proof, and the explicit families with density 1, 1/2,
and 2/3 each fail at least one stated hypothesis. `Submission/Spec.lean` was
not modified.
