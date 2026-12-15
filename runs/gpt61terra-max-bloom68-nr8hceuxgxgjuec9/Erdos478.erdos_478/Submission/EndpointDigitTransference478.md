# Endpoint digits for Erdős 478: delayed arithmetic transference and its bottleneck

## Status

This does **not** prove or disprove Erdős 478.  It proves a power-sized
short-memory reduction, removes a growing set of multiplicative Fourier
modes from the remaining discrepancy, and gives two rigorous reasons why the
remaining transference cannot be obtained just from digit averaging or from
nestedness.  One of the obstructions is an explicitly specified, linearly
biased digit selector for the **actual** factorial sequence and its **actual**
delayed support.  There is no claim that this selector is the fixed digit 0.
No literature-wide novelty claim is made.  `Submission/Spec.lean` was not
modified.

Throughout, `p` is an odd prime, `N=p-1`, `q=1-1/p`,
`x_j=(j!)^{-1} in F_p^*` for `1<=j<=N`, `A_0=empty`, and
`w_n=q^(N-1-n)` for `1<=n<=N-1`.  We use the sampling estimate supplied in
the question, including its applicability to arbitrary nested sets and
bounded-variation weights.  In particular, its unnormalized error for these
weights is `O(p^(3/4) log^2 p)`.

## 1. Delaying the true past by a power of p

For `1<=L<N`, define

\[
 B_n=A_{\max(n-L,0)},\qquad
 R_n^{[L]}={\bf1}_{x_{n+1}\in B_n}.
\]

**Theorem 1.** For the actual inverse factorials,

\[
 \boxed{\displaystyle
 \sum_{n=1}^{N-1}w_n Z_n
 =\sum_{n=1}^{N-1}w_n\left(R_n^{[L]}-\frac{|B_n|}{p}\right)
  +O\!\left(p^{3/4}\log^2p+L^2+L\right).}                 \tag{1}
\]

Thus `L=floor(p^(3/8))` keeps the `O(p^(3/4) log^2 p)` error, and
`L=o(sqrt(p))` always gives an `o(p)` error.

**Proof.** If `R_n != R_n^[L]`, then `x_j=x_(n+1)` for some
`max(n-L,0)<j<=n`.  For a fixed gap `h=n+1-j`, the factorial recurrence
says

\[
 (j+1)(j+2)\cdots(j+h)=1\pmod p.
\]

This is a nonzero polynomial of degree `h` in `j`, so it has at most `h`
roots.  The number of exceptional `n` is at most
`sum_(h<=L) h = L(L+1)/2`.  Also `|A_n|-|B_n|<=L`, so
`sum_n w_n (|A_n|-|B_n|)/p<=L`.  Replace the candidate average in the
question by `|A_n|/p` using the stated sampling theorem.  These three
estimates give (1).  No independence or probabilistic filtration is used. □

Let `epsilon_j=1_{x_j notin A_(j-1)}`.  Each value in `B_n` has exactly one
first index, so the right side of (1) is exactly

\[
 \boxed{\displaystyle
 \mathcal B_{p,L}=\sum_{\substack{1\le j<m\le N\\m-j>L}}
 \epsilon_j q^{N-m}
 \left({\bf1}_{\prod_{k=j+1}^{m}k=1}-\frac1p\right).}     \tag{2}
\]

In particular, with `L=floor(p^(3/8))`, the proposed endpoint criterion is
equivalent to `B_(p,L)=o(p)`.  Additive orthogonality gives the explicit
arithmetic Fourier form

\[
 \mathcal B_{p,L}
 =\frac1p\sum_{a=1}^{p-1}e_p(-a)
  \sum_{\substack{1\le j<m\le N\\m-j>L}}
    \epsilon_j q^{N-m}
    e_p\!\left(a\prod_{k=j+1}^m k\right).                   \tag{3}
\]

The `epsilon_j` are true first-occurrence indicators, not independent
coefficients.  The gap is greater than `L`, and both the factorial product
and the order of the indices are essential.  Equation (3) is a precise
remaining estimate, not a proved bound.

## 2. A growing number of Fourier modes is already harmless

For a nested family `C_n subset F_p^*` with `|C_(n+1)\C_n|<=1`, put

\[
 c_{n,\chi}=\frac1N\sum_{a\in C_n}\overline{\chi(a)}.
\]

Let `T` be *any* set of `K>=1` nonprincipal multiplicative characters,
possibly chosen after seeing the whole factorial word and the sets `C_n`.
Put

\[
 H=\max\!\left(1,\left\lfloor\left(\frac{\sqrt p}{\log(2p)}\right)^{1/3}\right\rfloor\right).
\]

**Theorem 2.** Uniformly in all such choices,

\[
 \boxed{\displaystyle
 \left|\sum_{n=1}^{N-1}w_n\sum_{\chi\in T}
 c_{n,\chi}\chi(x_{n+1})\right|
 \ll p\sqrt{K/H}+KH.}                                      \tag{4}
\]

Hence every `K=o(p^(1/6)/(log p)^(1/3))` modes contribute `o(p)` even when
chosen adaptively.  The theorem holds for `C_n=A_n` and for the delayed
`C_n=B_n`.

**Proof.** Divide the `n`-range into consecutive blocks of length `H`,
with a possibly shorter last block.  For a fixed nonprincipal `chi`, let
`U_b=sum_(n in block b) chi(x_(n+1))`.  Expanding `|U_b|^2`, the diagonal
costs `O(p)`.  For two offsets at distance `d`, the correlation as the
block number varies is a character of a polynomial with `d` distinct
linear factors.  The Weil bound, completed over the interval of block
numbers, gives `O(d sqrt(p) log(2p))`.  Summing over offset pairs, and
bounding the last block trivially, yields

\[
 \sum_b |U_b|^2\ll p+H^3\sqrt p\log(2p)\ll p.             \tag{5}
\]

The factors are distinct since `H<p`, so the polynomial is not a power of
the order of `chi`.  Parseval gives

\[
 \sum_{\chi\ne1}|c_{n,\chi}|^2
 =\frac{|C_n|}{N}\left(1-\frac{|C_n|}{N}\right)\le\frac14. \tag{6}
\]

Freeze `c_(n,chi)` and `w_n` at the start of each block.  Since at most one
new element is inserted per time, the coefficient-freezing error is
`O(KH)`.  The total variation of `w` is at most 1; by (6), freezing the
weights costs `O(H sqrt(K))`.  Cauchy--Schwarz across blocks and characters,
using (5)--(6) and `O(p/H)` blocks, bounds the frozen main term by
`O(p sqrt(K/H))`.  This proves (4). □

For the true delayed support, multiplicative orthogonality gives the exact
identity

\[
 \mathcal B_{p,L}=
 \frac1N\sum_{\chi\ne1}\sum_{\substack{1\le j<m\le N\\m-j>L}}
 \epsilon_jq^{N-m}\chi(x_m/x_j)
 +\left(\frac1N-\frac1p\right)\sum_nw_n|B_n|.              \tag{7}
\]

The last term is `O(1)`.  Consequently (1), (4), and (7) reduce 478 to the
`o(p)` bound for the **remaining** characters after deleting any
`o(p^(1/6)/(log p)^(1/3))` of them.  Controlling one character at a time is
not a bound for that high-dimensional tail.

## 3. A true sign-masked balance and its weighted obstruction

For `2<=m<=N`, define

\[
 \begin{aligned}
 E_m&={\bf1}_{\exists j<m:\ j\equiv m\pmod2,\ x_j=x_m},\\
 O_m^\pm&={\bf1}_{\exists j<m:\ j\not\equiv m\pmod2,\ x_j=\pm x_m}.
 \end{aligned}
\]

Thus `R_(m-1)=E_m or O_m^+`; the minus target corresponds to digit 2
when `m>=3`, but only opposite-parity witnesses are used.  Wilson's
reflection gives the exact partial transference

\[
 \boxed{\displaystyle
 \sum_{m=2}^N(1-E_m)(O_m^+-O_m^-)
 =-\mathbf1_{-1\notin A_{N-1}}.}                            \tag{W1}
\]

**Proof.** Let `y_j=(-1)^j x_j` and let `T_m` indicate that `y_m` appeared
before time `m`.  Then `T_m=E_m or O_m^-`, so the summand in (W1) is
`R_(m-1)-T_m`.  Wilson implies `y_j=-1/x_(N-j)` for `0<=j<=N`, with
`x_0=1`.  The `y`-range for `j=1,...,N` therefore has the same size as the
`x`-range for `j=0,...,N-1`, which is `|A_(N-1)|` because `x_0=x_1=1`.
The difference between the two repeat counts is
`|A_(N-1)|-|A_N|=-1_{-1 notin A_(N-1)}`. □

The geometric weight required by 478 does not follow from (W1).  Set

\[
 D_m=|A_m|-|\{x_{N-m},x_{N-m+1},\ldots,x_{N-1}\}|.
\]

Since `D_m` is also the difference of the `x`- and `y`-prefix support
sizes, summation by parts gives the **exact** identity

\[
 \sum_{m=2}^N q^{N-m}(1-E_m)(O_m^+-O_m^-)
 =-D_N+\frac1p\sum_{m=2}^{N-1}q^{N-m-1}D_m.             \tag{W2}
\]

Here `D_N=1_{-1 notin A_(N-1)}`.  For `1<=m<N`, both supports have
between 1 and `m` values, so `|D_m|<=m-1`.  If `m>=N/2`, their index
intervals overlap and have only `N-m-1` indices on each unmatched side, so
also `|D_m|<=N-m-1`.  This yields only
`((1-e^(-1/2))^2+o(1))p`, not `o(p)`, for the absolute value in (W2).
In particular (W1) neither proves the weighted comparison nor compares the
full, unmasked digit-2 membership with digit 0.

The missing weighted balance is not a formal consequence of Wilson and the
usual fixed-gap singleton collision bounds.  For primes `p=1 mod 8`, write
`N=4r` with `r` even, let `iota^2=-1`, and choose `a_1=1`,
`a_(r/2)=iota`, and the other `r-2` values from distinct generic orbits
`{a,-a,a^(-1),-a^(-1)}`.  Let `pi` shift `1,...,r` by `r/2` cyclically.
Define an **artificial** word by

\[
 x_{2k-1}=a_k,\quad x_{2k}=-a_{\pi(k)},\quad x_0=1,\quad x_N=-1,\quad
 x_{N-j}=(-1)^{j+1}/x_j\quad(1\le j<2r).
\]

The midpoint is `-iota`, so the full word has Wilson's reflection, and
`x_1=x_(N-1)=1`.  Its repeated-pair gaps are `r-1`, `r+1`, `3r-3`,
`3r-2`, and `4r-2`, with at most `r/2` pairs at either of the first two
gaps and at most one at each other gap.  Hence it satisfies `c_h<=h` for
every gap.  For each generic orbit, the two first-half positions are
`u=2k-1` and `v=2pi(k)`; its contribution to `D_m` is exactly
`1_{max(u,v)<=m<N-min(u,v)}`.  These windows each have length at least
`r+1`, while the two exceptional orbits contribute only `O(1)` per `m`.
Thus the right side of (W2) is at least `(1/(16e)+o(1))p`, even though the
unweighted identity (W1) holds.  This word is not the factorial word; it
only rules out a deduction from the stated weakened hypotheses.

## 4. Actual delayed factorial supports have biased moving digits

Define the full field-valued digit set
`Delta_n={1-(n+1)!a:a in A_n}`.  The causal support update gives the exact
recurrence

\[
 \Delta_{n+1}=(n+2)\Delta_n-(n+1)\;\cup\;\{-(n+1)\}.       \tag{8a}
\]

In particular `0 in Delta_n` is the endpoint event `R_n`, whereas its
image `-(n+1)` is *always* present at time `n+1` because `x_(n+1)` is
included in `A_(n+1)`, whether or not it was already present.  A digit
shift that ignores this marked update is not an independence argument.

There is an immediate exact warning from the recurrence.  If
`n>=ceil(p/2)` and `d=p-n`, then `0<=d<=n` and

\[
 \frac{1-d}{(n+1)!}=\frac1{n!}=x_n\in A_n.                \tag{8}
\]

Thus this moving digit is always occupied.  The sampling theorem and
`|A_n|<=n` even give

\[
 \sum_{n=\lceil p/2\rceil}^{N-1}w_n
 \left(1-\frac{K_n}{n+1}\right)
 \ge \left(1-\frac{3}{2\sqrt e}\right)p+o(p).             \tag{9}
\]

The coefficient is about `0.090204`.  It is *not* a bias theorem for digit
0.  It shows that an exchangeability assertion for every moving candidate
is false for the real trajectory and real support.

More is true: the same difficulty survives a power-sized delay.  Take
`L=floor(p^(3/8))`.  For `n>=L+2`, define the integer residues

\[
 \begin{aligned}
 d_0(n)&=\left\langle1-\frac{(n+1)!}{(n-L)!}\right\rangle_p,\\
 d_1(n)&=\left\langle1-\frac{(n+1)!}{(n-L-1)!}\right\rangle_p,
 \end{aligned}                                             \tag{10}
\]

where `<.>_p` is the representative in `[0,p-1]`.  Select `d_0(n)` if it
is at most `n`, else select `d_1(n)` if it is at most `n`, else select 0;
select 0 also for `n<L+2`.  This rule is a deterministic function of
`p,n`: it does not inspect the set of first occurrences or query `A_n`.
Write the selected digit as `D_n`, and write
`K_n^[L]=|A_(max(n-L,0)) intersect P_n|`.

**Theorem 3.** For this explicitly specified selector and the true delayed
factorial support,

\[
 \boxed{\displaystyle
 \sum_{n=1}^{N-1}w_n\left(
 {\bf1}_{(1-D_n)x_{n+1}\in A_{\max(n-L,0)}}
 -\frac{K_n^{[L]}}{n+1}\right)
 \ge\left(\frac3e-1\right)p+o(p).}                         \tag{11}
\]

The same lower bound holds with the current support `A_n` and `K_n` in
place of the delayed ones.  Here `3/e-1=0.1036383235...>0`.

**Proof.** If `d_i(n)<=n`, its candidate is exactly

\[
 (1-d_i(n))x_{n+1}=x_{n-L-i}\in A_{n-L}\qquad(i=0,1).    \tag{12}
\]

Thus the selected candidate is certainly occupied whenever at least one of
these two digits is admissible.  We count such times using actual
finite-field arithmetic.  Set

\[
 G_0(X)=\prod_{r=0}^{L}(X+1-r),\qquad
 G_1(X)=(X-L)G_0(X).
\]

Their degrees are `L+1` and `L+2`.  For `(a,b)!=(0,0)`, the polynomial
`aG_0+bG_1+cX` has degree between 2 and `L+2<p`, for every `c in F_p`.
The additive Weil bound and interval completion therefore imply, uniformly
in intervals `I,J_0,J_1 subset {0,...,p-1}`,

\[
 \#\{n\in I:d_0(n)\in J_0,\ d_1(n)\in J_1\}
 =\frac{|I||J_0||J_1|}{p^2}
 +O\!\left((L+2)\sqrt p\log^3(2p)\right),                 \tag{13}
\]

where the natural polynomial definitions of the `d_i` are used on all of
`I`.  For (13), expand the two interval indicators in additive Fourier;
the `L^1` norm of each interval transform is `O(p log p)`.  The remaining
interval sum is `O((L+2)sqrt(p) log p)`.  With the chosen `L`, the error is
`O(p^(7/8) log^3 p)=o(p)`.  The estimate is uniform for every subinterval,
so partial summation also permits the weights `w_n`.

Partition `[0,1]` into a fixed number of short intervals.  On an index
interval with `n/p` between `a` and `b`, sandwich the condition
`d_i(n)<=n` using the fixed target intervals `[0,ap]` and `[0,bp]`.
Apply (13), first let `p->infinity`, and then refine the partition.  The
`O(L)` invalid initial indices are negligible.  This gives

\[
 \sum_n w_n{\bf1}_{\{d_0(n)\le n\;\text{or}\;d_1(n)\le n\}}
 =p\int_0^1e^{t-1}(2t-t^2)\,dt+o(p)
 =\left(\frac4e-1\right)p+o(p).                            \tag{14}
\]

By the sampling theorem applied to the nested delayed supports,

\[
 \sum_n w_n\frac{K_n^{[L]}}{n+1}
 =\sum_nw_n\frac{|A_{\max(n-L,0)}|}{p}
   +O(p^{3/4}\log^2p)
 \le\frac{p}{e}+o(p).                                     \tag{15}
\]

Combine (12)--(15), and use the nonnegativity of the selector's membership
on all other rows.  The current-support claim is identical, since the two
specified old values also belong to `A_n` and `|A_n|<=n`. □

The forced contribution in (11) does not establish a bias of zero: each
condition `d_i(n)=0` is the degree-`L+i+1` equation `G_i(n)=1`, and hence
holds for at most `L+i+1` values of `n`.  In particular the forced
occupied selected digit is nonzero on all but `O(L)=o(p)` admissible rows.
The selector may equal 0 on the other, non-admissible rows by its fallback
rule.  This theorem disproves uniform transference over deterministic digit
selectors, not the requested fixed-zero estimate.  The proof works more
generally for any `1<=L=o(sqrt(p)/log^3 p)`, for example a delay of
`floor(sqrt(p)/log^4 p)`.

There is also a fixed-`r` extension.  For each `i=0,...,r-1`, use
`d_i(n)=<1-(n+1)!/(n-L-i)!>_p` and select the first admissible digit, or 0
if none is admissible.  The polynomials have consecutive, distinct degrees
`L+1,...,L+r`; every nonzero linear combination plus a linear phase has
degree between 2 and `L+r`.  The same Fourier argument in `r` target
variables gives uniform box error
`O_r((L+r)sqrt(p) log^(r+1) p)=o(p)` for `L=floor(p^(3/8))`.  Consequently
this selector has discrepancy at least

\[
 \left(\int_0^1 e^{t-1}\big[(1-t)-(1-t)^r\big]dt\right)p+o(p).
\]

As fixed `r` increases, this positive constant increases to `1-2/e`.
Each guarantee still comes from actual indices at or before `n-L`, and the
forced digit equals 0 only `O_r(L)` times.

## 5. The high-frequency tail can be linear for actual factorial centers

The next example changes the past sets, **not** the center sequence
`x_(n+1)` or its exact factorial recurrence.  It shows why (4) and the
sampling theorem cannot be upgraded uniformly over nested past sets.

Let `M=N/2` and set `S={x_(M+1),...,x_N}`.  It has at most `M` elements
and contains 1, since `(p-2)!=1 mod p`.  Enumerate `S` with 1 first and let
`C_n` consist of its first `min(n,|S|)` elements.  Then `C_1={1}`,
`C_n` is nested, it gains at most one value per step, and for `n>=M`,
`C_n=S` contains every subsequent actual inverse factorial.  In fact the
true update rule `C_(n+1)=C_n union {x_(n+1)}` holds throughout that second
half.  It is not the true factorial past in the first half.

Applying the question's sampling theorem to these sets and splitting at
`M`,

\[
 \begin{aligned}
 &\sum_{n=1}^{N-1}w_n\left(
 {\bf1}_{x_{n+1}\in C_n}-\frac{|C_n\cap P_n|}{n+1}\right)\\
 &\quad\ge
 \left(1-\frac Mp\right)\sum_{n=M}^{N-1}w_n
 -\frac1p\sum_{n=1}^{M-1}nw_n
 -O(p^{3/4}\log^2p)\\
 &\quad=\left(\frac12-\frac1e\right)p+o(p).                \tag{16}
 \end{aligned}
\]

The coefficient is `0.1321205588...`.  For a delayed family
`C_(max(n-L,0))` the same lower bound holds for any `L=o(p)`, since it
contains the entire future set once `n>=M+L`.  Thus even true factorial
centers, correct initial value, unit-size nested growth, a long delay, and
all the stated candidate-averaging bounds do not give a uniform endpoint
estimate.  The early support here has been preloaded using the future;
this example is **not** a counterexample for the real `A_n`.

Moreover, Theorem 2 applies to this `C_n`.  After deleting any
`o(H)` multiplicative characters, the high-frequency remainder still has
real part at least `(1/2-1/e-o(1))p`.  A proof for the true supports must
therefore use the special causal identity
`A_(n+1)=A_n union {x_(n+1)}` from the beginning, or additional arithmetic
of the first-occurrence indicators, rather than a full-spectrum bound
uniform over nested sets.

## 6. Precise unresolved point and checks

The proved reductions leave the long-gap, first-occurrence correlation
(2), equivalently its high-character tail (7).  Neither the additive Weil
estimate for a bounded number of lagged digits nor the multiplicative
projection theorem controls it.  In particular, delay alone does not give
independence, and (11) shows that even highly equidistributed candidate
digits can be selected to hit the actual old support with linear bias.
No estimate `B_(p,L)=o(p)` is claimed.

`python Submission/check_endpoint_digit_478.py` verifies the recurrence,
all relevant finite membership identities, the short-gap counts, the
multiplicative Fourier expansion, the actual and synthetic sign identities,
both actual and artificial candidate statistics, and the selector at several
primes.  For example at `p=2003`,
`L=17`, the measured delayed-selector discrepancy divided by `p` is
`0.25099`; at `p=100003`, the weighted admissibility count divided by `p`
is `0.473297`, compared with its proved limit `4/e-1=0.471518`.  In the
synthetic Wilson model at `p=1009`, the masked sign sum is exactly zero
unweighted but is `0.08653p` with geometric weights.  These numerical
checks are consistency checks, not proofs of the limit or of 478.
