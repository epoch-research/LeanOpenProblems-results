# Dilation, averaging and the square-root barrier for Erdős 66

## Status and conventions

This is an investigation of a **conditional disproof strategy**, not a
proof or disproof of Erdős 66. No change has been made to `Spec.lean`.
Representations are ordered:

\[
 r_A(n)=\sum_{j=0}^n1_A(j)1_A(n-j),\qquad r_A(n)=0\ (n<0).
\]
We may use nonnegative integers; deleting or adding 0 makes no difference to
the asymptotic question. Assume, when explicitly stated, that

\[
 r_A(n)=c\log n+o(\log n),\qquad c>0. \tag{1}
\]

The principal conclusions are:

* A full block dilation does not average away the old error. At one residue
  it multiplies it by the block width, and its logarithmic coefficient is
  multiplied by that width.
* For a growing radix, **every** digit mask with the right block mean has a
  large finite-block error. A tilted Fourier argument below includes actual
  ordinary carries and works even when the radix and mask are chosen
  adaptively, including super-polynomial radices. This is a statement about
  the standalone tensor `q A + D`, not about arbitrary glued constructions.
* If widths grow monotonically in a literal variable-width stretching of
  `A`, the output cannot even have `r_B(n)=O(log n)`. A separate theorem
  rules out normally placed full-width copies of macroscopic pieces of `A`.
* For an arbitrary Boolean output made from increasingly long intervals, a
  Fejer-kernel argument makes the square-root error floor diverge. Intervals
  of length comparable to `log n` cannot carry a positive fraction of the
  Abel-weighted mass of an Erdős-66 set. This still permits slower growing
  intervals and errors between `sqrt(log n)` and `log n`.
* Normalizing a union of shifts gives a fractional average, not a Boolean
  set. The exact overlap correction, common-threshold bias, and the variance
  of independent rounding are all exhibited below.

The crucial unproved step in any general disproof remains a construction,
from (1), of **one** Boolean set with error `o(sqrt(log n))` against an
appropriately smooth fractional square. None is obtained here.

## 1. The floor also applies to slowly drifting smooth targets

The following self-contained version of the universal error floor is useful
when the fractional target is adapted to a slow bias rather than exactly
`d log n`.

**Smooth-target floor.** Let `g_n >= 0` be nondecreasing with
`g_n ~ d log n`, `d>0`. For every `B subset N`,

\[
 \liminf_{s\uparrow1}\frac{(1-s)\sum_{n\ge0}(r_B(n)-g_n)^2s^n}
 {\log(1/(1-s))}\ge d,                                      \tag{2}
\]
\[
 \limsup_{n\to\infty}\frac{|r_B(n)-g_n|}{\sqrt{\log n}}\ge\sqrt d.
                                                                  \tag{3}
\]
Thus it does not matter whether the smooth `g` is exactly `d log n` or a
smooth fractional square with a much larger, slowly varying `o(log n)`
drift. Eventual monotonicity suffices, after changing finitely many terms.

For completeness, put `F(z)=sum 1_B(n) z^n`, `G(z)=sum g_n z^n`,
`e_n=r_B(n)-g_n`, `T_s^2=sum e_n^2 s^n`, and
`L=log(1/(1-s))`. For `r=sqrt(s)`, monotonicity gives

\[
 |(1-z)G(z)|\le(1-r)G(r)=O(L),\quad |z|=r,
 \qquad \int_0^{2\pi}|G(re^{i\theta})|\,\frac{d\theta}{2\pi}=O(L^2).
\]
Parseval and the Boolean identity `1_B^2=1_B` yield

\[
 F(s)=\int |F(re^{i\theta})|^2\frac{d\theta}{2\pi}
       \le T_s+O(L^2).
\]
Also `G(s) <= F(s)^2+T_s/sqrt(1-s)`. With
`u=sqrt(1-s) T_s` and `(1-s)G(s) ~ d L`, solving the resulting quadratic
inequality gives `u >= sqrt(d L)(1+o(1))`, proving (2). If the limsup in
(3) were smaller than `sqrt(d)`, Abel averaging the pointwise upper bound
would contradict (2).

**Smoothness is essential.** For any Boolean `x_n=1_B(n)`, set
`b_n=x_n(1-2^{-n-2})`. This is genuinely non-Boolean when `B` is nonempty,
and for all `n`,

\[
 0\le r_B(n)-(b*b)(n)
 \le 2\sum_{j\ge0}2^{-j-2}=1.                              \tag{4}
\]
Here `b*b` carries the full irregularity of `r_B`; mere non-Boolean weights,
or even a logarithmic leading term conditional on (1), are not the
smooth-target hypothesis of the floor.

### A smooth fractional square with an arbitrarily slow-looking bias

A concrete countermodel to a *purely formal* smoothing argument is available.
Fix `c>0`, choose `K` sufficiently large, set `g_0=1`, and for `n>=1` put

\[
 \Delta g_n=\frac{c+1/\log\log(n+K)}{n+K},\qquad
 g_n=1+\sum_{j=1}^n\Delta g_j.                              \tag{5}
\]
The increments are positive and decreasing, `Delta g_1<1`, and

\[
 g_n=c\log n+(1+o(1))\frac{\log n}{\log\log n},
 \qquad \Delta g_n=O(1/n).                                  \tag{6}
\]
There is a single nonincreasing `b_n in [0,1]` with `b_n -> 0` and
`b*b=g` **exactly**. To see this, write `G(z)=sum g_n z^n` and

\[
 D(z)=1-(1-z)^2G(z).
\]
Its constant coefficient is 0, its linear coefficient is
`1-Delta g_1>0`, and its coefficient of `z^n` for `n>=2` is
`Delta g_{n-1}-Delta g_n >=0`. These coefficients sum to 1 because
`g_n=O(log n)`. The coefficients of
`C(z)=1-sqrt(1-D(z))` are nonnegative and sum to 1. Therefore

\[
 b_n=\sum_{j>n}[z^j]C(z),\quad
 B(z)=\frac{1-C(z)}{1-z},\quad B(z)^2=G(z).
\]
More generally, replace `1/log log(n+K)` in (5) by a bounded nonnegative
nonincreasing sequence tending to zero: its cumulative contribution is
`o(log n)` and can decay very slowly relative to `log n`.

For `e(n)=log n/log log n`, every probability kernel supported in
`0<=h<=alpha n`, with fixed `alpha<1`, satisfies

\[
 \sum_h w_h e(n-h)=(1+o(1))e(n).                           \tag{7}
\]
Thus normalized positive local averaging does not, by itself, turn an
arbitrary `o(log n)` bias into `o(sqrt(log n))`. This is an exact fractional
example, **not** a claim that a Boolean Erdős-66 set can have this bias.

## 2. Exact fixed-radix identities and digit parity

Let `D subset {0,...,q-1}`, `k=|D|`, and `B=q A+D`. Quotient and digit are
unique, and

\[
 F_B(z)=F_A(z^q)P_D(z),\qquad P_D(z)=\sum_{d\in D}z^d.
\]
For `0<=t<q`, define

\[
 L_t=(1_D*1_D)(t),\quad H_t=(1_D*1_D)(q+t),\quad R_t=L_t+H_t.
\]
The last term includes the carry, and exactly

\[
 \boxed{r_B(qn+t)=L_t r_A(n)+H_t r_A(n-1).}                 \tag{8}
\]
Here `R` is the cyclic **sum** convolution on `Z/qZ`, and
`sum_t R_t=k^2`.

For all digits `D=[0,q)`, (8) becomes

\[
 r_B(qn+t)=(t+1)r_A(n)+(q-1-t)r_A(n-1).                   \tag{9}
\]
For fixed `q`, (1) gives coefficient `qc`, not `c`. At the last residue,
`r_B(qn+q-1)=q r_A(n)` exactly. By the floor for `A`, for every fixed `q`

\[
 \limsup_N\frac{|r_B(N)-qc\log N|}{\sqrt{\log N}}
 \ge q\sqrt c=\sqrt q\,\sqrt{qc}.                           \tag{10}
\]
The error is amplified relative to the new universal floor. The same
endpoint identity holds against a block-repeated fractional `b`:
`r_B(qn+q-1)-(b^{(q)}*b^{(q)})(qn+q-1)=q(r_A-b*b)(n)`. It remains true
if a different full width is chosen at each `n`, as an identity for the
corresponding standalone transformed set. If all `n` are retained, the
forced bad subsequence for `A` cannot be averaged away by choosing `q`.
In fact `q_n -> infinity` also makes the endpoint itself larger than any
fixed multiple of `log(q_n n)`, since

\[
 \frac{q_n r_A(n)}{\log(q_n(n+1))}
 \sim c\frac{q_n\log n}{\log q_n+\log n}\longrightarrow\infty. \tag{11}
\]

For fixed `q` and a proper nonempty digit set, (1) and (8) give limiting
coefficient `c R_t` on residue `t`; these coefficients cannot all agree.
Indeed if `R` were constant, Fourier transformation on `Z/qZ` would give
`hat(1_D)(chi)^2=0` at every nontrivial character, so `1_D` would be
constant. In particular, thinning the digits to `k ~ sqrt(q)` keeps the
**mean** multiplier `lambda=k^2/q` bounded but does not give pointwise
flatness.

Diagonals make this quantitative. For every modulus, even or odd,

\[
 R_t\equiv \#\{d\in D:2d\equiv t\pmod q\}\pmod 2.         \tag{12}
\]
At most `k` residues can have odd `R_t`. If `q -> infinity` and
`lambda -> 1`, then `k/q -> 0`; on at least `q-k` residues `R_t` is even
and hence differs from 1 by at least 1. With `r_A(n),r_A(n-1)~c log n`,
those residues have error at least `(c-o(1)) log n` relative to
`c lambda log n`.

There is also a general finite cyclic mean-square bound:

\[
 \frac1q\sum_t(R_t-\lambda)^2\ge
 \lambda\left(1-\frac{k}{q}\right)^2\frac{q}{q-1}.          \tag{13}
\]
It follows from `hat R=hat(1_D)^2`, Parseval, and Cauchy--Schwarz over the
`q-1` nontrivial characters. If `lambda=O(1)` and `D` is nonempty and
proper, the exact carry formula also yields the pointwise spread

\[
 \max_t r_B(qn+t)-\min_t r_B(qn+t)
 \ge \min(a,b)-\lambda|a-b|=(c-o(1))\log n,                \tag{14}
\]
where `a=r_A(n)` and `b=r_A(n-1)`. Choose residues minimizing and maximizing
`R`; their integer values differ by at least 1 and `min R<=lambda`. The
variation of any `d log(qn+t)` target across the block is only `O(1/n)`.

## 3. A growing-radix finite-block obstruction, including carries

The following stronger result does not require `lambda=O(1)`, and permits
`q` and `D` to depend on `n` and on all information about `A`.

**Theorem.** Assume (1). Let `q_n -> infinity`,
`D_n subset [0,q_n)`, `k_n=|D_n|`, and `B_n=q_n A+D_n`. Fix `d>0`, put
`H_n=d log(q_n n)`, and assume the block mean is calibrated:

\[
 \lambda_n=\frac{k_n^2}{q_n}\sim\frac{H_n}{r_A(n)}.
                                                                  \tag{15}
\]
Then

\[
 \boxed{\left(\frac1{q_n}\sum_{t=0}^{q_n-1}
  |r_{B_n}(q_n n+t)-H_n|^2\right)^{1/2}
 \ge (1-o(1))\sqrt{c d\,\log n\,\log(q_n n)}.}             \tag{16}
\]
Condition (15) is necessary if the whole block has
`r_{B_n}(q_n n+t)=d log(q_n n+t)+o(log(q_n n))` uniformly: the exact mean
is between `min(r_A(n),r_A(n-1)) lambda_n` and the corresponding maximum.
If `log q_n=O(log n)`, (16) actually prevents uniform `o(log(q_n n))`
error. If `log q_n/log n -> infinity`, the relative error lower bound can
be `o(log(q_n n))`, so no such stronger claim is made; nevertheless it is
larger than `sqrt(log(q_n n))` by a factor tending to infinity.

The same proof works for a smooth fractional-square target `g` with
`g_m~d log m` and `g_{m+1}-g_m=O(1/m)`, using `H_n=g_{q_n n}`. Its
variation across the block is `O(1/n)`. In particular, the slow-drift
fractional target (5) is covered.

**Proof, with carry.** For one radix, abbreviate `a=r_A(n)>0`,
`b=r_A(n-1)>0`, `T_t=aL_t+bH_t`, and

\[
 \rho=(b/a)^{1/q},\qquad \zeta_j=e^{2\pi i j/q},\quad 0\le j<q.
\]
Because `rho^q=b/a`, the ordinary carry is absorbed exactly:

\[
 \sum_{t<q}T_t\rho^t\zeta_j^t=aP_D(\rho\zeta_j)^2.         \tag{17}
\]
For any `H>=0`, discrete Parseval and the triangle and Cauchy inequalities
give the exact finite estimate

\[
 a\sum_{d\in D}\rho^{2d}
 \le H K(q,\rho)+\left(\sum_{t<q}\rho^{2t}(T_t-H)^2\right)^{1/2},
 \quad
 K(q,\rho)=\frac1q\sum_{j<q}\left|\sum_{t<q}\rho^t\zeta_j^t\right|.
                                                                  \tag{18}
\]
For `b/a -> 1`, uniformly in `t<q` and `d<q`, `rho^t,rho^d=1+o(1)`.
The geometric sum at `j=0` is `q(1+o(1))`; at nonzero `j` its numerator
is `1-b/a`, and summing the reciprocal denominators gives

\[
 K(q,\rho)\le 1+o(1)+O(|1-b/a|\log(2q)).                  \tag{19}
\]
Under (15), `H/a=O(1+log q)` and

\[
 \frac{k}{q}=\sqrt{\lambda/q}
   =O\!\left(\sqrt{\frac{1+\log q}{q}}\right),\qquad
 \frac{H K(q,\rho)}{a k}=o(1).
\]
Consequently (18) gives block RMS at least
`(1-o(1)) a k/sqrt(q)=(1-o(1))sqrt(a H)`, proving (16).
The square on the Fourier side is a genuine complex square, not a
carry-free assertion. The Boolean diagonal supplies `sum rho^(2d)`.

This theorem concerns the individual global sets `B_n=q_n A+D_n`. If one
pastes finite pieces with different radices into a single set, cross-piece
convolutions and deletions change (8); (16) cannot simply be applied to the
pasted set. They would have to be controlled separately.

### A tensor of two copies of `A`

Take `D_q=A intersect [0,q)`. The no-carry endpoint gives

\[
 r_{qA+D_q}(qn+q-1)=r_A(q-1)r_A(n)
  \sim c^2\log q\log n.                                    \tag{20}
\]
As both `q,n -> infinity`, the right side divided by `log(qn)` tends to
infinity. Thus this ordinary-base tensor cannot preserve a logarithmic mean.
Coordinatewise products in an abstract product group factor similarly, but
encoding them in integers always requires the carry terms in (8).

## 4. Variable full blocks: density and nonnegative cross terms

### Literal stretching by increasing widths

Let positive integers `q_i` be nondecreasing and tend to infinity, and set

\[
 f(0)=0,\quad f(i)=\sum_{j<i}q_j,\quad
 B=\bigcup_{a\in A}[f(a),f(a)+q_a-1].                       \tag{21}
\]
There is generally **no** formula involving only `r_A(n)`: `f(a)+f(b)`
depends on the pair, not just `a+b`. The exact formula is

\[
 r_B(N)=\sum_{a,b\in A}\tau_{q_a,q_b}(N-f(a)-f(b)),         \tag{22}
\]
where

\[
 \tau_{u,v}(t)=(t+1)_+-(t-u+1)_+-(t-v+1)_+ +(t-u-v+1)_+.
\]
Every summand is nonnegative, and `sum_t tau_{u,v}(t)=uv`.

**Theorem.** If (1) holds and the `q_i` in (21) are nondecreasing and
unbounded, then `r_B(N)` is not `O(log N)`. In particular, this form of
blockwise growing `q` cannot produce an Erdős-66 set.

Proof. From (1), `F_A(e^{-t})~sqrt(c/t) sqrt(log(1/t))`. A standard
Laplace Tauberian theorem, with `Gamma(3/2)=sqrt(pi)/2`, gives

\[
 |A\cap[0,x]|\sim2\sqrt{c/\pi}\sqrt{x\log x},               \tag{23}
\]
so `|A intersect [x,2x)|` is a positive constant times
`sqrt(x log x)`, asymptotically. In fact, this macroscopic lower bound is
the only property of `A` used below. Suppose instead that
`r_B(N)<=C log(N+2)`. For each `a in A`, its full interval contributes
`q_a` ordered pairs at `N=2f(a)+q_a-1`, and monotonicity gives

\[
 q_a\le C\log(2f(a)+q_a+1)
      \le C\log((2a+1)q_a+1).
\]
Absorbing `C log(q_a+1)` shows `q_a=O(log(a+2))`. Since `A` meets every
large `[x,2x)`, monotonicity implies `q_x=O(log x)` for all large `x`.
Infinitely many dyadic `x` satisfy `q_{2x}<=2q_x`; otherwise `q_x` would
grow at least linearly along the dyadics. On such a sequence put
`X=f(2x)<=4x q_x`. The `A`-blocks with indices in `[x,2x)` give

\[
 |B\cap[0,X)|\gg q_x\sqrt{x\log x}.
\]
On the other hand, all pairs from `B intersect [0,X)` sum below `2X`, so
`|B intersect [0,X)|^2 <= sum_{N<2X}r_B(N) = O(X log X)`.
Using `q_x=O(log x)` and `X<=4xq_x` forces `q_x=O(1)` on that sequence,
contradicting `q_x -> infinity`. No estimate of uncontrolled cross terms
was assumed.

This theorem uses monotonicity. If `q_i` is allowed to be enormous at
indices outside `A`, it can insert long empty gaps and the density argument
above no longer applies. The long-run floor in Section 5 still applies when
the widths at all occupied indices tend to infinity.

### Full macroscopic pieces cannot be hidden at natural offsets

Fix `0<=u<v`. For `M_j -> infinity`, let `A_j` be `A intersect
[uM_j,vM_j)`, shifted down into `[0,(v-u)M_j+O(1))`. By (23), there is a
constant `kappa>0` and an `n_j` in the range of its sums such that
`r_{A_j}(n_j)>=kappa log M_j`: average its `|A_j|^2` ordered pairs over
`2(v-u)M_j+O(1)` possible sums. If a set `B` contains

\[
 s_j+q_j A_j+[0,q_j),\qquad q_j\to\infty,
\]
then at `N_j=2s_j+q_j n_j+q_j-1`, nonnegative overlap gives

\[
 r_B(N_j)\ge q_j r_{A_j}(n_j)\ge\kappa q_j\log M_j.       \tag{24}
\]
Thus `r_B=O(log N)` is impossible when the offsets obey, for some fixed
`K`, `s_j <= (q_j M_j)^K`. More generally, such a logarithmic upper bound
would require `2s_j+C_0 q_j M_j+2 >= M_j^{kappa' q_j}` for some fixed
`C_0,kappa'>0`. Arbitrarily enormous placements are not excluded by this
argument alone; their interactions and possible gaps must then be analyzed.

### Unions and overlap

For any locally finite family of sets `C_j`, let
`m(n)=sum_j 1_{C_j}(n)`, `y(n)=1_{union C_j}(n)`, `h=m-y>=0`. Then

\[
 \boxed{m*m=y*y+2(y*h)+h*h.}                                \tag{25}
\]
The subtractions required to turn a multiset into a union are dictated by
actual nonnegative overlaps; they are not arbitrary signed correction
terms. If the `C_j` are disjoint, `r_union=sum_j r_{C_j}+2 sum_{i<j}
1_{C_i}*1_{C_j}`. In particular, if a hypothetical output has coefficient
`d` and contains pairwise disjoint full infinite pieces
`C_j=s_j+q_j A+D_j`, averaging over a common finite period for the first
`J` pieces yields

\[
 d\ge c\sum_{j=1}^J\frac{|D_j|^2}{q_j}.                     \tag{26}
\]
Thus infinitely many disjoint copies with a uniformly positive mean
multiplier cannot be added without inflating the output mean. Without
pairwise disjointness one cannot sum their representation functions; use
(25) instead.

## 5. Long intervals amplify the Boolean floor

Let `g_n` satisfy the hypotheses of Section 1. Write `ell(x)` for the
length of the maximal consecutive run of `B` containing `x` (infinite runs
are allowed). For a fixed integer `Q>=1`, suppose every sufficiently late
member of `B` lies in a run of length at least `Q`. Set

\[
 V_Q=1+2\sum_{h=1}^{Q-1}(1-h/Q)^2=\frac{2Q^2+1}{3Q}.       \tag{27}
\]
Then

\[
 \limsup_{n\to\infty}\frac{|r_B(n)-g_n|}{\sqrt{\log n}}
 \ge\sqrt{dV_Q}.                                            \tag{28}
\]
If the run lengths tend to infinity along members of `B`, the limsup in
(28) is **infinite**. This holds for (21) with arbitrary, not necessarily
monotone, `q_i -> infinity`.

For the proof, it suffices to consider `r_B-g=o(log n)`; otherwise the
limsup in (28) is already infinite. Then `F(s)~sqrt(dL/(1-s))`. Let
`W_Q(theta)=sum_{|h|<Q}(1-|h|/Q)e^{ih theta}>=0`, for which
`||W_Q||_2^2=V_Q`. For a run of length at least `Q`, and `h<Q`, its last
`h` terms contribute at most an `h/Q` fraction of its `s`-weighted mass.
Hence the Fourier coefficient

\[
 \sum_n1_B(n)1_B(n+h)s^{n+h/2}
 \ge (1-h/Q+o(1))F(s).
\]
Consequently

\[
 \int W_Q |F(\sqrt s e^{i\theta})|^2\,\frac{d\theta}{2\pi}
 \ge (V_Q+o(1))F(s).
\]
The same integral is at most `sqrt(V_Q) T_s+Q O(L^2)` because
`|F^2|=|F|^2`. Thus
`liminf (1-s)T_s^2/L >= d V_Q`, which implies (28). Taking all fixed `Q`
proves the diverging floor.

There is a useful **logarithmic threshold**. If `r_B(n)=g_n+o(log n)`,
then for every `delta>0`, with `s=e^{-1/N}`,

\[
 \frac{\sum_{x\in B:\,\ell(x)\ge\delta\log N}s^x}
      {\sum_{x\in B}s^x}\longrightarrow0.                   \tag{29}
\]
Indeed take `Q=floor(delta log N)` in the same Fejer argument, keeping only
the mass in runs of length at least `Q`. Here `V_Q~2Q/3`,
`s^{Q/2}->1`, `F(s)~sqrt(dN log N)`, and
`sqrt(1-s)T_s=o(log N)`; the target integral is still at most
`Q O((log N)^2)`. Thus a positive mass fraction in runs of length
`Omega(log N)` would force a positive-constant `log N` error.
Individually, a run `[a,a+ell)` has
`r_B(2a+ell-1)>=ell`, so the upper logarithmic bound also gives
`ell <= (d+o(1))log a`. Neither (28) nor (29) excludes intervals growing
strictly slower than `log N`: for example, a floor of order `log^(3/4) N`
is still `o(log N)`.

## 6. Averaging, overlap, thresholds and rounding

For a finite set of shifts `D`, write `k=|D|`,
`m=1_A*1_D`, `y=1_{A+D}`, and `p=m/k`. Then `0<=p<=1` and

\[
 p*p=\frac1{k^2}(r_A*(1_D*1_D)).                            \tag{30}
\]
This is an actual positive average of the old representation counts, but
`p` is fractional. The Boolean union has the overlap correction (25), and
`m<=k y` implies

\[
 \frac1{k^2}(m*m)(n)\le r_{A+D}(n)\le(m*m)(n).              \tag{31}
\]
For fixed `D`, (1) only puts its potential logarithmic coefficient between
`c` and `k^2 c`; it does not prove that such a coefficient exists. There
is no justified division of the indicator of a union by `k`.

Nor does a common random threshold round `p*p` correctly. If `U` is uniform
on `[0,1]` and `Y_n=1_{U<p_n}`, then

\[
 \mathbb E\,r_Y(N)=\sum_{i+j=N}\min(p_i,p_j)
 \ge\sum_{i+j=N}p_i p_j.                                   \tag{32}
\]
For a nonincreasing fractional witness with `p_n -> 0`, each fixed
positive threshold gives a finite set; for the positive witness of
Section 1, threshold zero gives all integers. In the canonical square-root
profile the expectation in (32) is at least `(N+1)p_N`, of order
`sqrt(N log N)`, much larger than `log N`.

For independent Bernoulli rounding `Z_i~Bernoulli(p_i)`, disjoint
unordered pairs at a fixed `N` give the exact formulas

\[
 \begin{aligned}
 \mathbb E r_Z(N)&=(p*p)(N)+1_{2\mid N}p_{N/2}(1-p_{N/2}),\\
 \operatorname{Var}r_Z(N)&=4\sum_{i<N-i}
   p_i p_{N-i}(1-p_i p_{N-i})
   +1_{2\mid N}p_{N/2}(1-p_{N/2}).
 \end{aligned}                                               \tag{33}
\]
If `p_n->0` and `(p*p)(N)~d log N`, the variance is
`(2d+o(1))log N`; the bounded independent pair summands even satisfy a
central limit theorem at each fixed output index tending to infinity.
Thus independent rounding does not give `o(sqrt(log N))` error in
probability. Counts at different `N` are correlated; no independence
across output indices is asserted.

Independent global thresholds for **two** colors would have the right
cross-convolution expectation, but they do not produce a single square.
For `B=2S union (2T+1)` the exact identities are

\[
 r_B(2n)=r_S(n)+r_T(n-1),\qquad
 r_B(2n+1)=2(1_S*1_T)(n).                                  \tag{34}
\]
The unwanted self terms remain nonnegative on the even residues.

Finally, an illustrative scale calculation is not a smoothing theorem.
If one could prove a normalized error bound `epsilon(n) log n / sqrt(q)`
from an input error bounded by `epsilon(n) log n`, with comparable
input/output logarithms, for that bound itself to certify `o(sqrt(log n))`
one would need `q >> epsilon(n)^2 log n`. Even the additional restriction
`q=o(log n)` for a positive-mass long-run construction would not by itself contradict
`epsilon(n)->0`: for `epsilon=1/log log n`, one can take, for example,
`q=log n/log log n`. But (7), (25), (32), and (33) show why that putative
gain is not supplied by the hypothesis or by naive Boolean rounding. For
full dilation the endpoint error is instead multiplied by `q`.

## 7. Finite checks

`python3 Submission/check_dilation_smoothing.py` independently checks:

* 196,608 exact digit/carry coefficients; 40,830 cyclic parity residues;
  4,072 exact finite cyclic variance inequalities;
* 3,120 exact union-overlap coefficients and 22,032 variable-width block
  coefficients, plus 224 exact Fejer overlap inequalities;
* 288 numerical tilted-Fourier identities, 6,012 further numerical tilted
  bounds over all small nonempty digit masks, 40 exact rational coefficients
  of the concave fractional-square construction, and 4,608 exact two-color
  parity-lift coefficients;
* an exact Bernoulli example with `E r=43/60`, fractional square `127/240`,
  diagonal bias `3/16`, and variance `727/720`;
* with `q=9`, `D={0,4,7}`, `r_A(20)=21`, `r_A(19)=20`, the nine actual
  block counts are `[21,0,40,0,42,20,0,42,21]`, including carry;
* for `e(n)=log n/log log n`, the triangular average of width `q=10^5`
  at `n=10^6` is `0.995228752684 e(n)`.

The checks test finite identities and examples; they are not a proof of an
asymptotic contradiction or of the existence of an Erdős-66 set.
