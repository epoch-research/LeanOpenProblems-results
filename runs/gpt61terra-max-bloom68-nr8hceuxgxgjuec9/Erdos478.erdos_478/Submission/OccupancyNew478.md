# Factorial occupancy: a stable spectral filter, cumulant errors, and a joint obstruction

## Outcome and scope

For an odd prime `p` put `q=p-1`, `f_n=n! (mod p)`, and

\[
 A_p=\{f_n:1\le n\le q\},\qquad S_p=|A_p|.
\]

**I did not prove or disprove** `S_p/p -> 1-1/e`, and I did not find an
all-prime numerical positive-proportion bound or an infinite fixed-ε
counterexample for the **actual factorial support**. In particular, the
synthetic words below are not factorials and do not establish either.

There are, however, the following rigorous results.

1. For every odd prime there is an **unconditional, one-sided relative
   estimate** for `S_p` by an explicit linear combination of the first
   `O_ε(p^(1/3))` factorial collision moments: its value `L` satisfies
   `(1-ε)S_p <= L <= S_p`. The filter is minimax-optimal for its
   continuous one-sided polynomial class, and its binomial-basis
   coefficient norm is bounded independently of `p` for fixed ε. The full
   formula and constants are in
   §2. This is a genuine all-prime support estimate, but **not a numerical
   density bound**: no available result evaluates its growing family of
   high-order collision counts to the needed precision.
2. There is a separate, all-prime fixed discrepancy of at least
   `2e^(-2)(1-e^(-2)) = 0.2340392886...` from the independent Bernoulli
   law for the four *missing-residue indicators* at
   `a,-a,a^(-1),-a^(-1)`. This is a **joint support statistic**, not a
   fixed deviation of `S_p/p`. It follows from the already-known Wilson
   reflection and does not settle the scalar question.
3. Exact inclusion–exclusion and an auxiliary killed Markov chain quantify
   the smoothing and truncation errors. A universal zero-free radius for
   the factorial-cumulant generating polynomial is of order `log M/M`
   when the largest fibre is at most `M`; that order is sharp for general
   histograms. Thus merely knowing that the value at `-1` is positive
   does not justify summing the cumulant Taylor series there.
4. For each fixed `0<ζ<1/2`, there is an **infinite synthetic prime-indexed
   family** with the true Wilson reflection, endpoints and midpoint,
   every gap bound `c_d<=d`, interval collision energy `O(|I|)`, all-interval
   nonprincipal character sums `O(sqrt(|I| log p))`, and the correct
   Poisson second collision moment,
   but support density tending to `1-ζ`. Its third moment diverges and its
   generating polynomial has zeros forcing the cumulant-series radius to
   tend to zero. In fact support limits
   fill the sharp interval `[1/2,1]` under these synthetic constraints and
   `C_2/q -> 1/2`. This is a rigorous **nonimplication theorem**, not a
   random prediction or an actual-factorial fixed-ε family. The construction
   does not impose the ordered factorial multipliers or full modular Costas
   property. See §6.

The elementary Chebyshev approximation uses `c_d<=d` only to set the fibre
cutoff. It does not overcome the known weakness of that bound for
**evaluating** the moments. The character and joint-statistic observations
also do not prove a scalar limit. No claim of literature-wide novelty is
made. The literature check was limited to the local `/corpus` and existing
workspace reports. `Submission/Spec.lean` was not edited.

## 1. Exact occupancy and collision notation

For `a in F_p^*` let

\[
 r(a)=\#\{1\le n\le q:f_n=a\},\qquad
 C_j=\sum_{a\in\mathbb F_p^*}\binom{r(a)}j,\qquad
 \mu_j=C_j/q.
\]

Here `C_0=q`, `C_1=q`, `mu_0=mu_1=1`, and
`q-S_p=#{a:r(a)=0}`. In terms of the actual ordered factors, for `j>=1`,

\[
 C_j=\sum_{1\le i_1<\cdots<i_j\le q}
       \prod_{\ell=2}^j
       \mathbf1_{\prod_{t=i_1+1}^{i_\ell}t\equiv1\ (\bmod p)}. \tag{1.1}
\]

Thus these are genuine higher factorial-product correlations, not
independent sampling probabilities. The target `S_p/p` and `S_p/q` differ
by at most `1/p`.

Define the real symmetric `q` by `q` collision matrix

\[
 C_{ij}=\mathbf1_{f_i=f_j}.
\]

Writing `B_(i,a)=1_{f_i=a}`, we have `C=BB^t` and
`B^tB=diag(r(a))`. Therefore the eigenvalues of `C` are the `q` numbers
`r(a)` including zeros, and

\[
 \operatorname{rank}C=S_p,\quad
 \operatorname{tr}\binom Cj=C_j\quad(j\ge1),\quad
 \operatorname{tr}I=C_0=q.                                  \tag{1.2}
\]

The trace identity uses the polynomial `binom(x,j)` and is an ordinary
real/integer identity, not an equality merely modulo `p`.

For a data-free all-prime baseline, the previously derived incidence
bound gives `S_p >> p^(8/15)`; Wilson's duplicate gives `S_p<=p-2` for
`p>=5`. The lower bound uses more than the gap estimates and is still
sublinear. Briefly, let `A=A_p`, `k=|A|`, and let `R(z)` count
`(b,x) in A x A^(-1)` with `b^2 x+b=z`. The `q-1` actual consecutive
factorial triples give distinct pairs with `z in A`, so Cauchy gives
`(q-1)^2<=k sum_z R(z)^2`. Equality of two representations is an
incidence on `A^(-1) x A^(-1)` with the lines
`y=(b/c)^2 x+(b-c)/c^2`; off the diagonal each line has multiplicity at
most two. The Stevens–de Zeeuw Cartesian-incidence theorem gives
`sum_z R(z)^2 << k^(11/4)` when `k^3` is a sufficiently small multiple of
`p^2`; otherwise `k >> p^(2/3)`. Thus `k >> p^(8/15)`. This is the
argument already recorded in `Submission/IndependentIncidenceResultants.md`,
not a new claim and not a positive-density estimate.

## 2. An unconditional all-prime relative support estimate

### 2.1 The filter and the explicit cutoff

Let `M>=2` be **any known integer upper bound** for all `r(a)` and let
`T_d` be the Chebyshev polynomial of the first kind. For `d>=1` set

\[
 u_0=\frac{M+1}{M-1},\quad D=T_d(u_0),\quad
 Q_{d,M}(x)=\frac{1+T_d\bigl((M+1-2x)/(M-1)\bigr)}{1+D},\quad
 \eta=\frac{2}{1+D}.                                         \tag{2.1}
\]

`D>1`. Since the argument of `T_d` lies in `[-1,1]` for `1<=x<=M`,

\[
 Q_{d,M}(0)=1,\qquad 0\le Q_{d,M}(x)\le\eta\quad(1\le x\le M).
                                                                    \tag{2.2}
\]

Expand in the binomial basis, explicitly by finite differences:

\[
 Q_{d,M}(x)=\sum_{j=0}^{d}b_j\binom{x}{j},\qquad
 b_j=\Delta^jQ_{d,M}(0)
    =\sum_{h=0}^j(-1)^{j-h}\binom jh Q_{d,M}(h).              \tag{2.3}
\]

In particular `b_0=1` and each `b_j` is an explicitly computable rational
number. Define

\[
 \boxed{\displaystyle L_{p,d,M}:=-\sum_{j=1}^{d}b_j C_j.}     \tag{2.4}
\]

**Theorem 1 (all primes).** With the preceding definitions,

\[
 \boxed{\displaystyle
   (1-\eta)S_p\le L_{p,d,M}\le S_p.}                        \tag{2.5}
\]

*Proof.* By (1.2)–(2.3),

\[
 L_{p,d,M}=q-\operatorname{tr}Q_{d,M}(C)
           =\sum_{a:r(a)>0}\bigl(1-Q_{d,M}(r(a))\bigr).
\]

Every summand lies in `[1-eta,1]` by (2.2). □

For even `d=2h`, the identity `T_(2h)=2T_h^2-1` yields the particularly
concrete positive-semidefinite version

\[
 Q_{2h,M}(x)=\left(
 \frac{T_h((M+1-2x)/(M-1))}{T_h(u_0)}\right)^2,\qquad
 q-L_{p,2h,M}=\left\|
 \frac{T_h\!\left(((M+1)I-2C)/(M-1)\right)}{T_h(u_0)}
 \right\|_F^2.                                                \tag{2.6}
\]

The polynomial in the norm has argument `((M+1)I-2C)/(M-1)`; equivalently
apply the scalar polynomial in (2.6) to the matrix `C`.

A valid explicit factorial cutoff, requiring no knowledge of the fibres, is

\[
 H=\left\lceil(3(q-1))^{1/3}\right\rceil,\qquad
 M=\max\!\left(2,\,\min\!\left(q,\left\lfloor
      1+\frac{q-1}{H}+\frac{H^2-1}{6}\right\rfloor\right)\right). \tag{2.7}
\]

Indeed, if a fibre has `r` indices with consecutive gaps `g`, their total
span is at most `q-1`. A collision at gap `h` solves the nonzero polynomial
`prod_(j=1)^h (X+j)-1=0`, so there are at most `h` such collisions. Hence

\[
 H(r-1)-(q-1)
 \le\sum_{g<H}(H-g)
 \le\sum_{h=1}^{H-1}h(H-h)=\frac{H^3-H}{6},                 \tag{2.8}
\]

which proves (2.7). In particular

\[
 M\le (9/8)^{1/3}q^{2/3}+O(q^{1/3}).                         \tag{2.9}
\]

For a prescribed `0<epsilon<1` let

\[
 a=\operatorname{arcosh}(\epsilon^{-1/2}),\qquad
 d=\left\lceil\frac{2a}{\operatorname{arcosh}((M+1)/(M-1))}
                 \right\rceil.                               \tag{2.10}
\]

Then `eta<=epsilon`. Since

\[
 \operatorname{arcosh}\frac{M+1}{M-1}
 =2\operatorname{artanh}(M^{-1/2})\ge2M^{-1/2},
\]

we have `d<=1+a sqrt(M)=O_epsilon(p^(1/3))`. Thus (2.4)–(2.5) use only
that many collision orders, with no moment hypothesis. This bound is
relative to the unknown `S_p`, not merely an `O(epsilon p)` additive
bound, and does not assume that the multiplicities are Poisson. This is a
structural moment approximation, not an algorithmic speedup: enumerating
factorials and counting distinct residues directly may be much cheaper
than evaluating the higher correlations in (1.1).

The filter is **minimax optimal in its continuous one-sided polynomial
class**. If a real polynomial `R` of degree at most `d` has `R(0)=1` and
`0<=R(x)<=rho` for every real `x in [1,M]`, then necessarily
`rho>=2/(1+D)=eta`; (2.1) attains equality. To see this, map `[1,M]` to
`[-1,1]` and use the standard Chebyshev extremal inequality
`|P(u_0)|<=T_d(u_0)` for a degree-`d` polynomial with `|P|<=1` on
`[-1,1]`, applied to `P=2R/rho-1`. The extremal inequality follows
from the alternating values of `T_d` at its `d+1` extrema: if it failed,
a suitable difference of `T_d` and `P` would have `d` roots in `(-1,1)`
and one at `u_0>1`. Consequently `d~a sqrt(M)` for fixed ε is optimal
within this continuous-filter class. This is **not** an optimality claim
for filters required only at the integer multiplicities, or for other
factorial-specific methods.

### 2.2 A uniform coefficient-norm bound

The degree alone would not guarantee a useful moment formula if its
coefficients grew without bound. Put

\[
 U=\frac{2d}{\sqrt{M-1}},\qquad
 K(U)=\frac{\cosh U}{2(1-2^{-1/2})}
        \exp\!\left(\frac{U^2}{2\log2}\right).               \tag{2.11}
\]

**Theorem 2 (coefficient stability).** For every `M>=2` and `d>=1`,

\[
 \boxed{\displaystyle \sum_{j=0}^{d}|b_j|\le K(U).}          \tag{2.12}
\]

For the choice (2.10), `U<=2+2 sqrt(2) a`; hence the right side is a
finite constant depending on ε but **not** on `p`. Its displayed uniform
bound is `exp(O((1+log(1/epsilon))^2))` as ε tends to 0 and can be very
large. For example, any approximations `C'_j/q` satisfying
`max_(1<=j<=d)|C'_j/q-mu_j|<=delta` change `L/q` by at most `K(U) delta`.
The bound is intentionally explicit, not numerically optimized; absolute
accuracy for the growing high-order moments is itself a strong requirement.

*Proof.* For an integer `n>=1`, put

\[
 P_n(x)=\frac{T_n((M+1-2x)/(M-1))}{T_n(u_0)}
       =\sum_{k=0}^n(-1)^k e_kx^k,\quad e_k\ge0,\quad
 V=\frac{2n}{\sqrt{M-1}}.
\]

The coefficients are nonnegative before the alternating sign because

\[
 T_n(1+y)=\sum_{\ell=0}^{n}
 \frac{2^\ell\prod_{j=0}^{\ell-1}(n^2-j^2)}{(2\ell)!}\,y^\ell.
                                                                    \tag{2.13}
\]

To verify (2.13), use the Chebyshev differential equation, whose
coefficient recurrence is
`(ell+1)(2ell+1)a_(ell+1)=(n^2-ell^2)a_ell` with `a_0=1`. Substituting
`y=2(1-x)/(M-1)`, using `T_n(u_0)>=1`, and then
`binom(ell,k)<=binom(2ell,2k)`, gives

\[
 e_k\le \sum_{\ell\ge k}\frac{V^{2\ell}}{(2\ell)!}
                    \binom{\ell}{k}
     \le \frac{V^{2k}}{(2k)!}\cosh V.                         \tag{2.14}
\]

Now `x^k=sum_(j=0)^k j! {k brace j} binom(x,j)`. The sum of these
nonnegative binomial-basis coefficients is the ordered Bell number

\[
 F_k=\sum_j j!\,{k\brace j}
    =\frac12\sum_{h=0}^\infty 2^{-h}h^k,
\]

with `0^0=1`. It follows that the binomial coefficient norm of `P_n` is
at most

\[
 \frac{\cosh V}{2}\sum_{h\ge0}2^{-h}\cosh(V\sqrt h)
 \le K(V),                                                    \tag{2.15}
\]

where the last inequality uses
`V sqrt(h)<=V^2/(2 log 2)+(log 2)h/2`. Finally
`Q_(d,M)=(1+D P_d)/(1+D)`, `K(U)>=1`, and `V=U`. This proves (2.12). □

**What is and is not stable.** The norm bound assumes the `b_j` are known
exactly. The finite-difference formula may itself have substantial
cancellation: if every value `Q(h)` is supplied with absolute error at
most `gamma`, then `|error(b_j)|<=2^j gamma`. Since

\[
 \mu_j\le\frac1M\binom Mj\le\frac{M^{j-1}}{j!}\quad(j\ge1), \tag{2.16}
\]

the resulting worst-case normalized error in `L` is at most

\[
 \frac{\gamma}{M}\sum_{j=1}^{d}\frac{(2M)^j}{j!}.             \tag{2.17}
\]

For `d=O(sqrt M)` this upper bound can be `gamma` times
`exp(O(sqrt(M) log M))`. Thus (2.12) is **not** a claim that naive
floating-point finite differences are stable, nor that the moment errors
are available. Exact rational coefficient arithmetic avoids this separate
roundoff issue.

### 2.3 Quantitative comparison with `1-1/e`

Let

\[
 \delta=\max_{1\le j\le d}\left|\mu_j-\frac1{j!}\right|,
 \qquad
 \mathcal T=\exp\!\left(\frac{U^2}{2\log2}+\sqrt2-1\right)
             \frac{(\sqrt2)^{M+1}}{(M+1)!}.                    \tag{2.18}
\]

The following is an **unconditional inequality involving an unknown
arithmetic error**:

\[
 \boxed{\displaystyle
 \left|\frac{S_p}{q}-(1-e^{-1})\right|
 \le \eta+\mathcal T+K(U)\delta.}                            \tag{2.19}
\]

For fixed ε in (2.10), `U=O_epsilon(1)` and `mathcal T -> 0`. The
inequality is **not** an assertion that `delta` is small; controlling
`delta` for the actual factorials remains open. It is also not necessary
for the scalar support limit.

*Proof.* For a formal analytic reference, let
`pi_r=e^(-1)/r!`. The finite binomial expansion gives

\[
 \sum_{j=0}^{d}\frac{b_j}{j!}=\sum_{r=0}^\infty\pi_r Q_{d,M}(r),
\]

because `sum_r pi_r binom(r,j)=1/j!`. This is an algebraic comparison,
not a hypothesis that the factorial sequence is random. For `r>M`, put
`y=(M+1-2r)/(M-1)<-1`. Using
`arcosh(1+x)<=sqrt(2x)` and `D>=1`,

\[
 |Q_{d,M}(r)|\le |T_d(y)|\le e^{U\sqrt r}
 \le e^{U^2/(2\log2)}2^{r/2}.
\]

The Poisson-weighted tail is thus at most `mathcal T`, using
`sum_(r>=M+1) t^r/r! <= e^t t^(M+1)/(M+1)!` at `t=sqrt(2)`.
For `1<=r<=M`, `Q` lies in `[0,eta]`. The reference approximation error
is consequently in `[-mathcal T, eta(1-e^-1)+mathcal T]`; the actual
error `S_p/q-L/q` lies in `[0,eta]`. Their difference has absolute value
at most `eta+mathcal T`. The discrepancy of the two finite coefficient
sums is at most `K(U)delta`, proving (2.19). □

The usual fixed-moment Bonferroni route in §3 is **less demanding** if one
can prove the required fixed-order asymptotics. The advantage of (2.5) is
instead an unconditional relative approximation for an arbitrary bounded
collision spectrum; no high-order arithmetic estimate has been supplied.

## 3. A killed chain, exact inclusion–exclusion, and cumulant pitfalls

### 3.1 Exact chain and smoothing bias

Choose a target `a` uniformly among the actual `q` nonzero residues.
Attach an independent rate-one clock to each *actual factorial index*;
kill the target when a clock belonging to its fibre rings. This is only an
auxiliary analytic construction: it makes no iid assumption on the
factorials. Its survival probability is exactly

\[
 Z_p(t)=\frac1q\operatorname{tr}e^{-tC}
       =\frac1q\sum_a e^{-t r(a)}.                            \tag{3.1}
\]

Let `z_p=(q-S_p)/q`. Since the positive fibre sizes are at least 1,

\[
 0\le Z_p(t)-z_p\le e^{-t}(1-z_p),\quad
 (1-e^{-t})S_p\le q(1-Z_p(t))\le S_p.                        \tag{3.2}
\]

Writing `alpha=1-e^(-t)`, the *finite exact identity* is

\[
 Z_p(t)=\sum_{j=0}^{M}(-\alpha)^j\mu_j.                       \tag{3.3}
\]

The analytic Poisson reference is
`Z_*(t)=exp(e^(-t)-1)=exp(-alpha)`. Both `Z_p(t)-z_p` and
`Z_*(t)-e^(-1)` are in `[0,e^(-t)]`, giving the useful explicit reduction

\[
 \boxed{\displaystyle
 \left|\frac{S_p}{q}-(1-e^{-1})\right|
 \le |Z_p(t)-e^{e^{-t}-1}|+e^{-t}.}                          \tag{3.4}
\]

No convergence of the first term is claimed. It is the unresolved signed
correlation problem, not a probabilistic limit theorem for factorials.

Without cancellation, the absolute expansion can be much larger than the
answer. By (2.16), for every `alpha>=0`,

\[
 \sum_{j=1}^{M}\alpha^j\mu_j
 \le\frac{(1+\alpha)^M-1}{M},                                 \tag{3.5}
\]

whose upper bound can grow exponentially in the factorial cutoff
`M=O(p^(2/3))`, whereas `0<=Z_p(t)<=1`. We do not assert that the actual
factorial absolute sum has that growth. The synthetic construction in §6
shows that very large absolute sums can occur under the listed weakened
constraints. No interchange of a growing alternating sum with individual
asymptotics is justified by boundedness of the sum.

There is an analogous exact symmetric-function/resolvent filter. With
`D_p(lambda)=det(I+lambda C)`,

\[
 R_p(\lambda):=\lambda\frac{D'_p(\lambda)}{D_p(\lambda)}
 =q-\operatorname{tr}(I+\lambda C)^{-1}
 =\sum_{r(a)>0}\frac{\lambda r(a)}{1+\lambda r(a)},
\]

and for `lambda>0`,

\[
 \frac{\lambda}{1+\lambda}S_p\le R_p(\lambda)\le S_p.        \tag{3.6}
\]

This is exact for the actual collision matrix, but evaluating the log
derivative is again the missing work. Its Taylor series around `lambda=0`
cannot simply be evaluated at large `lambda`: the spectrum puts poles at
`-1/r(a)`.

### 3.2 Bonferroni with the whole remainder visible

For `K>=1` put `B_K=sum_(j=1)^K (-1)^(j-1) C_j`. For every histogram,

\[
 \boxed{\displaystyle
 S_p-B_K=(-1)^K\sum_{a:r(a)\ge K+1}\binom{r(a)-1}{K},\qquad
 |S_p-B_K|\le C_{K+1}.}                                      \tag{3.7}
\]

The exact remainder follows fibre by fibre from the binomial theorem;
`binom(r-1,K)<=binom(r,K+1)` gives the upper bound. In particular the
alternating sums give both one-sided Bonferroni bounds. Comparing their
remainders with the same identity for the analytic Poisson weights yields
for **every** `K>=1`

\[
 \boxed{\displaystyle
 \left|\frac{S_p}{q}-(1-e^{-1})\right|
 \le \frac1{(K+1)!}+\sum_{j=1}^{K+1}\left|\mu_j-\frac1{j!}\right|.}
                                                                    \tag{3.8}
\]

The two remainders have the same sign and magnitudes bounded by
`mu_(K+1)` and `1/(K+1)!`, respectively, which gives (3.8) without an
unjustified infinite-series interchange. Thus convergence of `mu_j` to
`1/j!` for every **fixed** `j` is sufficient: first fix `K`, take the prime
limit, and then let `K` grow. This is stronger than, and not implied by,
the scalar support conjecture. The available bound `C_2=O(q^(3/2))`
gives only `mu_2=O(sqrt q)`, not `mu_2=1/2+o(1)`.

### 3.3 Cumulants and the complex-zero issue

Define the entire polynomial and its local logarithm

\[
 G_p(z)=\frac1q\sum_a(1+z)^{r(a)}=\sum_{j=0}^{M}\mu_jz^j,
 \qquad
 \log G_p(z)=\sum_{j\ge1}\frac{\kappa_j}{j!}z^j.             \tag{3.9}
\]

The first factorial cumulants are exactly

\[
\begin{aligned}
 \kappa_1&=1,\\
 \kappa_2&=2\mu_2-1,\\
 \kappa_3&=6\mu_3-6\mu_2+2,\\
 \kappa_4&=24\mu_4-24\mu_3-12\mu_2^2+24\mu_2-6.
\end{aligned}                                                \tag{3.10}
\]

With the polynomial convention `0^0=1`, `G_p(-1)=z_p>0` for `p>=5`,
because `f_1=f_(q-1)=1`. Positivity at the endpoint does **not** imply
that the logarithm's Taylor series reaches it.
A guaranteed zero-free disk follows directly from (2.16):

\[
 |G_p(z)-1|\le\frac{(1+|z|)^M-1}{M},\qquad
 \boxed{G_p(z)\ne0\quad\text{if}\quad
 |z|<(M+1)^{1/M}-1.}                                         \tag{3.11}
\]

This radius is `~log(M)/M`, tending to zero for the cutoff (2.7). The
scale is optimal for **general** unit-mean histograms: put a fraction
`1/M` of the labels at multiplicity `M` and the rest at 0. Then

\[
 G(z)=1-\frac1M+\frac{(1+z)^M}{M},\quad
 z_M=(M-1)^{1/M}e^{i\pi/M}-1
     =\frac{\log(M-1)+i\pi}{M}
       +O\!\left(\frac{\log^2M}{M^2}\right)                 \tag{3.12}
\]

is a zero, and `|z_M|/((M+1)^(1/M)-1)->1`. This abstract histogram need
not satisfy factorial gap bounds. Section 6 gives a second example that
*does* satisfy the listed synthetic Wilson, gap, character and second
moment constraints.

For a more explicit hidden-tail warning, if the nonzero roots of `G_p`
are `xi_1,...,xi_m`, with `m<=M`, then formally and locally

\[
 \frac{\kappa_j}{j!}=-\frac1j\sum_{\nu=1}^m\xi_\nu^{-j}.     \tag{3.13}
\]

If one could prove the much stronger assumption `min |xi_nu|>=R>1`, then
absolute convergence at `-1` and the root expansion would give

\[
 \left|\log G_p(-1)-\sum_{j=1}^{K}(-1)^j\kappa_j/j!\right|
 \le\frac{m R^{-(K+1)}}{(K+1)(1-1/R)}.                       \tag{3.14}
\]

The factor `m`, the root hypothesis, and the tail are all necessary to
account for; (3.11) gives no such `R>1`. Neither (3.13) nor (3.14)
establishes small higher cumulants for the actual factorials.

## 4. An actual all-prime fixed gap for four missing indicators

This observation uses Wilson reflection, so it is not additional
arithmetic beyond that already explored. It does give a definitive
support-level **joint** statement.

For `0<=n<=q`, Wilson gives

\[
 f_n f_{q-n}=(-1)^{n+1}.                                     \tag{4.1}
\]

Let `R(a)=r(a)+1_(a=1)` count the inclusive list `0,...,q`. Reflection
bijects occurrences in the sign class `{a,-a}` with those in
`{a^(-1),-a^(-1)}`. Subtracting the single index `0` contributes the same
correction to both sign classes, hence for every `a!=0`,

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                             \tag{4.2}
\]

Choose `a` uniformly in `F_p^*` and define the ordered vector of missing
indicators

\[
 Y=\bigl(\mathbf1_{a\notin A_p},\mathbf1_{-a\notin A_p},
         \mathbf1_{a^{-1}\notin A_p},
         \mathbf1_{-a^{-1}\notin A_p}\bigr).
\]

Equation (4.2) forbids all four patterns with exactly three missing, and
the two patterns with exactly one of the two displayed sign pairs wholly
missing and the other wholly present. For four independent
Bernoulli(`z`) indicators, that event has probability

\[
 4z^3(1-z)+2z^2(1-z)^2=2z^2(1-z^2).
\]

Consequently, for every odd prime and every `0<=z<=1`,

\[
 d_{\rm TV}\bigl(\mathcal L(Y),\mathrm{Bernoulli}(z)^{\otimes4}\bigr)
 \ge 2z^2(1-z^2).                                            \tag{4.2a}
\]

Choosing `z=z_p` compares against independent indicators with the *actual*
one-dimensional missing probability. Taking instead `z=e^(-1)` gives a
fixed bound for **every odd prime**:

\[
 \boxed{\displaystyle
 d_{\rm TV}\bigl(\mathcal L(Y),\mathrm{Bernoulli}(e^{-1})^{\otimes4}\bigr)
 \ge2e^{-2}(1-e^{-2})
 =0.234039288695757\ldots .}                                  \tag{4.3}
\]

This remains valid on exceptional orbits with repeated coordinates. It
rules out a four-target independence model, but one-dimensional marginals
can still have missing probability `1/e`; (4.3) is **not** a fixed-ε
counterexample to `S_p/p -> 1-1/e`.

## 5. Why a finite list of cumulants is not automatically enough

There is no discrepancy between (3.8) and the zero warning. To prove
(3.8), one fixes the order, uses **one-sided** integer Bonferroni, and
then takes two limits in that order. By contrast, replacing a growing
Taylor series at `-1` by its low-order cumulants needs a uniform
complex-zero/tail estimate such as (3.14), which is absent.

Moreover the support limit itself only identifies `G_p(-1)`; without
additional factorial arithmetic it does not determine `mu_2`, a Poisson
marginal, or independent four-target occupation. For example, take the
following two **abstract unit-mean histograms**, with `z=e^(-1)` and
unlisted multiplicities having probability zero:

\[
 \begin{array}{c|cccc}
  &r=0&r=1&r=2&r=3\\ \hline
  \text{first}&z&1-2z&z&0\\
  \text{second}&z&1-3z/2&0&z/2
 \end{array}
\]

Both have support `1-z` and mean 1, but their second binomial moments
are `z` and `3z/2`, respectively, neither forced to be `1/2`. These are
not factorial histograms. The construction next makes the distinction
concrete while imposing several constraints simultaneously rather than
testing each one alone.

## 6. Reflected synthetic words with sharp support range and correct second moment

### 6.1 Statement

Fix `0<ζ<1/2`. For every sufficiently large prime `p=1 (mod 4)`, there is
a **nonfactorial** word `w_0,...,w_q` in `F_p^*` such that:

* `w_0=w_1=w_(q-1)=1`, `w_q=-1`, `w_m=m!` for `m=q/2`, and
  `w_i w_(q-i)=(-1)^(i+1)` for all `i`;
* its own same-value gap counts obey `c_d(w)<=d` for every
  `1<=d<q`, and `w_2!=2`;
* for every nonempty interval `I subset [1,q]`, its collision energy is
  \[
    \sum_{a\in\mathbb F_p^*}\bigl(\#\{n\in I:w_n=a\}\bigr)^2
    \le18|I|;                                                \tag{6.0}
  \]
* for each nonprincipal multiplicative character `chi` and every interval
  `I subset [1,q]`, simultaneously,
  \[
    \left|\sum_{n\in I}\chi(w_n)\right|
       \ll \sqrt{|I|\log(2q)};                                 \tag{6.1}
  \]
* writing `S(w)` and `C_j(w)` for its support and moments on `1,...,q`,
  \[
   \frac{S(w)}q\longrightarrow1-\zeta,\quad
   \frac{C_2(w)}q\longrightarrow\frac12,\quad
   \frac{C_3(w)}q\sim\frac{(1-2\zeta)^{3/2}}6\sqrt q.          \tag{6.2}
  \]

The character bound is obtained by a probabilistic **existence proof for a
deterministic word**, not by assuming a random model for the factorials.
The first two support limits `4/5` and `3/5`, from `ζ=1/5` and `2/5`,
are each more than `0.03` from `1-e^(-1)`. They occur along infinitely many
primes by Dirichlet's theorem, but **only for these synthetic words**.
The words need not satisfy the true ordered recurrence
`w_n=n w_(n-1)` or full modular Costas of the increments; in fact `w_2!=2`
proves the former fails.

The general inequality `q-S(w)<=C_2(w)` forces the support limit to lie
in `[1/2,1]` whenever `C_2(w)/q->1/2`. The same construction with slowly
varying `ζ` also attains both endpoints, so this entire interval is sharp
even with the other displayed synthetic constraints. This is a
nonimplication result; it is not a theorem that actual factorials have
any of these alternative support limits.

### 6.2 Construction and exact counts

Set `q=p-1`, `m=q/2` (even), and

\[
 k=\left\lfloor\frac12\sqrt{(1-2\zeta)q}\right\rfloor,\quad
 r=2k,\quad
 P=\left\lfloor\frac{\zeta q-(r-1)}2\right\rfloor.           \tag{6.3}
\]

For large `p`, `k,P>=1`. The `r` distinct odd positions

\[
 1+jr,\quad q-1-jr\qquad(0\le j<k)                            \tag{6.4}
\]

lie on opposite sides of `m`. Assign value `1` to all of them. Set
`w_0=1`, `w_q=-1`, and `w_m=m!`. Wilson gives `(m!)^2=-1` because
`m` is even.

Choose the first `P` indices `i` in `1<=i<q/4` for which neither `i` nor
`m-i` is a heavy first-half position from (6.4). There are enough: each
of the `k` heavy anchors can exclude at most one such candidate, while
`P~ζq/2<q/4`. The two anchors `i,m-i` have the same parity and are
regarded as one **double group**. Each remaining nonheavy anchor in
`1,...,m-1` is a **singleton group**.

For odd anchors define `J_o(x)=x^(-1)`; for even anchors define
`J_e(x)=-x^(-1)`. Give every anchor in a group a common value `x`, and
its reflection `q-i` the value `J_o(x)` or `J_e(x)` according to parity.
A generic sign/inverse orbit
`{x,-x,x^(-1),-x^(-1)}` has four elements. For either fixed parity,
its two disjoint `J`-pairs can serve two groups of that parity. Reserve
separate generic orbits for the two parities, and reserve the exceptional
orbits `{1,-1}`, `{m!,-m!}` and the generic orbit containing `2`.
For `p>5`, the latter is indeed generic. Thus no group can use value 2.

The number of groups is `N=m-1-k-P`. If `N_e,N_o` are their parity
counts, at most

\[
 \lceil N_e/2\rceil+\lceil N_o/2\rceil\le N/2+1
\]

generic orbits are needed. There are `q/4-2` available after the stated
reservations; the required inequality holds for large `q` since
`k+P -> infinity`. This constructs the word with all displayed reflection,
endpoint and nonfactorial assertions.

Its only nonsingleton fibres are the value 1 of size `r` and `2P` double
fibres. Consequently, **exactly**,

\[
 q-S(w)=(r-1)+2P,\quad
 C_2(w)=\binom r2+2P,\quad
 C_3(w)=\binom r3.                                            \tag{6.5}
\]

Equations (6.2) follow. In particular,

\[
 S(w)-(q-C_2(w))=\binom{r-1}{2}
     \sim\frac{1-2\zeta}{2}q,                                \tag{6.6}
\]

and the `K=3` Bonferroni remainder is

\[
 S(w)-(q-C_2(w)+C_3(w))=-\binom{r-1}{3}
 \sim-\frac{(1-2\zeta)^{3/2}}6q^{3/2}.                       \tag{6.7}
\]

Thus even `mu_2->1/2` does not make the second-order truncation error
small, and the next alternating term can exceed the support by a power of
`q`. In cumulant language, `kappa_2->0` but
`kappa_3~(1-2ζ)^(3/2) sqrt(q)` for these words.

### 6.3 Every gap cap and interval character sums

Within the two heavy arithmetic progressions, a gap `ell*r` contributes
`2(k-ell)<=ell*r` collisions. At any fixed gap, heavy collisions between
the two progressions contribute at most `k`; their smallest gap is

\[
 q-2-2(k-1)r=q-2-r^2+2r\ge2\zeta q+2r-2.                   \tag{6.8}
\]

Each double group contributes two collisions at the distinct gap
`m-2i`. Since at most `k` candidates were skipped, the largest chosen
`i` is at most `P+k`, so every such gap is at least

\[
 m-2(P+k)\ge(1/2-\zeta)q-1.                                  \tag{6.9}
\]

For any gap with a cross-heavy or double-group collision, the total
contribution is at most `r+k+2=O(sqrt q)`, while the gap is `>>_ζ q` by
(6.8)–(6.9). All other positive gaps have only the within-progression
contribution, already at most the gap. Therefore `c_d(w)<=d` holds for
every `d`.

For an interval `I` of length `N>=1`, the heavy fibre has at most

\[
 h_I\le\min(r,2+2N/r)\le2+2\sqrt N\le4\sqrt N.              \tag{6.9a}
\]

Indeed, use the first bound when `r<=sqrt N` and the second otherwise.
All other fibres have size at most two, so their squared multiplicities
sum to at most `2N`, and (6.9a) gives (6.0). This linear interval-energy
bound holds for every orbit assignment and is stronger than the usual
`O(N^(3/2))` window-energy scale.

It remains to justify (6.1). Pair the groups of each parity into blocks
of at most two. Uniformly permute the available generic four-orbits and
assign distinct orbits to the blocks. Within each block choose which `J`
pair goes to the first group by a fair coin, and choose the orientation
of each used pair by an independent fair coin. Every position belonging to
a group is then marginally uniform over the union of the available generic
orbits; the midpoint and endpoint are treated separately.
For a nonprincipal character the sum over *all* field labels is zero and
only eight labels were reserved, so its expectation at each group
position is `O(1/q)`, uniformly in `chi`.

By (6.9a), the heavy positions contribute at most `4 sqrt N` terms; the
midpoint and endpoint contribute at most two more. Thus the expected
character sum on the interval is `O(sqrt N+1)` with an **absolute**
constant, uniformly even if ζ varies.

For concentration, at most `N` blocks meet an interval of length `N`.
Reveal only their distinct orbit assignments and their coins. Changing
one revealed orbit can be coupled by a transposition of at most two
blocks, changing at most 16 word positions; each complex summand has
modulus 1. Changing one coin affects at most one block. There are at most
`4N` reveals, each with real and imaginary martingale difference bounded
by 32. Azuma's inequality therefore gives, for an absolute `c>0`,

\[
 \Pr\left(\left|\sum_{n\in I}\chi(w_n)-\mathbb E\sum_{n\in I}\chi(w_n)\right|>t\right)
 \le4e^{-c t^2/N}.                                           \tag{6.10}
\]

There are fewer than `q^3` pairs `(chi,I)`. A union bound with
`t=C sqrt(N log(2q))` and sufficiently large absolute `C` leaves positive
probability that (6.1) holds simultaneously. Thus a **deterministic**
assignment exists. The occupancy and gap counts above are unchanged by
any of these orbit and orientation choices.

For the endpoint support limits, take for example `ζ_q=q^(-1/4)` or
`ζ_q=1/2-q^(-1/4)` instead of fixed ζ. Then both lower bounds in
(6.8)–(6.9) are `>>sqrt q`, the orbit allocation still has room, and
(6.5) gives `C_2/q->1/2` while `S/q->1` or `1/2`. The same concentration
argument gives the full length-sensitive bound (6.1) with the same
absolute constant there. This proves the closed sharp range claimed in
§6.1.

### 6.4 A shrinking cumulant radius even under these synthetic constraints

For the fixed-ζ construction, let `G_w(u)` be its normalized generating
polynomial. The counts (6.5) give

\[
 G_w(u)=1-\frac1q+\left(1-\frac rq\right)u
       +\frac{2P}{q}u^2+\frac{(1+u)^r}{q}.                   \tag{6.11}
\]

Set `u_0=exp((log q+i*pi)/r)-1`; it is a zero of
`H(u)=1+(1+u)^r/q` and has size `O(log q/sqrt q)`. On the circle
`|u-u_0|=q^(-3/4)`, `r~sqrt((1-2ζ)q)` implies
`|H(u)| >>_ζ q^(-1/4)`, while (6.11) gives
`|G_w(u)-H(u)|=O_ζ(log q/sqrt q)=o(q^(-1/4))`. Rouché's theorem gives a
zero of `G_w` inside that circle. Hence the cumulant Taylor radius is at
most `O_ζ(log q/sqrt q)` and tends to zero, even though Wilson reflection,
all gap caps, linear interval energy, strong interval character cancellation
and `mu_2->1/2` all hold. This is a property of the synthetic words, not an
asserted zero location for actual factorials.

## 7. Verification and sources

The companion checker is

```text
cd /workspace/leanproject
python3 Submission/check_occupancy_new478.py
```

It uses exact rational arithmetic for the filter, actual factorial
multiplicities, reflection, gap caps, heat identity, cumulants and
Bonferroni remainders on 14 small primes; it also checks filter coefficient
and growth inequalities on 45 parameter pairs, and the exact construction
on 20 fixed-ζ and 8 endpoint-scaling synthetic words. It exhaustively
checks every interval energy for one synthetic word. The additional finite
Poisson-comparison, character and complex-root checks are floating-point
sanity checks only. None of these finite checks is used as an asymptotic
theorem; the proofs above give the asymptotics.

Relevant local sources and prior workspace results:

* Garaev–Luca–Shparlinski, *Character sums and congruences with n!*,
  `/corpus/src/math_0403422/math0403422.tex`: individual factorial
  character sums and average-square bounds; these do not give (2.19)'s
  missing `delta` estimate.
* Grebennikov–Sagdeev–Semchankau–Vasilevskii, *On the sequence n! mod p*,
  `/corpus/src/2204.01153/2204.01153.tex`: near-completeness of a product
  set, not a linear-scale support asymptotic.
* Klurman–Munsch, *Distribution of factorials modulo p*,
  `/corpus/src/1505.01198/factorialsfinal.tex`: prime-average information
  on missing residues, not the all-prime density here.
* Stevens–de Zeeuw, *An improved point-line incidence bound over arbitrary
  fields*, `/corpus/src/1609.06284/1609.06284.tex`; its use for the
  `p^(8/15)` support bound is documented in
  `Submission/IndependentIncidenceResultants.md`.
* `Submission/FactorialFiberTail.md` and
  `Submission/GapTraceRichEnergy478.md`: fibre and second-moment estimates.
  `Submission/GeneratingFunctionsNew478.md`,
  `Submission/OccupancyPolynomial478.md`,
  `Submission/OrbitObstructionNew478.md`, and
  `Submission/RareEventFactorialNew478.md` document prior exact
  reconstructions, Wilson joint obstructions, and synthetic barriers. The
  positive-density scalar estimate remains unresolved in these reports.

No Lean specification was modified.
