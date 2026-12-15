# Prime averaging factorial images: two-window bounds and the global barrier

## Scope and outcome

Let `p` be an odd prime, `q=p-1`, `f_n=n! (mod p)` for `1<=n<=q`,
`A_p={f_1,...,f_q}`, `x_p=|A_p|/p`, and `c=1-1/e`.
**No unconditional proof, density-one proof, or disproof of Erdős 478 is
obtained.** In particular no fixed positive prime-density deviation of
`x_p` from `c` is proved.

There are nevertheless unconditional estimates below for actual factorials
with indices proportional to, and even separated by a positive fraction of,
`p`. The strongest is a second-moment divisor bound for pairs of reflected
windows. For every fixed rational `0<a/b<1/2`, it shows that the union of
windows of length `p^theta` at approximately `ap/b` and `(1-a/b)p` has
`(2-o(1))p^theta` distinct factorial values in prime density for every
`0<theta<1/3`. For `theta<1/5`, all but at most two of the `2 floor(p^theta)`
values are distinct in prime density. The proof uses no hypothesis about
zeros of zeta functions. The constants and quantitative dyadic estimates
are below. These windows have `o(p)` elements: the estimate does not control
collisions with the rest of the factorial sequence and does not imply a
positive global image density. Their global-support consequence is weaker
than the known all-prime `(sqrt(2)+o(1))sqrt(p)` lower bound of
Grebennikov--Sagdeev--Semchankau--Vasilevskii; the information here is the
near-injectivity of specified windows and control of their mutual overlaps.

The estimates are new derivations for this investigation; no claim of
literature-wide novelty is made. `Submission/Spec.lean` was not edited.

Write `P_X={p prime: X<p<=2X}` and `pi_X=|P_X|`; the prime number theorem
gives `pi_X ~ X/log X`. Unless noted otherwise all logarithms are natural.

## 1. Exact first and second prime moments, and what they would imply

For `a in F_p^*` put `r_p(a)=#{1<=n<p:f_n=a}` and

\[
 C_j(p)=\sum_{a\in\mathbb F_p^*}{r_p(a)\choose j}.
\]

For a nonempty finite set `T={t_1<...<t_j}` put `t(T)=t_j` and

\[
 G(T)=\gcd_{2\le i\le j}\Bigl(\frac{t_i!}{t_1!}-1\Bigr),
 \quad G(\{t_1\})=0.
\]

All displayed quotients are positive integers. Use `p|0` for every prime
and `gcd(0,0)=0`. For a nonnegative integer `g` define the finite weighted
prime-divisor sum

\[
 W_s(g,t;X)=\sum_{\substack{X<p\le 2X,\ p>t,\ p\mid g}}p^{-s}.
\]

Let `T_X` be the nonempty subsets of `{1,...,floor(2X)}`. Exact inclusion-
exclusion and cancellation of `t_1!` modulo `p>t(T)` give

\[
 \begin{aligned}
 \mu_X:=\frac1{\pi_X}\sum_{p\in P_X}x_p
 &=\frac1{\pi_X}\sum_{T\in T_X}(-1)^{|T|-1}W_1(G(T),t(T);X),\\
 s_X:=\frac1{\pi_X}\sum_{p\in P_X}x_p^2
 &=\frac1{\pi_X}\sum_{T,U\in T_X}(-1)^{|T|+|U|}
 W_2(\gcd(G(T),G(U)),\max(t(T),t(U));X).
 \end{aligned}                                                   \tag{1}
\]

These are finite sums: all indices and `p` are bounded by `2X`. Thus their
interchange is exact, including the `p>max` restriction. In the second line
the **same prime** divides both sets of differences; replacing it by two
independently averaged primes computes a different quantity. No approximate
replacement of `1/p` or `1/p^2` by `1/X` has been made.

In particular,

\[
 \frac1{\pi_X}\sum_{p\in P_X}\frac{C_2(p)}p
 =\frac1{\pi_X}\sum_{1\le m<n\le2X}
 \sum_{\substack{X<p\le2X,\ p>n,\\
 p\mid\prod_{i=m+1}^{n}i-1}}\frac1p.                         \tag{2}
\]

The parenthesized integer is nonzero; `n! - m! = m!(product-1)` can be
cancelled only because `p>n`.

Since `0<=x_p<=1`, convergence of `x_p` to `c` in prime density is
equivalent to

\[
 \mu_X\to c,\qquad s_X\to c^2,                               \tag{3}
\]

or to the prime-average mean square `E_X (x_p-c)^2 -> 0`. Chebyshev proves
one implication; boundedness proves the converse. Dyadic and ordinary prime
densities are equivalent here by the prime number theorem and dyadic
summation. If for infinitely many `X`, `Var_X(x_p)>=v>0`, then for every
fixed `c in [0,1]`, at least `v/2` of the primes in `P_X` satisfy
`|x_p-c|>=sqrt(v/2)`. This gives a positive **upper** prime density and
disproves the all-prime limit. A fixed nonzero mean deviation also suffices.
An infinite exceptional sequence by itself would suffice to disprove the
all-prime limit, but need not have positive density. A concrete sufficient
criterion is obtained from `C_2-C_3<=D_p<=C_2`, where `D_p=q-|A_p|`.
For example, either `E_X(C_2/p)<=1/e-delta` for infinitely many `X`, or
`E_X((C_2-C_3)/p)>=1/e+delta` for infinitely many `X`, would give a fixed
positive upper density of deviation from `c`. Neither estimate is proved;
under the stronger Poisson heuristic these moments are `1/2` and `1/3`.

For comparison, fixed-order occupancy moments are a stronger, different
question. Finite Bonferroni inequalities show that if, for each fixed `j`,

\[
 E_X(C_j/p)\to 1/j!,\qquad E_X((C_j/p)^2)\to 1/(j!)^2,
\]

then (3) follows: first fix the Bonferroni order, use the two moment
limits to get convergence in probability of each `C_j/p`, and only then
increase that order. The first set of limits alone gives the **mean**
`mu_X -> c` but not concentration. In contrast, `C_1` and `C_2` do not
determine the support: when `q` is divisible by 6, the multiplicity lists
`(2 on q/2 labels, 0 on q/2)` and `(3 on q/6, 1 on q/2, 0 on q/3)`
both have `q` inputs and `C_2=q/2`, but supports `q/2` and `2q/3`.
Conversely, a model with fractions `1/e, 1-2/e, 1/e` of labels occupied
0, 1, 2 times has the correct support density `c` but `C_2/q -> 1/e`, not
`1/2`. These are countermodels, not factorial counterexamples.

## 2. Rational moving windows: a divisor theorem

Fix coprime integers `0<a<b`, put `alpha=a/b`, and for a prime `p` let

\[
 M_p=\lfloor ap/b\rfloor,\qquad
 I_p(N)=\{M_p,M_p+1,\ldots,M_p+N-1\}.
\]

Let `V_I(p)=|{n! mod p:n in I_p(N)}|` and `C_I(p)` be its number of
unordered colliding pairs.

**Theorem 1.** If `N>=1` and `X>=2bN`, then

\[
 \boxed{\quad
 \sum_{p>X}C_I(p)
 \le\min\left\{\phi(b){N\choose3},\ 
 \phi(b){N+1\choose3}\frac{\log(2bN)}{\log X}\right\}.
 \quad}                                                          \tag{4}
\]

Here the sum is over all rational primes, not only the dyadic interval.
For `p>X`, the window lies in `[1,p-1]`.

*Proof.* Write `ap=b M_p+r`, with `1<=r<b` and `(r,b)=1`; the latter
holds because `p>b` and `(a,b)=1`. For `0<=j<k<N`, `h=k-j`, set

\[
 Q_{j,k,r}=\prod_{i=j+1}^k(bi-r)-b^h.                           \tag{5}
\]

All factors are coprime to `b`, hence `Q_{j,k,r}` is coprime to `b` and
in particular is a **nonzero integer**. Since `p` does not divide `b`,

\[
 (M_p+j)!\equiv(M_p+k)!\pmod p
 \iff p\mid Q_{j,k,r}.                                          \tag{6}
\]

More exactly, `r` determines the class `p == a^{-1}r (mod b)`, so

\[
 \sum_{p>X}C_I(p)=
 \sum_{\substack{1\le r<b\\(r,b)=1}}\sum_{0\le j<k<N}
 \#\{p>X:p\equiv a^{-1}r\pmod b,\ p\mid Q_{j,k,r}\}.        \tag{7}
\]

The right side is a finite sum of prime divisors of finitely many nonzero
integers; this justifies the interchange even though `M_p` varies with `p`.
Moreover `|Q_{j,k,r}|<=2(bN)^h`, so the number of its distinct prime
divisors greater than `X` is at most
`h log(2bN)/log X`. Because `X>=2bN`, the same number is at most `h-1`:
the product of `h` such primes would exceed `X^h>=|Q|`. Finally

\[
 \sum_{0\le j<k<N}(k-j)={N+1\choose3},\qquad
 \sum_{0\le j<k<N}(k-j-1)={N\choose3}.
\]

Substitution proves (4). □

Let `d_I=N-V_I`. Since `0<=d_I<=C_I` and `d_I/N<=1`, (4) implies
uniformly in `X>=2bN`

\[
 \begin{aligned}
 E_X\frac{d_I}{N}&\ll_b \frac{N^2\log(2bN)}{X},\\
 E_X\left(1-\frac{V_I}{N}\right)^2
 &\le E_X\frac{d_I}{N}
 \ll_b\frac{N^2\log(2bN)}{X},                                  \tag{8}\\
 \frac{\#\{p\in P_X:V_I(p)<N\}}{\pi_X}
 &\ll_b\frac{N^3\log(2bN)}{X}.                                 \tag{9}
 \end{aligned}
\]

Thus both the first and second prime-averaged moments of `V_I/N` tend to 1,
and its variance tends to 0, when `N^2 log(2bN)=o(X)`. The entire window is
injective for prime density one when `N^3 log(2bN)=o(X)`.

These statements also hold for the genuinely varying length
`N(p)=floor(p^theta)`: in each dyadic interval apply (4) with the common
larger length `floor((2X)^theta)` and use `N(p)>=floor(X^theta)`. Hence

* for `0<theta<1/3`, the factorials in `I_p(floor(p^theta))` are pairwise
  distinct for a density-one set of primes;
* for `0<theta<1/2`, their number of distinct values is
  `(1-o(1)) floor(p^theta)` in prime density.

For a gap cutoff `1<=H<N`, exactly the same proof yields

\[
 \sum_{p>X}\#\{j<k<N:k-j\le H,\ f_{M_p+j}=f_{M_p+k}\}
 \le \phi(b)\frac{\log(2bN)}{\log X}
      \sum_{h=1}^H(N-h)h.                                      \tag{10}
\]

Consequently there is no collision of gap at most `H` for density-one
primes if `N H^2 log(2bN)=o(X)`. For `N=X^theta`, `H=X^eta` this
includes `theta+2eta<1`, `0<eta<=theta`. Pointwise, (5) also shows that
if `p>2(bN)^(N-1)` there are no collisions at all in `I_p(N)`; for
example `N=(1-epsilon)log p/log log p` (integer part) works for every
sufficiently large prime.

## 3. A long-range reflected-window second moment

Now take coprime `0<a<b/2`, and put `J_p(N)={q-n:n in I_p(N)}`.
For `X>=4bN` these windows are disjoint subsets of `[1,q]` for every
prime `p>X`. Let

\[
 K_p=\#\{(j,k)\in[0,N-1]^2:
 f_{M_p+j}=f_{q-M_p-k}\}.                                     \tag{11}
\]

**Theorem 2.** For `X>=4bN`,

\[
 \boxed{\quad
 \sum_{p>X}(K_p(K_p-2))_+
 \le 2\phi(b)\,\frac{N^5\log(2bN)}{\log X}.
 \quad}                                                          \tag{12}
\]

The same bound (4) applies to collisions inside `J_p(N)` as inside `I_p(N)`.
In particular, with `V_{IJ}=|{n!:n in I_p(N) union J_p(N)}|`,

\[
 E_X\left(1-\frac{V_{IJ}}{2N}\right)^2
 \ll_b \frac{N^3\log(2bN)}{X}+\frac1{N^2}.                    \tag{13}
\]

Thus `V_IJ/(2N)->1` in prime density if `N->infinity` and
`N^3 log(2bN)=o(X)`. Moreover `V_IJ>=2N-2` for density-one primes if
`N^5 log(2bN)=o(X)`. Dyadic enlargement as in §2 gives the `p^theta`
statements in the scope paragraph.

*Proof.* Wilson's theorem gives `f_{q-n} f_n=(-1)^(n+1)` for `0<=n<=q`.
For `r=ap-b M_p`, define

\[
 U_j=\prod_{i=1}^j(bi-r),\quad R_j=U_j/b^j,\quad
 Q_{jk}=(-1)^k R_jR_k,\quad U_0=R_0=1.                        \tag{14}
\]

If `(j,k)` is a cross collision, then
`f_{M_p}^2 Q_{jk}=(-1)^(M_p+1) (mod p)`. Thus any two cross edges have
the same `Q` modulo `p`; the unknown factorial `f_{M_p}` has canceled.

For fixed `r`, each rational number among the `Q_{jk}` has at most two
ordered representations. Indeed all `bi-r` are positive and coprime to
`b`. Comparing valuations at a prime divisor of `b` shows that
`Q_{jk}=Q_{uv}` forces `j+k=u+v=s`. For fixed `s`, the positive numbers
`R_t R_(s-t)`, `0<=t<=s/2`, strictly decrease: their successive ratio
is `(b(t+1)-r)/(b(s-t)-r)<1`. Thus `{j,k}={u,v}`. The swapped pair is
actually equal only when `j` and `k` have the same parity. In particular,
at most `2K_p` of the `K_p^2` ordered pairs of cross edges share the
same rational `Q` exactly.

For distinct rational `Q_{jk},Q_{uv}`, let `L=max(j+k,u+v)` and

\[
 \Delta_{jk,uv,r}=(-1)^kU_jU_k b^{L-j-k}
                   -(-1)^vU_uU_v b^{L-u-v}.                    \tag{15}
\]

It is a nonzero integer, `|Delta|<=2(bN)^(2N-2)`, and congruence of
the two rational targets modulo `p>X>=b` implies `p|Delta`. Thus, for
each prime, `(K_p(K_p-2))_+` is at most the number of ordered edge pairs
with distinct rational targets and `p|Delta`. Summing over the at most
`phi(b)N^4` possible triples `(r,(j,k),(u,v))`, and bounding prime divisors
of each nonzero `Delta` by `log|Delta|/log X`, proves (12). The infinite
prime sum is finite because only finitely many nonzero integers occur.

For collisions inside `J`, Wilson converts the equality for `j<k` to

\[
 \prod_{i=j+1}^k(bi-r)\equiv(-1)^{k-j}b^{k-j}\pmod p.
\]

The difference is nonzero modulo every prime divisor of `b`; the proof of
(4) applies verbatim.

Finally, `d_I=N-V_I`, `d_J=N-V_J`, and
`2N-V_IJ=d_I+d_J+|A(I) intersect A(J)|<=d_I+d_J+K_p`. The first two
normalized square means are bounded by (8). The elementary inequality
`K_p^2<=2(K_p(K_p-2))_+ +4`, followed by (12), bounds the last one.
This proves (13). If `K_p>=3`, its summand in (12) is at least 3; combine
this with (4) for both windows to obtain the `2N-2` statement. □

The subtraction of `2` in (12) is essential: a single cross edge, or the
parity-forced swapped pair of edges, need not divide any fixed nonzero
integer. Thus (12) cannot be used to assert that the two windows have no
cross collisions. Nevertheless, if `p>2(bN)^(2N-2)` (and `p>4bN`), all
`Delta` are smaller than `p`, both windows are internally injective, and
`K_p<=2` for **every** such prime. For example this holds for
`N=(1/2-epsilon)log p/log log p`, with integer part.

## 4. Two other elementary divisor ranges

**A fixed bulk window.** Let `I={M+1,...,M+N}` be independent of `p`, with
`M>=0` and `M+N<=X`. Then

\[
 \sum_{p>X}C_2(I;p)\le {N\choose3}.                            \tag{16}
\]

Indeed for a pair `m<n`, `h=n-m`, the positive integer
`Q=prod_(i=m+1)^n i-1` is `<X^h`; at most `h-1` distinct primes `>X` can
divide it. Sum over all pairs. The finite-divisor interchange is valid
because `Q!=0`. The bounds analogous to (8)--(9) give near-injectivity for
`N=o(sqrt(X/log X))`, and injectivity for
`N=o((X/log X)^(1/3))`, uniformly in `M`. For example,
`M=floor(X/2)` places the whole window at indices comparable with `p`
for `X<p<=2X`. Uniformity in `M` means the bound holds for each specified
`M(X)`; it does **not** allow a different, adversarial `M` to be chosen for
each prime without an additional union bound.

**Two endpoint windows.** For `X>=2N+1`, let
`B_p(N)={1,...,N} union {q-N,...,q-1}`, and let `C_B` count its collision
pairs. Wilson supplies the always-present collision `1!=(q-1)!=1`.
Then, writing `B_N` for

\[
 \left(\frac{N^3-N}{3}+N^2(N+1)\right)\log N
 +\left({N\choose2}+N^2\right)\log 2,
\]

\[
 \sum_{p>X}(C_B(p)-1)
 \le\min\left\{2{N\choose3}+N^2(N-1),\frac{B_N}{\log X}\right\}.
                                                                    \tag{17}
\]

Proof: internal first-window collisions divide `prod_(i=m+1)^n i-1`;
internal reflected-window collisions divide the same product minus
`(-1)^(n-m)`; and cross collisions divide `n!m!-(-1)^(m+1)`. The unique
identically zero integer is the mandatory `(n,m)=(1,1)` cross pair; remove
it before interchanging the finite sums of divisors. The stated integer
bound follows from at most `h-1` prime divisors `>X` for either internal
pair of gap `h`, and at most `n+m-2` for the cross integer. For the latter,
`n!m!+1<=2N^(n+m-2)<=N^(n+m-1)<=X^(n+m-1)`. For the reflected internal
pair with `h>=2`, the distinct factors include one at most `N-1`, so
`product+1<=N^(h-1)(N-1)+1<N^h`; the case `h=1` is `<X` separately.
The log bound follows from `log(product+1)<=h log N+log 2` and
`log(n!m!+1)<=(n+m)log N+log 2`.

Since `0<=(2N-1)-|A(B_p)|<=C_B-1`, (17) gives almost-all exact
`|A(B_p)|=2N-1` when `N^3 log(2N)=o(X)`, and almost-all
`|A(B_p)|=2N-1-o(N)` when `N^2 log(2N)=o(X)`. The two sets of indices are
separated by almost `p`, but both are still sublinear in size.

## 5. Fixed gaps, resultant overlaps, and a density-one deficit

Let `F_h(Z)=prod_(i=1)^h(Z+i)-1` and `rho_h(p)=#{z in F_p:F_h(z)=0}`.
Each `F_h` is irreducible over `Q`: a monic integer factorization `GH`
would give `G(-i)+H(-i)=0` for the `h` distinct integers `-1,...,-h`,
although `G+H` is nonzero of degree `<h`. For `h<p`, roots have
representatives `0<=z<=p-1-h`; hence the actual gap count is

\[
 c_h(p)=\rho_h(p)-1_{p\mid h!-1}.                              \tag{18}
\]

Chebotarev (or the prime ideal theorem) gives `E_X rho_h -> 1` for each
**fixed** `h`. For fixed `h>=2`, the boundary in (18) vanishes for all
large `p`, and `E_X c_h ->1`; for `h=1`, `c_1=0` identically. These
fixed-degree limits cannot be summed through `h~p`. The elementary
`c_h<=h` shows that gaps `h<=H=o(sqrt(p))` contribute only `o(p)` collision
pairs even before overlaps are removed.

There is a useful strengthened resultant sieve. Let `nu_(d,e)(p)` be the
number of common roots of `F_d,F_e` modulo `p`. Irreducibility and distinct
degrees give nonzero `R_(d,e)=Res(F_d,F_e)`. In fact

\[
 \nu_{d,e}(p)\le v_p(R_{d,e}).                                 \tag{19}
\]

For (19), reduction of the integral Sylvester matrix has nullity equal to
the degree of the polynomial gcd modulo `p`, which is at least the number of
distinct common roots. Smith normal form makes the `p`-adic valuation of the
nonzero determinant at least that nullity. Each complex root `alpha` of
`F_d` satisfies `|alpha|<=d+1`, and `F_e(alpha)=P_(e-d)(alpha+d)-1`, so

\[
 |R_{d,e}|\le2^d(2H+1)^{d(e-d)},\qquad 1\le d<e\le H.
\]

Therefore

\[
 \boxed{\quad
 \sum_{p>X}\sum_{1\le d<e\le H}\nu_{d,e}(p)
 \le\frac{{H+1\choose3}\log2+{H+2\choose4}\log(2H+1)}{\log X}
 \ll\frac{H^4\log(2H)}{\log X}.
 \quad}                                                          \tag{20}
\]

This counts common **roots**, not just bad primes; it improves the extra
factor `H` from bounding each `nu` by a degree times the number of prime
divisors. Again the interchange is finite because all resultants are
nonzero. Put `D_p=q-|A_p|`. For `H<p`, Bonferroni on nonfinal starting
indices gives

\[
 D_p\ge \sum_{d=2}^H\rho_d(p)
       -\sum_{d=2}^H1_{p\mid d!-1}
       -\sum_{2\le d<e\le H}\nu_{d,e}(p).                       \tag{21}
\]

The total boundary loss over `p>X` is at most
`O(H^2 log(2H)/log X)`. After division by `pi_X`, (20)'s overlap loss is
`O(H^4 log(2H)/X)`. Thus it would be `o(H)` for
`H^3 log(2H)=o(X)`, **if** one could estimate the first root sum uniformly
in such a growing range. The fixed-degree Chebotarev theorem does not do
that, and `H=o(X^(1/3))` still supplies only a sublinear deficit.

A qualitative density-one consequence is available unconditionally. For a
fixed `H`, sum over prime gap degrees `ell<=H` and put
`S_H(p)=sum rho_ell(p)/ell`, `mu_H=sum 1/ell`. For distinct prime degrees
`ell,m`, every orbit of the joint Galois group on the two root sets has
size divisible by both coprime degrees, hence has size `ell*m`; Chebotarev
and Burnside give `E rho_ell rho_m ->1`. Also `rho_ell^2<=ell rho_ell`,
so `E S_H ->mu_H` and `limsup Var(S_H)<=mu_H`. For all sufficiently large
`p` depending on this **fixed** `H`, the finitely many resultants and
boundary integers are not divisible by `p`, so (21) gives
`D_p>=sum rho_ell>=S_H`. Thus for fixed `M<mu_H`,

\[
 \overline{dens}_{p}\{D_p\le M\}
 \le\frac{\mu_H}{(\mu_H-M)^2}\longrightarrow0 \quad(H\to\infty).
\]

Accordingly `D_p -> infinity` in prime density. A quantitative extension
is derived separately in `Submission/DensityOneDeficit.md`: with
`G(t)=sqrt(log log t)/(log log log t)^(3/2)` for sufficiently large `t`,
for every fixed `epsilon>0` all but `O_epsilon(pi(X)/G(X))` sufficiently
large primes `p<=X` have `D_p>=(1-epsilon)G(p)`. It uses uniform effective
prime-ideal estimates and a doubly transitive subfamily of prime degrees. Both statements are
sublinear and prove neither a linear deficit nor (3). For an explicit
illustration of fixed-gap fluctuations, for `p>5` the gap-2 count is exactly
`c_2(p)=1+(5/p)`, so it is 0 or 2 on prime sets of density 1/2 each; its
contribution to the normalized collision count is only `O(1/p)`, and it
does not by itself control `x_p`.

## 6. Function-field analogues: useful but not automatically faithful

Let `A=F_q[T]`, `P` be monic irreducible of degree `D`, and let
`Q=q^D`. Choose an ordering `b_1,...,b_(Q-1)` of the nonzero polynomials of
degree `<D`, putting the `q-1` units first, and let
`F_n=prod_(i<=n)b_i`. For a fixed consecutive index interval `I` of length
`N` starting at index at least `q-1`, the product in every quotient
`F_n/F_m` contains a nonconstant factor. Thus the difference from 1 is a
nonzero polynomial of degree at most `(n-m)(D-1)`. Each degree-`D`
irreducible divisor uses `D` degrees, so exactly as in (16),

\[
 \sum_{\deg P=D} C_2(I;P)\le {N\choose3}.                     \tag{22}
\]

Each `b_i` is nonzero modulo every such `P` and the list is a permutation
of the nonzero field elements. Since the number of such `P` is
`(1/D)sum_(e|D) mu(e)q^(D/e) ~q^D/D`, (22) gives the same injection and
near-injection exponents in the number of prime polynomials. It still does
not control the full image or cross-window collisions.

A different standard function-field factorial actually has the wrong
full-image constant. Let `D_0=1`, let `D_i` be the product of the monic
polynomials of degree `i`, and for the base-`q` expansion
`n=sum n_i q^i` define Carlitz's factorial
`Pi(n)=prod D_i^(n_i)`; see arXiv:1605.04235, §2. For every degree-`D`
irreducible `P`, all `D_i`, `i<D`, are nonzero modulo `P`, and `Pi(n)`
is independent of the last digit `n_0`. Consequently

\[
 \frac1{q^D}\left|\{\Pi(n)\bmod P:1\le n<q^D\}\right|
 \le\frac1q\le\frac12<1-\frac1e.                              \tag{23}
\]

This is a fixed positive deviation for **all** primes in the Carlitz
analogue, not for rational primes. The analogue is not the original ordered
partial-product problem: for example `Pi(qk+r)=Pi(qk)` for every
`0<=r<q`. Thus neither a function-field theorem nor an average over random
orders can be transferred without proving the missing structural comparison.

## 7. Why the global question remains open

For `m<n<2X`, the quotient in (2) is bounded by `(2X)^(n-m)`, so the
bare large-prime-divisor bound gives at most `O(n-m)` prime divisors in
`(X,2X]`. Summing over all `m,n` gives `O(X^3)`. The random-scale global
pair count summed over the same primes is of order `X^2/log X`; even the
known pointwise factorial bound `C_2(p)=O(p^(3/2))` from
Garaev--Luca--Shparlinski is stronger than this bare divisor estimate.
With `N` comparable to `X`, (8) and (13) are far beyond the useful range.
The rational-window proof becomes especially ineffective for cross pairs
at unrelated rational centers: Wilson no longer cancels their unknown
factorial base, and finite many sublinear windows do not cover a positive
fraction of the full sequence.

A proof of a global mean, its variance, or a fixed positive density of
deviations would therefore require a substantially stronger uniform
large-divisor/bilinear estimate, or a different way to control the
long-range overlaps. Neither the random model nor the fixed-gap root
average supplies it. The Poisson collision-moment limits are sufficient
but not necessary for Erdős 478.

## Verification and references

* `python3 Submission/check_prime_averaging_478.py` checks 14,970 moving-
  window congruences, exact sums over all large prime divisors for 30
  finite parameter choices, 176 rational-product multiplicity patterns,
  1,456 reflected-window prime examples, all endpoint divisor sums for
  `N<=8`, exact global first/second moment identities at small `X`, and
  1,113 resultant-valuation cases. It includes `Res(F_3,F_5)=-101` and
  the nontrivial reflected-window example `p=4889`, `N=50`, `a/b=1/3`,
  where `K_p=3`. For `(a,b,N,X)=(1,3,6,72)` it factors all possible
  nonzero target differences: 82 candidate primes remain, and exactly
  `p=139` has `K_p>=3`, with `K_p=3`. Thus the entire left side of (12)
  equals 3 in that case. These are finite consistency checks, not proofs.
* `sage Submission/check_prime_averaging_carlitz.sage` checks 55 Carlitz
  prime-polynomial cases and 1,218 ordered-polynomial interval estimates.
* The factorial support question and distinctions from random maps are
  described by Cobeli--Zaharescu, arXiv:2011.07582; the short-gap
  prime-ideal method is in Klurman--Munsch, arXiv:1505.01198; and the
  `O(p^(3/2))` collision bound is in Garaev--Luca--Shparlinski,
  arXiv:math/0403422. Carlitz factorial notation is in
  arXiv:1605.04235. No complete literature novelty search was possible.
