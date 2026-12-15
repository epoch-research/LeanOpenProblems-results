# Factorial phases: character-averaged Gowers bounds and the singleton barrier

## Status and notation

No proof or disproof of Erdős 478, no all-prime `C_2=O(p)`, and no
factorial Poisson-marginal theorem are claimed. The specification was not
modified. The first result below is an elementary, all-prime power saving
for **character-averaged Gowers norms of every fixed order**. It is not a
sharp estimate for the frequency needed by the collision moment. We also
give a slightly sharper explicit `p^(3/2)` collision constant, a
prime-gap/target variance estimate, and a concrete explanation of the
singleton obstruction. The character-average result has not been checked
against the entire literature; no novelty claim is made.

Let `p` be an odd prime, `m=p-1`, `g` a primitive root, and
`f_n=n! (mod p)`. We count `n=1,...,m`, put

\[
 r(a)=\#\{n:f_n=a\},\quad
 C_j=\sum_{a\in\mathbb F_p^*}{r(a)\choose j},\quad
 S_\chi=\sum_{n=1}^m\chi(f_n).
\]

Then

\[
 C_2=\frac1{2m}\sum_{\chi\ne1}|S_\chi|^2.                 \tag{1}
\]

The Poisson second-moment prediction is
`sum_(chi!=1)|S_chi|^2=m(m-1)+o(p^2)`, equivalent to
`C_2=(m-1)/2+o(p)`. This is a distinct moment assertion: neither it alone
nor the support-density statement implies the other.

For cyclic additive-time analysis put `b(x)=n!` where `n` is the
representative of `x in F_p` in `[0,p-1]`, and set
`A_chi(x)=chi(b(x))`. In particular `b(0)=1`, `b(-1)=-1`; the function is
nonzero everywhere. Write `Delta_h F(x)=F(x+h) conjugate(F(x))` for a
unit-modulus phase and use normalized Gowers norms on `F_p`.

## 1. An all-order L2-over-characters theorem

**Theorem.** For every fixed `s>=2`, uniformly over odd primes,

\[
 \boxed{\quad
 \frac1{p-2}\sum_{\chi\ne1}\|A_\chi\|_{U^s(\mathbb F_p)}^{2^s}
 \ll_s p^{-1/2}.\quad}                                    \tag{2}
\]

More explicitly, for `p>s-1`, with `k=s-1` and
`D_k=2^k(3+2^k)`, the left side is at most
`2 D_k/sqrt(p)+k/p`. Thus, for every `0<eta<1/2^(s+1)`, all but
`O_s(p^(1/2+2^s eta))` characters have
`||A_chi||_(U^s)<=p^(-eta)`. The theorem gives collective uniformity,
not the Poisson collision constant.

**Proof.** For a vector `h=(h_1,...,h_k)` define the field-valued
multiplicative derivative

\[
 B_{\mathbf h}(x)=
 \prod_{\omega\in\{0,1\}^k}
 b(x+\omega\cdot\mathbf h)^{(-1)^{k-|\omega|}}.
\]

It is always nonzero. If one `h_i=0`, `B_h=1`. Assume all `h_i!=0`.
The unit difference of `b` is

\[
 b(x+1)/b(x)=\begin{cases}x+1,&x\ne-1,\\-1,&x=-1.\end{cases}
\]

Consequently, away from the at most `2^k` exceptional edges
`x=-1-omega.h`,

\[
 \frac{B_{\mathbf h}(x+1)}{B_{\mathbf h}(x)}
 =R_{\mathbf h}(x):=
 \prod_\omega(x+1+\omega\cdot\mathbf h)^{(-1)^{k-|\omega|}}.
\]

Writing `Q=2^(k-1)`, its formal expansion at infinity, for `p>k`, is

\[
 R_{\mathbf h}(X)=1+
 \frac{(-1)^{k+1}(k-1)!\prod_i h_i}{X^k}+O(X^{-k-1}). \tag{3}
\]

This follows from finite differences of powers: the alternating sum of
`(1+omega.h)^j` is zero for `j<k` and `k! product(h_i)` for `j=k`.
Repeated subset sums do not affect the nonzero coefficient in (3).

Cut the circle `F_p` at the exceptional edges, obtaining at most `2^k`
ordinary arcs. On one such arc, a collision
`B_h(x+j)=B_h(x)` for `1<=j<p` implies

\[
 \prod_{v=0}^{j-1}R_{\mathbf h}(x+v)=1.
\]

Before cancellation numerator and denominator are monic of degree `Qj`;
by (3), their difference is a nonzero polynomial of degree `Qj-k` and
leading coefficient
`j (-1)^(k+1)(k-1)! product(h_i)`. Hence each arc has at most `Qj`
collisions at distance `j`.

If an interval word of length `N` has at most `Qj` collisions at each
positive gap `j`, sliding windows of length `H` give

\[
 E_I:=\sum_a r_I(a)^2\le
 \frac{N+H-1}{H^2}\left(NH+\frac{Q(H^3-H)}3\right).
\]

Taking `H=ceil(sqrt(N))` gives `E_I<=(3+2Q)N^(3/2)`.
Cauchy over the at most `2^k` arcs yields

\[
 E(B_{\mathbf h}):=\#\{x,y:B_{\mathbf h}(x)=B_{\mathbf h}(y)\}
 \le D_k p^{3/2}.                                          \tag{4}
\]

Multiplicative-character orthogonality then implies

\[
 \frac1{p-2}\sum_{\chi\ne1}
 \left|\frac1p\sum_x\chi(B_{\mathbf h}(x))\right|^2
 \le 2D_k p^{-1/2}.
\]

Finally,

\[
 \|A_\chi\|_{U^s}^{2^s}
 =\mathbb E_{h_1,...,h_{s-1}}
 \left|\mathbb E_x\Delta_{h_1}\cdots\Delta_{h_{s-1}}A_\chi(x)\right|^2.
\]

The tuples with a zero direction have proportion at most `k/p`. Averaging
proves (2). Small primes can be absorbed into the `s`-dependent constant. □

For `s=2`, this is an `O(p^(-1/2))` **character average** of the fourth
power of the `U^2` norm. Garaev--Luca--Shparlinski's uniform bound with an
additive linear twist gives instead the individual estimate
`||A_chi||_(U^2)^4 << p^(-1/4) sqrt(log p)`; the two statements address
different averages. For `s>=3`, (2) gives a higher-order power saving for
almost all characters without a bounded-conductor assumption on the long
first differences.

### An exact unit-direction computation

Let `u_chi(x)=Delta_1 A_chi(x)`, and extend multiplicative characters to 0
by zero. For nonprincipal `chi`, `epsilon=chi(-1)=+/-1`,

\[
 u_\chi(x)=\chi(x+1)+\epsilon\,1_{x=-1}.
\]

The full-field Costas/Jacobi identity and the two boundary terms give,
for each nonzero `h`,

\[
 \sum_x u_\chi(x+h)\overline{u_\chi(x)}
 =-1+\epsilon\chi(h)+\overline{\chi(h)}.                  \tag{5}
\]

Thus exactly

\[
 \|u_\chi\|_{U^2}^4=\frac{p^2+c_\chi(p-1)}{p^3},\qquad
 c_\chi=\begin{cases}3,&\chi^2\ne1,\\3+2\chi(-1),&\chi^2=1.\end{cases}  \tag{6}
\]

In particular this is `1/p+O(p^-2)`, uniformly in `chi`, the smallest
possible order for a unimodular phase.

### Weil--Gowers control of every short derivative direction

There is a corresponding all-order, **individual-character** estimate. For
`1<=h<=p-1`, let `ell=min(h,p-h)`. For every `s>=2` and nonprincipal `chi`,

\[
 \boxed{\quad
 \frac1p\le\|\Delta_h A_\chi\|_{U^s}^{2^s}
 \le\frac{3\cdot4^{s-1}\ell^2}{p}.\quad}                \tag{6a}
\]

In particular every fixed nonzero `h` has the optimal `Theta_s(1/p)`
Gowers-power scale, uniformly in `chi`; (6) is sharper when `h=1, s=2`.
The upper bound is also useful for `ell=o(sqrt(p))`, but it is vacuous
for macroscopic directions. This is not a norm bound for `A_chi` itself.

**Proof.** Translation and conjugation preserve the Gowers norm, and
`Delta_(-h) A(x)=conjugate(Delta_h A(x-h))`; thus it is enough to take
`h=ell`. For `P_ell(X)=prod_(j=1)^ell(X+j)`, the phase `Delta_ell A_chi`
agrees with `chi(P_ell(x))`, with `chi(0)=0`, except at the `ell` cyclic
boundary crossings. Replacing one bounded function by the other changes a
`U^s` power by at most `2^s ell/p`, by telescoping its cube product.

Write `k=s-1` and `D=2^k ell`. In a `k`-fold derivative of `chi(P_ell)`,
the `D` prospective zero and pole locations are distinct unless one of
at most `binom(D,2)` nontrivial linear equations in the `k` directions
holds. A pair from the same shifted polynomial cannot coincide because
`ell<p`. Thus the exceptional direction vectors have proportion at most
`binom(D,2)/p`. Outside them, the underlying rational function has `D`
distinct simple zeros and poles and is not an `ord(chi)`-th power. The
complete multiplicative-character Weil bound is at most `D sqrt(p)`,
uniformly in `chi`. The squared-correlation form of the Gowers norm gives

\[
 \|\chi(P_\ell)\|_{U^s}^{2^s}
 \le\frac{D^2+\binom D2}{p}.
\]

Adding the boundary term and using `D>=2` gives (6a). For the lower
bound, in the same squared-correlation identity the first derivative
direction is zero with probability `1/p`, and then the correlation equals
1 because `Delta_h A_chi` is unimodular. □

These estimates control only short individual directions. For example,
their total contribution to `||A_chi||_(U^(s+1))^(2^(s+1))` from
`1<=min(h,p-h)<=H<=m/2` is `O_s(H^3/p^2)`; the remaining macroscopic
`h` are not controlled at the same scale.

## 2. An explicit improvement of the existing collision constant

For `1<=h<m` put `c_h=#{1<=n<n+h<=m:f_n=f_(n+h)}`. The polynomial
`prod_(j=1)^h(X+j)-1` gives `c_h<=h`; set `c_h=0` for `h>=m`. For every
integer `H>=1`, the following finite bound holds:

\[
 \boxed{\quad m+2C_2\le(m+H-1)\frac{H+1}{4}
 \left[1+(2m-1)\tan^2\!\frac{\pi}{2(H+1)}\right].\quad} \tag{7}
\]

Choose `H` nearest to `pi sqrt(m/2)`. It follows that, uniformly in `p`,

\[
 \boxed{\quad C_2\le \frac{\pi}{4\sqrt2}m^{3/2}+O(m)
       =(0.55536036...+o(1))m^{3/2}.\quad}                 \tag{8}
\]

This is only a leading-constant gain over the `O(p^(3/2))` theorem of
Garaev--Luca--Shparlinski and the uniform-window constant `1/sqrt(3)` in
`CostasObstructions.md`. It does not improve the exponent and is not a
claim of novelty in the literature.

**Proof of (7).** Use weights
`w_j=sin(pi(j+1)/(H+1))`, `0<=j<H`, on all windows meeting the index
interval. Put `W=sum_j w_j`. Cauchy over windows yields

\[
 W^2(m+2C_2)\le(m+H-1)\left[m\sum_jw_j^2+
 2\sum_{1\le h<H}c_h\sum_jw_jw_{j+h}\right].
\]

Use `c_h<=h` and `w_j>=0`. With `theta=pi/(H+1)`,

\[
 W=\cot(\theta/2),\quad \sum_jw_j^2=(H+1)/2,\quad
 \sum_{i,j}|i-j|w_iw_j=
 \frac{(H+1)\cos\theta}{4\sin^2(\theta/2)}.
\]

Substitution gives (7); the asymptotic minimization gives (8). □

The sine coefficient is asymptotically optimal **within this particular
nonnegative, translation-invariant window argument after replacing every
`c_h` by `h`**. Indeed, for any probability density `f`,

\[
 \left(\int f^2\right)
 \left(\iint|x-y|f(x)f(y)dxdy\right)\ge\pi^2/32.
\]

To prove this set `u=2F-1`, where `F` is the distribution function, and
use Cauchy on `u'` and `sqrt(1-u^2)`; the integral of the latter against
`du` from `-1` to `1` is `pi/2`. Equality is the compactly supported
cosine density. A discrete weight vector embeds as a piecewise-constant
density, changing the distance energy by `(1/3) sum_j w_j^2`; this is
negligible at the `sqrt(m)` scale. This does **not** rule out signed
weights, other inequalities, or use of extra factorial/Costas structure.

## 3. Almost all targets are typical; the actual target 1 can be maximal

Let `J` be the odd primes at most `H`, `L=|J|`, and
`P_h(X)=prod_(j=1)^h(X+j)`. For `a!=0` define

\[
 R_H(a)=\sum_{h\in J}\#\{x\in\mathbb F_p:P_h(x)=a\},\quad
 \mu_H=\sum_{h\in J}\frac{p-h}{p-1}.
\]

For `H<p-2`, the prime-degree curve estimates of
Grebennikov--Sagdeev--Semchankau--Vasilevskii give

\[
 \sum_{a\ne0}(R_H(a)-\mu_H)^2
 =Lp+O(L^2H^2\sqrt p).                                     \tag{9}
\]

Indeed, for distinct odd prime degrees `h,k`, the curve
`P_h(x)=P_k(y)` is absolutely irreducible; for equal degree its quotient
by `x-y` is absolutely irreducible. The cited paper gives `p+O(H^2 sqrt p)`
points for these curves. Remove the at most `H^2` zero pairs and subtract
the principal-character contribution. Character orthogonality is exactly
(9), not merely a pointwise Weil bound.

It follows that, for fixed `epsilon>0`, the number of nonzero targets
with `|R_H(a)-mu_H|>epsilon L` is

\[
 O_\epsilon(p/L+H^2\sqrt p).                               \tag{10}
\]

Thus if `H->infinity` and `H=o(p^(1/4))`, all but `o(p)` targets have
`R_H(a)=(1+o(1))L`. For natural factorial gaps, delete the possible
`x=0` root; this changes at most `L` targets.

**The target 1 can nevertheless be maximally exceptional for actual
factorials.** For each fixed `H`, take the splitting field of all
`P_h(X)-1`, `h in J`. These polynomials are separable over `Q`: in fact
each is irreducible, since a factorization into monic nonconstant integer
polynomials `G,K` would give `G(-j)+K(-j)=0` at all `h` points `-j`,
impossible for a nonzero polynomial of degree below `h`. Chebotarev gives
arbitrarily large primes splitting this finite field completely. For each
`H`, discard the finitely many primes dividing the discriminants of the
polynomials `P_h-1`, then choose such a prime `p_H` larger than
`exp(H^2)` and `H!`, with the `p_H` increasing. Then every `P_h-1` has all
`h` distinct roots modulo `p_H`; none is `0` or a wrapped endpoint, so all
are valid factorial-collision starts.
Consequently

\[
 R_H(1)=\sum_{\substack{h\le H\\h\text{ odd prime}}}h
 \sim\frac{H^2}{2\log H},\qquad
 R_H(1)/L\sim H/2\to\infty.                                \tag{11}
\]

The same primes satisfy the hypotheses of the almost-all-target
statement. This is a rigorous example of the failure to pass from average
target control to the needed singleton. The selected primes can be vastly
larger than `H`; the certified collisions are `o(p)` and (11) does not
contradict the Erdős limit or prove a fixed-proportion deficit.

## 4. A genuine iid-Poisson obstruction, not a marginal disproof

Wilson reflection gives the exact identity

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1})\qquad(a\ne0).            \tag{12}
\]

Reflecting `[1,m]` to `[0,m-1]` changes the endpoints from `-1` to `1`,
which lie in the same sign class. Consequently, if `a` is uniform in
`F_p^*`, the law of
`(r(a),r(-a),r(a^-1),r(-a^-1))` is supported on the hyperplane
`x_1+x_2=x_3+x_4`. Four independent `Poisson(1)` variables lie off it
with probability

\[
 1-e^{-4}I_0(4)=0.7929980787...,
 \quad I_0(4)=\sum_{j\ge0}\frac{4^j}{(j!)^2}.
\]

Hence the total-variation distance from four independent Poisson variables
is at least this constant, for every odd `p`. At the stronger time-sequence
level, Wilson also implies `A_chi(-1-x)=conjugate(A_chi(x))` for even
multiplicative characters. With the convention
`widehat A_chi(a)=sum_x A_chi(x)e_p(-ax)`, the
additive-time Fourier coefficients obey

\[
 \overline{\widehat A_\chi(a)}=e_p(-a)\widehat A_\chi(a).
\]

These are true fixed-proportion obstructions to an **iid joint** model,
not to Poisson one-point occupancy. For instance, with independent
`Poisson(1/2)` variables `X,Y,Z,W`, the four counts
`(X+Z,Y+W,Y+Z,X+W)` satisfy (12) and each is `Poisson(1)`.

## 5. A synthetic barrier with ideal-scale Gowers norms

The following countermodel is not a factorial word. It proves that even
`O_s(1/p)` fixed-order character-averaged Gowers powers, Wilson
reflection, the gap bounds `c_h<=h`, and uniform `o(p)` time-frequency
cancellation do not by themselves yield a linear collision bound. The
model can have the conjectured support density. It **fails both the
increment permutation and full Costas**, so it does not rule out a proof
using those additional facts.

Fix any `0<=alpha<1`. For all sufficiently large odd primes put `m=2t`;
let `q` be the largest odd prime with `q^2<=t-2-floor(alpha t)` and set
`L=t-q^2-2`. The prime number theorem gives `q^2/t->1-alpha` and
`L/t->alpha`. There are `(m-O(1))/4` generic orbits
`{a,-a,a+t,t-a}` in `Z/mZ`. Partition the `L` filler positions of the
first half into consecutive pairs within each parity subsequence, with at
most two singletons. Choose `2q+L/2+O(1)` distinct generic orbits uniformly
without replacement, and
one uniform element from each. The count of required orbits is less than
the available count for large `p`, since `alpha<1`. Call the first `2q`
labels `z_(e,b)` (`e=0,1`, `0<=b<q`). Set

\[
 S_0=S_1=0,\quad
 S_{2+aq+b}=z_{a\bmod2,\ b+a^2\bmod q}
 \quad(0\le a,b<q).
\]

For a filler pair with label `w`, assign the values `w,w+t` to its two
positions; for a singleton assign `w`. Put `S_t=0` if `t` is odd and
`S_t=t/2` if `t` is even, set `S_m=t`, and impose
`S_(m-n)=(n+1)t-S_n`. Finally take `x_n=g^(S_n)`. This satisfies Wilson
exactly. The two entries of a filler pair and their Wilson reflections
are the four different elements of their generic orbit, since the two
positions have the same parity. Hence every filler value occurs only once.

Within the `q`-by-`q` block, if `d=uq+v`, `0<=v<q`, an equality uses
one even row shift. For `d<q` there are no collisions; for `d=q+v`
there are at most `v`; for `d>=2q` there are at most `q`, since
`2sa+s^2+v=0 (mod q)` has at most one row `a`. Hence twice the block
collision count is at most `d`. Reflected block collisions are at most
another copy; distinct generic orbits prevent collisions between different
blocks and the filler. The finitely many fixed zero/midpoint collisions
have gaps beyond the block span. Therefore every `c_d<=d`. Yet

\[
 C_2\ge q(q-1)^2/4
  \sim\frac{(1-\alpha)^{3/2}}{8\sqrt2}m^{3/2},\qquad
 |\{x_1,\ldots,x_m\}|=2L+O(q+1)=(\alpha+o(1))m.
\]

In particular `alpha=0` gives support `o(m)`, while
`alpha=1-1/e` has the *conjectured* support density but still has
`C_2\gg m^{3/2}`. This exhibits the difference between the support and
second-moment assertions, but only in the weakened model.

The same-colored cycles in two even rows share at least one triple of
consecutive labels when `q>=5`, giving repeated consecutive multipliers
and repeated lag-one differences of multiplier logs. Thus the model is
not full Costas and its multipliers are not a permutation.

The model in fact meets the **ideal** fixed-order Gowers-power scale:
for each nonprincipal `chi` and fixed `s>=2`,

\[
 \mathbb E_{\rm labels}\|A_\chi\|_{U^s}^{2^s}\ll_s p^{-1}, \tag{13}
\]

where here `A_chi(x)=chi(x_x)`. To prove this, let `sigma(x)` be the
generic-orbit label of the value at time `x`, using special labels for
the finitely many nongeneric positions. Reflection gives
`sigma(-1-x)=sigma(x)`. Put

\[
 D(h)=\#\{x:\sigma(x+h)=\sigma(x)\},\quad
 T(z)=\#\{x:\sigma(z-x)=\sigma(x)\}.
\]

In this construction `D(0)=p`, `D(h)<=p`, and
`D(h)<=8q+O(1)` unless `h` is `0` or `+/-2`. For the last claim, an
ordinary gap contains at most `q` equal-orbit pairs inside either copy of
the main block. Between a block and its reflection, a given gap fixes the
sum of the two original indices; for each of `q` row choices and at most
two carries, the label equality determines the column because `2` is
invertible modulo `q`. Thus there are at most `2q` cross pairs. In the
filler, within-half pairs have gap 2, and at most three cross-reflected
pairs have any given gap. The fixed endpoints add `O(1)`, and a cyclic
gap combines at most two ordinary gaps. Therefore

\[
 \sum_hD(h)=O(p^{3/2}),\qquad
 \sum_hD(h)^2=O(p^2),\qquad T(z)=D(-1-z).                \tag{14}
\]

Now take four distinct vertices of a random additive `s`-cube. Their
four time forms are either independent uniform, or form a uniform
parallelogram: over odd characteristic four affinely dependent binary
cube vertices necessarily form a parallelogram. For the latter fact,
flip coordinates to put one vertex at zero and write a fourth as `au+bv`.
The coordinate patterns `(u_i,v_i)` force `a,b` to be `0,1` or `-1`;
the only nontrivial possibilities give a parallelogram. The probability
that two specified disjoint vertex pairs have equal orbit labels is
`O(1/p)` in either case. In the independent case this follows by squaring
`sum_h D(h)/p^2`; for a parallelogram the two parallel pairings are counted
by `sum_h D(h)^2/p^3` and the diagonal pairing by
`sum_z T(z)^2/p^3`. Coincident cube vertices and special positions occur
with probability `O_s(1/p)`.

For a nonprincipal character, if some generic orbit occurs only once in
the cube, condition on the other orbit labels: its random orientation and
remaining orbit population have character mean `O_s(1/p)`, because the
sum over all generic elements is `O(1)` and only `O_s(1)` orbits were
removed. If no orbit occurs only once, there are two disjoint equal-orbit
pairs; their probability is `O_s(1/p)` by the preceding paragraph. This
proves (13). Markov and a union bound with summable, `s`-dependent
thresholds select labels for which all fixed-order character averages
are `O_s(1/p)` simultaneously; the zero-direction contribution gives the
matching lower bound `1/p`. Moreover, bounded-differences concentration
for the randomly assigned distinct orbits gives simultaneously

\[
 \max_{\chi\ne1,\,a\in\mathbb F_p}
 \left|\sum_{x\in\mathbb F_p}\chi(x_x)e_p(ax)\right|
 \ll p^{3/4}\sqrt{\log p}=o(p).
\]

For this concentration, reveal the random orbit assignments in decreasing
order of their time multiplicities `n_c`. Changing one revealed orbit or
its orientation alters the corresponding Doob conditional expectation
by `O(n_c)`: the future labels are still uniformly sampled from the
remaining orbit population, and their average remaining multiplicity is
at most `n_c`. Azuma's inequality therefore has variance proxy
`sum_c n_c^2=O(p^(3/2))`. The expectation of each fixed transform is
`O(1)`, since a nonprincipal character sums to at most `O(1)` on all
generic elements. A union bound over `O(p^2)` transforms finishes.

Thus even ideal fixed-order character-averaged Gowers powers and uniform
fixed-character `o(p)` cannot imply `C_2=O(p)` without additional
structure. This is a countermodel to those inputs only, not to full
factorial Costas; it is not asserted to satisfy the exact unit-direction
correlation (5) or the uniform bound (6a).

A complementary model is a uniform quotient permutation `S_1,...,S_t`
modulo `t`, with `S_1=0`, `S_t=t/2` and independent lifts, reflected by
Wilson (for `p=1 mod 4`). Both halves are injective, hence `c_h<=h`;
its mean collision count is `m/4`, its variance is `O(m)`, and its image
has density `3/4+o(1)` in probability. For each nonprincipal `chi` its
fixed-order Gowers moments are `O_s(1/p)` in expectation, and its
time-additive Fourier sums are `O(sqrt(p log p))` uniformly with high
probability. To see the Gowers bound, all but `O_s(1/p)` additive cubes
have vertices with distinct nonexceptional first-half anchors, even after
reflection. At such anchors, an odd character has an independent
mean-zero lift sign; an even nonprincipal character is a nontrivial
quotient character evaluated on a sample without replacement, which
differs from independent uniform draws by `O_s(1/p)`. For the Fourier
bound, use Hoeffding for the lift signs and bounded differences for the
random quotient permutation, then take a union bound over characters and
time frequencies.

One can even tune this second model to have the **conjectured support**
with the wrong collision constant, while retaining the same analytic
bounds. Pair the quotient labels `q,-q` with first-half anchors `i,j`.
If `i,j` have opposite parity, exactly one of their two possible
reflected collisions occurs. If their parity is the same, choose the
lift signs so that both collisions occur with probability `theta` and
neither with probability `1-theta`, while keeping an unbiased random
sign for each pair. Put `N=(t-2)/2` and let `M_s` be the number of
same-parity pairs. The random quotient permutation induces a uniform
perfect matching of `N` even and `N` odd positions, so
`E M_s=N(N-1)/(2N-1)` and `Var M_s=O(N)`. Conditional on the matching,
`C_2=1+(N-M_s)+2 Binomial(M_s,theta)`. Therefore, in probability,

\[
 \frac{C_2}{m}\longrightarrow\frac18+\frac\theta4,\qquad
 \frac{|\{x_1,\ldots,x_m\}|}{m}\longrightarrow
 \frac78-\frac\theta4,\qquad C_3=0.
\]

Set `theta=4/e-1/2`. The support limit is exactly `1-1/e`, but
`C_2/m->1/e`, not `1/2`, and `C_3=0`. For odd characters two sampled
anchors may now share a lift sign only when their quotient labels are
opposites, an `O_s(1/p)` exceptional event; the even-character argument
is unchanged. Independent unbiased base signs across quotient pairs and
permutation concentration give the same Fourier bound. Fixing `S_2=1`,
`S_3=2`, `S_4=3` before sampling the other quotient labels forces three
identical successive multipliers and hence violates lag-one Costas;
fixing these finitely many anchors changes the asymptotics and bounds
only by the stated error terms. Markov and a summable union bound select
deterministic models satisfying the fixed-order character-average scales
simultaneously.

Both displayed constructions have repeated lag-one multiplier-log
differences. Thus they actually *fail* (5) for at least one character:
if (5) held for all nonprincipal characters, its `h=1` case and Fourier
inversion would force the cyclic derivative-ratio exponents to contain
each residue once, with `t` occurring one additional time. The two fixed
boundary ratios account for exponents `0,t`, leaving every nonzero
exponent exactly once in the interior. Neither model is asserted to
satisfy the uniform bound (6a) or full factorial Costas.

## 6. Why the main target remains open

The second moment requires a **sharp aggregate at additive-time frequency
zero**:

\[
 \sum_{\chi\ne1}|S_\chi|^2=m(m-1)+o(p^2).
\]

Here `widehat A_chi(0)=1+S_chi`, since the cyclic phase includes `0!`.
The theorem (2) is a higher-order averaged uniformity statement, but it
neither provides this constant nor makes the special target `1` typical.
For example, bounding the zero coefficient by `U^2` and applying Cauchy
to (2) gives only `C_2=O(p^(7/4))`, weaker than (8). Even ideal `O(1/p)`
character-averaged `U^2` fourth moments would, through Cauchy alone, give
only the old `p^(3/2)` scale for `C_2`. The high-energy model has that
ideal scale for every fixed Gowers order and saturates the `p^(3/2)` loss;
the complementary model has the wrong linear constant. At the gap
level, writing `c_h` for singleton collisions,

\[
 C_2=\frac{m-1}{2}+
 \sum_{h=1}^{m-1}\left(c_h-\frac{m-h}{m}\right).
\]

The desired asymptotic needs signed cancellation across macroscopic gaps.
Summing per-gap absolute values cannot prove it: since `c_h` is integral,
`sum_h |c_h-(m-h)/m|>=m/4` for even `m`.

For full Poisson **factorial moments**, it would suffice to prove
`C_j=m/j!+o(p)` for every fixed `j>=2`; Bonferroni then gives the support
limit. No such estimates are asserted. `C_2~p/2` alone does not imply it.
For a fixed-proportion disproof, e.g. `C_2<=(1/e-epsilon)p` along
infinitely many primes would be enough, or
`C_2-C_3>=(1/e+epsilon)p` would be enough on the opposite side. Neither
is established.

## 7. Checks and references

`OPENBLAS_NUM_THREADS=1 python Submission/check_discrete_log_fourier_478.py`
checks the cyclic edge exceptions, the leading coefficients through four
derivatives, the arc root bounds on small primes, (5)--(7), and (6a) for
all nonprincipal characters and directions at `p=5,7,11,17`. It checks
both synthetic models including the tuned support variants, their gap
bounds, the orbit-label energy bounds, the binary-cube geometry and the
finite matching formula. A real split example occurs at `p=4337`, where
the gaps 3 and 5 have respectively all 3 and all 5 roots. A direct count
at `p=1,000,003` finds support 632,283 and `C_2=500,145`. The script also
computes exact character-averaged `U^2` and `U^3` moments on small
examples. These checks do not replace the proofs, Chebotarev, the cited
curve theorem, or an asymptotic result.

* Garaev--Luca--Shparlinski, *Character sums and congruences with n!*,
  arXiv:math/0403422, `/corpus/src/math_0403422/math0403422.tex`.
* Grebennikov--Sagdeev--Semchankau--Vasilevskii, *On the sequence n! mod p*,
  arXiv:2204.01153, `/corpus/src/2204.01153/2204.01153.tex`.
* The high-energy reflection construction is adapted from
  `Submission/CostasObstructions.md`, §5b.
