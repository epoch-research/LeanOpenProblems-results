# Twisted factorials: exact moment equations, a mean theorem, and obstructions

## Status

Let `p` be an odd prime and `q=p-1`. The specification asks whether

\[
 |\{n!\pmod p:1\le n\le q\}|/p\longrightarrow 1-e^{-1}
\]

as `p` runs through the primes. **This investigation does not prove or
disprove that statement, nor the corresponding uniform assertion for every
twist.** In particular, no claimed bound below controls the exceptional
twist `a=1` to the required precision. `Submission/Spec.lean` was not edited.

There is a genuine all-prime estimate for the twist average, not merely a
rewriting of it. Let

\[
 f_a(n)=a^n n!,\quad r_a(x)=\#\{1\le n\le q:f_a(n)=x\},\quad
 C_j(a)=\sum_{x\in\mathbb F_p^*}\binom{r_a(x)}j.
\]

`C_2` counts **unordered** pairs, and `S(a)=C_1(a)-C_2(a)+C_3(a)-...`
is the support size. For every divisor `s` of `q`, every `b` in
`F_p^*`, and `A=b(F_p^*)^s`, the following estimate is proved in section 3:

\[
 \boxed{\displaystyle
 {1\over |A|}\sum_{a\in A} C_2(a)
   ={q-1\over2}+O\!\left(s\,\tau(q)^2p^{9/10}\right).} \tag{1}
\]

The implied constant is absolute. In particular, the mean over **all**
twists, and separately over either square class, is `(1/2+o(1))p`.
More generally this holds uniformly in the coset when
`s\tau(q)^2=o(p^{1/10})`. The proof uses actual factorial shift identities,
the Weil bound, a three-point subgroup estimate, and a divisor split; no
literature-wide novelty claim is made. The estimate is far too weak to
isolate `a=1`, or even to prove concentration for almost every twist.

For every twist and every nonprincipal multiplicative character `chi`,
we also prove the uniform coarse equidistribution bound

\[
 \left|\sum_{n=1}^q\chi(f_a(n))\right|\ll p^{7/8}.           \tag{2}
\]

Thus every fixed-index multiplicative coset receives `q/s+o(p)` terms
uniformly in the twist, but this does not determine the number of distinct
values within that coset.

## 1. Wilson, endpoints, and exact gap equations

Let `G=F_p^*` and set `f_a(0)=1`. Wilson gives, for every `0<=n<=q`,

\[
 f_a(n)f_a(q-n)=(-1)^{n+1},\qquad
 f_a(q-n)=-1/f_{-a}(n).                                    \tag{3}
\]

Write `r_a(x)` for the histogram on `[1,q]`. Reflecting `[1,q]` to
`[0,q-1]`, then replacing the value `f_a(0)=1` by `f_a(q)=-1`, gives the
**exact** identity

\[
 r_a(x)=r_{-a}(-x^{-1})-\mathbf1_{x=1}+\mathbf1_{x=-1}.      \tag{4}
\]

Consequently `|S(a)-S(-a)|<=1`. In addition,

\[
 C_2(a)-C_2(-a)=r_a(-1)-r_a(1)-1.                           \tag{5}
\]

The standard short-gap argument, valid uniformly in `a`, gives
`max_x r_a(x)<<p^(2/3)`, hence the difference in (5) is `O(p^(2/3))`.
Indeed, for each `d`, the gap-collision equation is the polynomial
`a^d P_d(n)=1`, with `P_d(X)=prod_{j=1}^d(X+j)`, so it has at most `d`
roots. Applying Cauchy to length-`H` zero-padded windows within one fibre
gives `r^2 << p r/H+p H`; take `H` of order `p^(1/3)`. Thus there is no
linear-scale discrepancy between `a=1` and `a=-1` arising from (5).

For the exact root-of-unity/binomial form, put

\[
 \beta_h(n)={(-1)^{h-n+1}\over n!(h-n)!}
 ={(-1)^{h-n+1}\over h!}\binom hn,\qquad
 1\le n\le h\le q-1.                                      \tag{6}
\]

All factorials here are nonzero in `F_p`. The pair with gap `q-h` satisfies

\[
 f_a(n)=f_a(n+q-h)\quad\Longleftrightarrow\quad a^h=\beta_h(n).
\]

This follows from Wilson applied to `(q-h+n)!`. Consequently

\[
 \boxed{C_2(a)=\sum_{h=1}^{q-1}\sum_{n=1}^{h}
        \mathbf1_{a^h=\beta_h(n)}.}                         \tag{7}
\]

This formula handles the endpoints exactly; in particular `h=1` contributes
only at `a=-1`. Also

\[
 \beta_h(h-n)=(-1)^h\beta_h(n)\qquad(1\le n<h).             \tag{8}
\]

Thus for even `h` the two reflected edges give **identical events**, while
for odd `h` those events are disjoint. Treating all edges as independent in
a high-moment expansion is therefore false. A complementary gap being
small turns the equation into (6), but the varying binomial coefficient
is not itself a fixed-low-degree polynomial in the variable `n`.

## 2. Exact joint moments and the Markov/Bonferroni criterion

For edges `E_i=(h_i,n_i)`, write `b_i=beta_{h_i}(n_i)` and
`g=gcd(q,h_1,...,h_r)`. Choose integers `u_i,v` with
`sum u_i h_i+v q=g`, and let `B=prod b_i^{u_i}` in `G`. The number of
simultaneous solutions of `a^{h_i}=b_i` is exactly

\[
 N(E_1,\ldots,E_r)=
 \begin{cases}
 g,&B^{q/g}=1\text{ and }b_i=B^{h_i/g}\text{ for every }i,\\
 0,&\text{otherwise}.
 \end{cases}                                                \tag{9}
\]

Necessity follows from `B=a^g`. Conversely, the first condition makes `B`
a `g`th power in `G`, and then all `g` roots solve every equation.
An empty system has `N=q`. A cross-power equation alone is not sufficient:
in a cyclic group of order 6, `a^2=g` and `a^4=g^2` satisfy the obvious
cross-power relation but have no solution, since a generator `g` is not a
square.

For ordered edge tuples, including repetitions,

\[
 \mathbb E_a C_2(a)^r={1\over q}\sum_{E_1,\ldots,E_r}N(E_1,\ldots,E_r).
                                                                  \tag{10}
\]

If `T={n_1<...<n_j}`, let `E(T)` be the `j-1` edges with common start
`n_1` and `h_i=q-(n_i-n_1)`. Then

\[
 C_j(a)=\sum_{|T|=j}\mathbf1_{a\text{ solves }E(T)},\quad
 \mathbb E_a\prod_{i=1}^r C_{j_i}(a)
 ={1\over q}\sum_{|T_i|=j_i}N(E(T_1)\cup\cdots\cup E(T_r)). \tag{11}
\]

These identities also cover mixed support moments after the exact finite
inclusion-exclusion `S(a)=sum_{j=1}^q(-1)^{j+1}C_j(a)`.

Equivalently, fix a primitive root `gamma`, let `beta_E=gamma^{b_E}` and
`zeta=exp(2 pi i/q)`. Character orthogonality gives

\[
 \mathbb E_a C_2(a)^r={1\over q^r}
 \sum_{E_1,\ldots,E_r}
 \sum_{\substack{u_1,\ldots,u_r\bmod q\\
                 \sum_i u_i h_i\equiv0\pmod q}}
 \zeta^{-\sum_i u_i b_{E_i}}.                              \tag{12}
\]

Centering is the finite binomial expansion
`E(C_2-p/2)^(2k)=sum_{r=0}^{2k} binom(2k,r)(-p/2)^(2k-r) E C_2^r`.
Equations (9)--(12) are **identities, not high-moment estimates**. The
centered expansion requires cancellations between terms of size about
`p^(2k)` to precision `o(p^(2k-1))`. For example, replacing `N` in (10)
by the gcd alone gives only
\[
 \mathbb E_a C_2(a)^r\le {1\over q}\sum_{t\mid q}\varphi(t)
 \left({q(q-t)\over2t}\right)^r.
\]
The `t=1` term of this upper bound is already of order `q^(2r-1)`; it loses
roughly `q^(r-1)` against the conjectural `O_r(q^r)` raw moment.

A useful equivalent spectral identity is

\[
 C_2(a)={1\over2q}\sum_{\chi\ne1}
 \left|\sum_{n=1}^q\chi(n!)\chi(a)^n\right|^2.              \tag{13}
\]

If `r=ord(chi)` and
`Q_chi(r)=sum_{v mod r}|sum_{n equiv v (mod r)}chi(n!)|^2`, then

\[
 \mathbb E_a C_2(a)={q-1\over2}
 +{1\over2q}\sum_{\chi\ne1}(Q_\chi(\operatorname{ord}\chi)-q).\tag{14}
\]

Again, (14) by itself does not bound the error; section 3 does.

The proposed high-moment implication is correct. For fixed `j>=2` and
`k>=1`, if

\[
 \mathbb E_a\big|C_j(a)-q/j!\big|^{2k}=o(q^{2k-1}),          \tag{15}
\]

then the maximum over the `q` twists is `o(q)`, since its `2k`th power is
at most `q` times the left side. For `j=2`, centering at `p/2` instead of
`q/2` changes nothing asymptotically. A sufficient Bonferroni route is that
(15), with possibly different `k`, holds for **every fixed `j`**. Other
routes may use separate tail or support information:

\[
 \sum_{j=1}^{2L}(-1)^{j+1}C_j(a)\le S(a)
 \le\sum_{j=1}^{2L+1}(-1)^{j+1}C_j(a),                    \tag{16}
\]

and taking first `p->infinity`, then `L->infinity`, yields the limit
`1-e^-1` uniformly. A direct version of (15) for `S(a)` centered at
`(1-e^-1)p` would also suffice. This all-moment route is very strong: the
uniform bound `C_j(a)=O_j(p)` implies `max_{a,x} r_a(x)=O_j(p^(1/j))`;
having it for every fixed `j` implies a uniform `p^{o(1)}` fibre bound.
Already uniform `C_2(a)=(1/2+o(1))p` would imply both
`max_{a,x}r_a(x)<=(1+o(1))sqrt(p)` and `S(a)>=(1/2-o(1))p`.
Neither consequence is established here.

**Pair concentration alone does not settle 478.** An occupancy profile
with `q/2` values of multiplicity 2 and `q/2` unused has `C_1=q`,
`C_2=q/2`, but support `q/2`. For `q` divisible by 8, the occupied values
can even be chosen as a union of generic sign/inversion orbits, so the
Wilson sign-class constraint in (27) below does not eliminate this profile.
These are illustrative profiles, not factorial sequences.

Nor can (1) control one twist: the toy function `X(a)=q` for `a=+/-1` and
`X(a)=q/2` otherwise has `X(a)=X(-a)`, every fixed-index coset average
`q/2+O(s)`, but
`E|X-q/2|^(2k)=2^(1-2k)q^(2k-1)`, not `o(q^(2k-1))`. It is not asserted
to be an actual factorial collision count.

For comparison, the elementary all-twist bound `c_h(a)<=h`, applied to
zero-padded windows and summed over target fibres, gives
`sum_x r_a(x)^2 << p^2/H+pH`; taking `H` of order `sqrt(p)` yields
`C_2(a)<<p^(3/2)` uniformly. Combining this with (1) proves only
\[
 \mathbb E_a|C_2(a)-p/2|^{2k}\ll_k p^{3k-1/2},
\]
far larger than the required `o(p^(2k-1))`. This is an actual weak moment
bound, not the desired concentration.

## 3. Proof of the twist-average theorem

### 3.1. Uniform short-shift character cancellation

For `chi!=1`, real `alpha`, and `1<=h<p`, let

\[
 U_\chi(\alpha)=\sum_{n=1}^q\chi(n!)e^{2\pi i\alpha n},
 \quad P_h(X)=\prod_{j=1}^h(X+j).
\]

The polynomial `P_h` has `h` distinct roots, so the multiplicative Weil
bound and the fact that its nonzero inputs are exactly `0,...,q-h` give

\[
 \left|\sum_{n=1}^{q-h}\chi(P_h(n))\right|
 \le(h-1)\sqrt p+1.                                         \tag{17}
\]

For a single gap `d`, put `e=gcd(d,q)`. Orthogonality and (17) give
\[
 \left|\mathbb E_a c_d(a)-{q-d\over q}\right|
 \le {e-1\over q}\min\{q-d,(d-1)\sqrt p+1\}.
\]
This is useful at small degree but is essentially trivial for most gaps
`d` of order `p`; summing it directly does not prove the total mean.

Apply Cauchy to zero-padded windows of length `L` to the sequence
`chi(n!)e(alpha n)`. The correlation at shift `h` is a unit complex factor
times the sum in (17), so

\[
 |U_\chi(\alpha)|^2\ll p^2/L+p^{3/2}L+p.
\]

Taking `L=floor(p^(1/4))` gives

\[
 \boxed{\sup_{\chi\ne1,\alpha\in\mathbb R}|U_\chi(\alpha)|
        \ll p^{7/8}.}                                       \tag{18}
\]

This is uniform in the real phase, not just phases with denominator `p`.
Taking `e(alpha)=chi(a)` proves (2). Character orthogonality then yields,
for **every** twist `a`, every `e|q`, and every coset `cG^e`,

\[
 \#\{n\le q:f_a(n)\in cG^e\}=q/e+O(p^{7/8}),              \tag{19}
\]

uniformly in `a,e,c`. For `e=o(p^(1/8))` the main term is nontrivial.
Moreover, in (13) the combined contribution of characters of order at
most `R` is `O(R tau(q) p^(3/4))`, uniformly in `a`. Low-order characters
alone therefore contribute `o(p)` for `R<=p^(1/4-epsilon)`.

### 3.2. A subgroup-preimage lemma using two independent ratios

Let `H<=G` have index `e`, let `cH` be any coset, and let
`X={x in F_p:P_d(x) in cH}`. Put `K=floor(p^(1/5))`. Uniformly when
`K<=d<=p-K`,

\[
 \boxed{|X|\ll p/e^{2/3}+p^{9/10}.}                         \tag{20}
\]

Here is the proof. For `1<=h<k<K`, the rational identity

\[
 {P_d(x+h)\over P_d(x)}={P_h(x+d)\over P_h(x)}=:R_h(x)     \tag{21}
\]

holds where both sides are defined. If `x,x+h,x+k` are all in `X`, then
both `R_h(x),R_k(x)` lie in `H`. The numerator and denominator root sets
of `R_k` are disjoint under the stated interior condition on `d`.
Choose a character `psi` of exact order `e`. In the expansion of the two
subgroup indicators, each nonprincipal term has the form
`psi(R_h^u R_k^v)`, with `u,v mod e` not both zero. At the pole `x=-k`
if `v!=0`, or `x=-h` otherwise, its valuation is not divisible by `e`.
So the rational function is not an `e`th power over the algebraic closure.
It has at most `2k` distinct zeros and poles. The multiplicative Weil bound,
allowing for deleted zeros and poles, gives an `O(K sqrt(p))` error for
**each** nonprincipal term. Therefore

\[
 \#\{x:x,x+h,x+k\in X\}\le p/e^2+O(K\sqrt p).              \tag{22}
\]

Let `M=|X|` and `Z(x)=sum_{j=0}^{K-1}1_X(x+j)`, with shifts in `F_p`.
Hölder gives `(KM)^3/p^2<=sum_x Z(x)^3`. The ordered shift triples with a
repeated shift contribute at most `3K^2 M`; the others are bounded by
(22). Hence

\[
 M^3\ll p^2M/K+p^3/e^2+Kp^{5/2}.
\]

Solving this inequality and taking `K` as chosen proves (20). It is the
short-ratio identity (21), not a Weil bound applied to the degree-`d`
polynomial directly, that makes the estimate uniform for large degrees.

### 3.3. Small gcds by energy; large gcds by (20)

Let `A=bG^s`, `Q=q/s`, and `e=gcd(d,Q)`. Character orthogonality gives

\[
 \mathbb E_{a\in A}c_d(a)
 ={1\over q}\sum_{\chi^{ds}=1}\chi(b)^d T_\chi(d),\qquad
 T_\chi(d)=\sum_{n=1}^{q-d}\chi(P_d(n)).                   \tag{23}
\]

Since `gcd(ds,q)=s e`, the characters are precisely `chi^(s e)=1`.
The principal characters, summed over all `d`, contribute exactly
`(q-1)/2`.

Split at `R=floor(p^(3/20))`. For `e<=R`, impose
`gcd(d,Q)=e` by Möbius inversion. If `m|Q`, define

\[
 Q_\chi(m)=\sum_{v\bmod m}
 \left|\sum_{\substack{1\le n\le q\\n\equiv v\ (m)}}
 \chi(n!)\chi(b)^n\right|^2.
\]

The discrete Fourier identity and (18) give `Q_chi(m)<<p^(7/4)` for
`chi!=1`, **uniformly in `m`**. Pairing each character with its conjugate
and expanding the square gives the exact real identity

\[
 \begin{aligned}
 &\sum_{\substack{1\le d<q\\\gcd(d,Q)=e}}
   \sum_{\substack{\chi^{se}=1\\\chi\ne1}}
   \chi(b)^dT_\chi(d)\\
 &\hspace{4em}=\frac12\sum_{\ell\mid Q/e}\mu(\ell)
   \sum_{\substack{\chi^{se}=1\\\chi\ne1}}
      (Q_\chi(e\ell)-q).
 \end{aligned}                                             \tag{24}
\]

There are `s e-1` nonprincipal characters in the inner sum. Thus the
small-gcd contribution to the error in (1) is

\[
 \ll p^{3/4}sR\,\tau(Q)^2.                                 \tag{25}
\]

For `e>R`, the map `a->a^d` on the coset `A` is uniform on a coset of
`G^(s e)`. Thus `E_A c_d=(s e/q) R_d`, where `R_d` counts starts with
`P_d(n)` in that coset. For a fixed `e`, at most `q/e` gaps occur, so their
total contribution is at most `s max_d R_d`. In the interior, (20) gives
`R_d<<p/(s e)^(2/3)+p^(9/10)`. For the `O(K)` endpoint gaps,
`e<=min(d,q-d)` and the crude estimate `E_A c_d<=s e` costs `O(s K^2)`.
The principal-character baseline in the large-gcd part is at most
`q tau(Q)/R`. Consequently that entire part of the error is

\[
 \ll sK^2+s\tau(Q)(p/R^{2/3}+p^{9/10})+q\tau(Q)/R.        \tag{26}
\]

With the stated `R,K`, (25) and (26) are both
`O(s tau(q)^2 p^(9/10))`, proving (1). Here
`tau(q)=p^{o(1)}`. By contrast, the bound obtained solely from the number
of `d`th roots is

\[
 \mathbb E_a C_2(a)\le\tfrac12\sum_{d=1}^{q-1}\gcd(d,q)
 ={q\over2}\left(\sum_{r\mid q}{\varphi(r)\over r}-1\right),
\]

which does not give the constant `1/2`; this is why (20), (24), and (18)
are real extra estimates.

As a modest consequence of (1), `S(a)>=q-C_2(a)` implies that for every
fixed `s`, the mean support on any index-`s` coset is at least
`(1/2-o(1))q`. For any fixed `theta<1/2`, at least a fraction
`(1/2-theta)/(1-theta)-o(1)` of twists in that coset have support at least
`theta q`. None of this picks out a particular twist.

## 4. Low-order and joint-distribution obstructions

* **Exact local fluctuations.** Let `lambda` be the quadratic character and
  let `c_2(a)` be the number of collisions at index gap 2. Solving the
  quadratic equation and subtracting the excluded start `n=0` gives
  \[
   c_2(a)=1+\lambda(a^2+4)-\mathbf1_{2a^2=1},\qquad
   \mathbb E_a c_2(a)=1-{3+\lambda(2)\over q}.
  \]
  Except for at most four twists, `c_2(a)` is 0 or 2, not `1+o(1)`.
  Thus a per-gap concentration argument fails even though these fluctuations
  need not affect the full sum at linear scale.

* **Low-order indices are not uniformly random.** `f_a(q)=-1` for every
  twist. Also, for `m=q/2`,
  `f_a(m)=lambda(a)m!` and `(m!)^2=(-1)^(m+1)`. Along primes
  `p=3 mod 4`, half the twists have `f_a(m)=-1`, so
  `E_a r_a(-1)>=3/2`. Thus uniform-in-target Poisson occupancy, or
  `E_a r_a(x)=1+o(1)` for every target, is false. This concerns one
  target and does not contradict the support limit. For `p>=5`, the twist
  `a=-1` always has the triple collision at `1,q-1,q`; again this is only
  `O(1)` forced coincidences.

* **Wilson forbids joint independent Poisson marginals.** For every `a,x`,
  reflection gives the exact sign-class identity
  \[
   r_a(x)+r_a(-x)=r_a(x^{-1})+r_a(-x^{-1}).                \tag{27}
  \]
  The endpoint replacement changes `1` to `-1`, inside one sign class.
  For uniformly random generic `x`, four independent `Poisson(1)` variables
  satisfy (27) with probability
  `exp(-4) sum_{j>=0}4^j/(j!)^2 = 0.2070019212...`; the total-variation
  discrepancy is at least `0.7929980787...`. This disproves an iid joint
  model, **not** the one-target Poisson marginal or support conjecture.

### 4.1. An explicit counterexample to a tempting generalization

For every prime `p=1 mod 130` (infinitely many by Dirichlet), put `M=65`,
`q=2m`, and choose a primitive root `gamma`. Define an artificial multiplier
word by

\[
 u_n=\gamma^{n+32}\quad(1\le n\le m),\qquad
 u_{q+1-n}=-u_n,\quad X_n=\prod_{j=1}^n u_j,\quad X_0=1.
\]

The multipliers `u_1,...,u_q` are a **permutation of `G`**, and their
anti-palindromic order gives `X_n X_{q-n}=(-1)^(n+1)`. For every twist
`F_a(n)=a^nX_n`, all of (3)--(5) and (27) hold. But these are not
factorials: in fact `X_1=gamma^33!=1`, and `u_{n+1}/u_n=gamma` throughout
the first half, whereas the actual ratios `(n+1)/n` are distinct. Thus this
word also fails the factorial multiplier Costas property.

For every `a in G^65`, including `a=1` and `a=-1`, the logarithm modulo 65
of `F_a(n)` for `n<=m` is `n^2/2`; reflected indices give its negative.
Since `-1` is a square mod 65, all `q` logarithms lie in the 21 quadratic
residue classes `(1/2){r^2:r mod 65}`. Therefore

\[
 S(a)\le {21\over65}q.                                     \tag{28}
\]

The full projected counts are `(q/65)rho(y)`, where `rho(y)` is the
number of solutions `r^2/2=y mod 65`. CRT gives
`sum_y rho(y)^2=(2*5-1)(2*13-1)=225`. Each logarithm class modulo 65 has
`q/65` target values. Cauchy within each class gives

\[
 \sum_x r_a(x)^2\ge(225/65)q=(45/13)q,\qquad
 C_2(a)\ge(16/13)q.                                       \tag{29}
\]

Thus a fraction `1/65` of twists, including `a=1`, violate both the
conjectural support constant and pair concentration; the centered
`2k`th moment is `Omega_k(q^(2k))`. This is a rigorous counterexample to
extending the uniform theorem to *arbitrary* anti-palindromic permutation
multiplier words. **It is not a counterexample for `a^n n!`.** In fact it
fails an actual-factorial input: for a character of order 5, the Gauss sum
has absolute value `q/sqrt(5)`, contradicting the factorial bound (2).
So permutation, Wilson, and formal twist structure alone do not suffice;
the ordered multiplier sequence `1,2,...,q` is essential.

### 4.2. Wilson itself is compatible with the desired concentration

Conversely, the Wilson identities do not force the uniform theorem to fail.
Choose `X_1,...,X_{m-1}` independently uniformly in `G`, set
`X_{q-n}=(-1)^(n+1)/X_n`, `X_0=1`, `X_q=-1`, and choose `X_m` with
`X_m^2=(-1)^(m+1)`. Let `F_a(n)=a^nX_n` for every twist simultaneously.
For any fixed `a` and any target with `x^2 notin {1,-1}`, the multiplicity
is exactly `Binomial(m-1,2/q)` over the random half-word: each reflected
pair independently hits `x` with probability `2/q`. There are at most four
exceptional targets, whose fixed moments are bounded. Thus, for each fixed
`j`,

\[
 \mathbb E_X C_j(a)=q/j!+O_j(1),\qquad
 \mathbb E_X S(a)=(1-e^{-1})q+O(1),                          \tag{30}
\]

uniformly in `a`. Moreover, a Chernoff bound and a union bound over the
`q^2` pairs `(a,x)` give maximal fibre `O(log q)` with high probability.
Truncate each `binom(r,j)` at that level and apply bounded differences:
changing one half-word entry changes at most four target counts. A union
bound over twists yields, for any fixed finite set of `j`,

\[
 \max_a |C_j(a)-q/j!|
    \ll_j q^{1/2}(\log q)^{j-1/2}
\]

with high probability, and the analogous support error is
`O(sqrt(q log q))`. Hence this artificial model satisfies (15) for every
fixed `j` and `k>=2`. It does not impose the ordered factorial recurrence.
The two models show, respectively, that the necessary Wilson constraints
alone neither prove nor disprove the uniform factorial assertion.

## 5. Finite verification and remaining gap

`python3 Submission/check_twisted_factorial_concentration.py` checks exact
Wilson and binomial equations for every odd prime through 61; 44,451
ordered two-edge Bézout systems; raw collision moments through order 3 on
selected primes; 615 coset/gcd/character-energy identities; 10,718
finite-field ratio/character checks; all 10,036 Wilson half-words at
`p=7,11`; and the explicit countermodel on `p=131,521,911`.
For example, the artificial word at `p=131`, `a=1`, has support 41 and
`C_2=185` (the guaranteed bounds are 42 and 160). These are finite
consistency checks, not proofs of the asymptotics.

The independent program `Submission/twist_factorial_stats.cpp` enumerates
the actual twists. For example at `p=40009` it gives mean `C_2/p=0.4999113`,
mean support `/p=0.6321347`, maximum pair deviation `/p=0.0172086`, and
`C_2(1)=19952`, `S(1)=25352`. The normalized fourth moment
`E|C_2-p/2|^4/p^3` is `0.0000423`. These numerical values are compatible
with the heuristic but cannot establish uniform asymptotics.

The central unresolved step is a cancellation estimate for joint systems
(9)--(12) that is strong enough after centering to give (15), or a direct
uniform support estimate. Equation (1), a fixed number of multiplicative
characters, and average-degree bounds do not provide it. No actual
counterexample to the uniform factorial theorem was found, and neither
Erdős 478 nor its negation has been settled here. External DNS was
unavailable, so no claim of a current exhaustive literature search is made.
