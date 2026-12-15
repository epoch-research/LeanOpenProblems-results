# The exceptional twist: arithmetic rigidity, Fourier localization, and a mean-preserving obstruction

## Outcome

Let `p` be an odd prime, `q=p-1`, `G=F_p^*`, and

\[
 f_a(n)=a^n n!,\qquad
 C_j(a)=\sum_{x\in G}\binom{r_a(x)}j,\quad
 r_a(x)=\#\{1\le n\le q:f_a(n)=x\}.
\]

The estimate in `TwistedFactorialConcentration478.md` is

\[
 {1\over |bG^s|}\sum_{a\in bG^s}C_2(a)
 ={q-1\over2}+O\!\left(s\tau(q)^2p^{9/10}\right),\qquad s\mid q. \tag{1}
\]

**The following does not convert (1) into `C_2(1)=p/2+o(p)`, nor prove or disprove Erdős 478.** It gives several actual-factorial theorems and a stronger countermodel clarifying what the missing step must use:

1. For the actual ordered factorial word, the cyclic `u`-step quotient is onto `G` **if and only if `u=±1`**. Consequently every pointwise identification of two extended twisted-factorial words by an arbitrary affine index permutation and an arbitrary multiplicative target automorphism is either the identity or Wilson's `a -> -a`. For the different original `q`-point cycle, there is a square-root-range classification and explicit all-slope binomial/power-sum certificates. These results do not classify accidental equality of moments or nonlinear index maps.
2. The proved coset mean controls the **sum** of all low-order parameter characters more efficiently than bounding their coefficients individually: subgroup projection removes parameter orders up to `p^(1/10-epsilon)`, twice the exponent furnished by the naive `l^1` estimate. A second projection also removes target characters of order at most `p^(1/4-epsilon)`. At `a=1` the surviving sum is explicitly even in the parameter, high-order in both senses, and supported on middle gaps. No cancellation in that sum is proved.
3. A genuine endpoint estimate, uniform in `a`, removes the last `L=o(p^(2/3))` index gaps at cost `o(p)`. It even proves the required high-moment scale for that discarded tail, for sufficiently large fixed moment order. The uncontrolled middle gaps remain.
4. For any finite set of pairwise coprime gap degrees, actual factorial gap root counts have **all squarefree mixed Chebotarev moments equal to 1**. A random marking argument gives an explicit independent-Bernoulli lower comparison for the number of collisions over primes. The comparison is sublinear and its Chebotarev limit is not uniform in growing degrees.
5. For every sufficiently large odd prime there is a **nonfactorial** multiplier permutation with exact Wilson reflection, the same full twist mean `(q-1)/2+o(q)` (indeed a power-saving error), and `C_2(1)>=q`. When `p=3 mod 4` it also has the same asymptotic mean separately on squares and nonsquares. Thus the mean theorem, multiplier permutation, and Wilson reflection together do not isolate `1`. The construction explicitly violates the actual ordered-factorial gap-two bound; it is not a factorial counterexample.
6. The separate `BoseTwistTransference478.md` gives a stronger complementary model on an infinite family of **abstract** cyclic groups: it simultaneously has the correct mean on every subgroup coset, strong uniform twist-character and fibre bounds, optimal all-target gap energy, and **all** target-1 bounds `c_d(1)<=d`, but `C_2(1) asy q^(3/2)`. It fails the actual all-twist gap-two degree bound and full Costas, and an infinite prime-field subfamily is not established. This remains an obstruction, not a factorial counterexample.

The higher-moment/Bonferroni implication from the previous note remains conditional: an actual estimate `E_a|C_j(a)-q/j!|^(2k)=o(q^(2k-1))`, for every fixed `j` and some fixed `k=k(j)`, would give the support limit uniformly in `a`. No such middle-gap estimate is proved here. Even the proposed pair asymptotic alone would not determine the support. `Submission/Spec.lean` was not edited.

## 1. Exact rigidity of affine/monomial identifications

Regard `W_a:F_p -> G` as the extended word

\[
 W_a(n)=a^n n!\quad(0\le n\le q),
\]

using the unique least integer representative. For `u in F_p^*`, put

\[
 R_{a,u}(x)={W_a(x+u)\over W_a(x)},
\]

where `x+u` is taken in `F_p` before choosing its representative.

**Theorem 1.** For every odd `p` and every `a`, `R_{a,u}` is surjective onto `G` exactly for `u=1` and `u=-1`. More quantitatively, let `h=min(u,p-u)` for the integer representative of `u`. Then

\[
 |R_{a,u}(F_p)|\le
 \begin{cases}
 (p+h+1)/2,&h\text{ even},\\
 p-(h-1)/2,&h\text{ odd},
 \end{cases}                                                \tag{2}
\]

and for `h=3` the stronger bound `|R_{a,u}(F_p)|<=p-2` holds.

*Proof.* Replacing `u` by `-u` translates the inputs and inverts the outputs, so it suffices to take `u=h<=q/2`. Write `P_h(X)=prod_(j=1)^h(X+j)`. With ordinary, nonwrapping representatives, Wilson gives the two exact formulas

\[
 R_{a,h}(x)=a^hP_h(x)\quad(0\le x<p-h),                    \tag{3}
\]
\[
 R_{a,h}(p-h+k)=a^{h-1}(-1)^{k+h}k!(h-1-k)!
 \quad(0\le k<h).                                          \tag{4}
\]

On the first interval, `x -> p-h-1-x` changes `P_h` by `(-1)^h`; on the second, `k -> h-1-k` changes (4) by `(-1)^(h-1)`. For even `h`, the first interval has at most `(p-h+1)/2` different values. For odd `h`, the second has at most `(h+1)/2` values. This proves (2).

For `h=1`, the nonwrapping ratios are all the elements of `G` and the wrap ratio is `-1`. For even `h>=2`, (2) is strictly below `p-1` except possibly `(p,h)=(5,2)`. In that case the nonwrapping ratios are `2a^2,a^2,2a^2`. If the full five ratios covered the four nonzero values, the unique duplicated value would be `-1`, since `prod_x R_{a,h}(x)=1` and `prod_{z in G}z=-1`. This would give `a^2=2` in `F_5`, impossible.

For odd `h>=5`, (2) is also below `p-1`. If `h=3`, the wrapped values are `-2a^2,a^2,-2a^2`, while the nonwrapped value set is closed under negation. Surjectivity would again force the unique duplicate `-2a^2` to equal `-1`. Then `+1` cannot occur in the nonwrapped part, because `-1` would occur there too, so the middle wrapped value must be `+1`. Thus both `2a^2=1` and `a^2=1`, a contradiction. The case `p=3` has no `h` other than 1. □

This gives an exact classification that permits *arbitrary* affine coefficients and target exponents depending on `p`.

**Theorem 2.** Let `p>=5`, `a,b,K in G`, `u in F_p^*`, `v in F_p`, and `k` be an integer. If

\[
 W_b(n)=K\,W_a(un+v)^k\quad\text{for every }n\in F_p,     \tag{5}
\]

then, modulo `q`, exactly one of the following occurs:

* `b=a, u=1, v=0, k=1, K=1`;
* `b=-a, u=-1, v=-1, k=-1, K=-1`.

Conversely both identities hold. In particular, requiring `k` to be a unit modulo `q` need not be assumed.

*Proof.* Taking adjacent cyclic ratios in (5), the left-hand ratio set is all of `G`. Thus the `k`th-power map must be onto `G`, and Theorem 1 forces `u=±1`. For `u=1`, away from at most two boundary indices,

\[
 b(n+1)=a^k(n+v+1)^k.                                      \tag{6}
\]

Take the representative `1<=k<=q-1`. If `k<=p-3`, the two sides of (6) are polynomials agreeing at at least `p-2` field elements, so they are identical; comparing degrees gives `k=1`, then `b=a,v=0`. If `k=p-2`, multiply by `n+v+1`: a nonconstant quadratic would have at least `p-2>2` roots, impossible. For `u=-1`, the same argument uses

\[
 b(n+1)=a^{-k}(v-n)^{q-k}                                \tag{7}
\]

at at least `p-2` indices. It forces `q-k=1`, `b=-a`, and `v=-1`; the reciprocal case `q-k=p-2` is excluded by a quadratic. Evaluation at `n=0` fixes `K`. The second identity is exactly Wilson reflection. □

For the original interval `[1,q]`, Wilson reflection exchanges the deleted `0` endpoint with `q`, so it gives `|S(a)-S(-a)|<=1`, and

\[
 C_j(a)-C_j(-a)=
 \binom{r_{-a}(1)}{j-1}-\binom{r_a(1)}{j-1}.              \tag{8}
\]

For `j=2`, the existing `r_a(x)<<p^(2/3)` makes the difference `o(p)`. For higher `j`, the bound supplied by (8) need not be `o(p)`. Theorems 1--2 do **not** exclude a nonlinear reindexing or a parameter transformation preserving only support or moments without a pointwise monomial identification.

### 1.1. A different index cycle: rigidity for all small slopes modulo `p-1`

The preceding theorems use affine permutations of the **extended** `p`-point index set.  The original `q=p-1` observations also have a natural cyclic indexing.  This gives a distinct, partial classification.

**Theorem 2a.** Let `p>=7`, `u` be a unit modulo `q`, `v` be arbitrary modulo `q`, `a,b,K in G`, and `k` be any integer.  If `h=min(u,q-u)` for the representative `1<=u<q`, and `h(h-1)<q`, then

\[
 f_b(n)=K f_a([un+v]_q)^k\quad\text{for all }1\le n\le q       \tag{8a}
\]

implies `u=1`, `v=0`, `k=1 mod q`, `b=a`, and `K=1`.  Here `[ ]_q` is the representative in `1,...,q`.  At `p=5` there is one further family, `u=-1`, `v=0`, `k=1`, `b=a^(-1)`, `K=1`.  In particular no new exact parameter orbit arises from cyclic affine index maps in the stated square-root slope range.

*Proof.* For the `q`-cycle define `R_h(n)=f_a([n+h]_q)/f_a(n)`.  Because `q` is even, a unit `u` and hence `h` are odd.  For `h>=3`, the two distinct indices `q-h` and `q` give the same ratio `-a^h h!`.  If the ratio set had `q-1` distinct values, that would be its sole duplicate.  On `1<=n<=q-h`, `R_h(n)=a^h P_h(n)`; moreover

\[
 P_h(q-h-n)=-P_h(n),\qquad P_h(0)=h!,\qquad P_h(q-h)=-h!.   \tag{8b}
\]

Thus `P_h` would be injective on all `p-h` inputs on which it is nonzero: its values on `1,...,q-h` are distinct, and if `P_h(0)` repeated an interior value, reflection would repeat the endpoint value `-h!` a third time.  Let `M` be the `h-1` nonzero residues it misses.  For `1<=j<=h-1`, our size assumption gives `deg(P_h^j)<q`, hence `sum_(x in F_p)P_h(x)^j=0`.  Since each nonzero value outside `M` occurs once, also `sum_(m in M)m^j=0`.  Newton's identities (all `j<p`) then force `prod_(m in M)m=0`, a contradiction.  The ratio for `-h` has the same image size, by inversion and translation.  Hence for nontrivial `h` in this range there are at most `q-2` ratios.

The left adjacent cyclic ratios in (8a) take every value in `G` except `b`, with `-b` appearing twice.  Their image has size `q-1`, so the `k`th-power map must be surjective; hence `gcd(k,q)=1`, `k` is odd, and the ratio-image bound forces `u=±1`.  If `u=1`, the duplicated-ratio positions force `v=0`; the missing value gives `b=a^k`, and the remaining adjacent ratios give `x^(k-1)=1` for all `x in G`, so `k=1`, `b=a`, `K=1`.

If `u=-1`, the duplicated positions again force `v=0`, and the missing value gives `b=a^(-k)`.  For every `x in G\{1,-1}`, the regular adjacent-ratio equations give `x^(k+1)=-1`.  When `q>=6`, choose a generator `g`: both `g` and `g^2` are outside `{±1}`, which is impossible after squaring the first equation.  For `q=4`, the only solution is `k=1`, with `b=a^(-1)` and `K=1`. □

Theorem 2a does not classify the large cyclic slopes `h(h-1)>=q`, nonlinear reindexings, or accidental equality of moments. The following necessary conditions do cover **every** cyclic slope and exploit the actual numerical factorial order, although they do not eliminate all the remaining possibilities asymptotically.

**Corollary 2b (all-slope arithmetic certificates).** Assume an identity (8a) for `p>=7`, a unit `u mod q`, and write `u=+h` or `u=-h`, where `h=min(u,q-u)` is odd and `2h<q`. Then `k` is a unit modulo `q`, `v=0`, `K=1`, and

\[
 b=(a^h h!)^{\pm k},\qquad
 \binom{2h}{h}^{k}=\begin{cases}2,&u=+h,\\-2^{-1},&u=-h,\end{cases}                                                     \tag{8c}
\]

with the sign in the exponent matching `u`. For every divisor `t|q` with `t>=2` and `th<q`, necessarily

\[
 t^{t(uk-1)}=1\quad\text{in }\mathbb F_p^*;
 \quad\text{in particular}\quad
 \operatorname{ord}_p(4)\mid uk-1.                         \tag{8d}
\]

Also, for every even integer `r` with `2<=r<q`, the following explicit congruence is necessary:

\[
 \boxed{\quad
 \sum_{j=1}^{h-1}\binom hj^{-r}
 = (h!)^{-r}\sum_{1\le m\le rh/q}
       [X^{mq}]P_h(X)^r\pmod p.\quad}                      \tag{8e}
\]

The right-hand sum is empty when `rh<q`; in particular the left side must vanish for `r=2`, and also for `r=4` whenever `4h<q`. A single failed congruence is an unconditional certificate that no identity (8a) exists with either slope `+h` or `-h`.

*Proof.* The left-hand adjacent-ratio image has `q-1` values, so the `k`th-power map is onto and `k` is odd. For positive `h`, the two positions `q-h,q` give the same ratio, namely `-a^h h!`; for negative `h` the repeated value is its inverse. Thus the source image has exactly `q-1` values and these are its only duplicate positions.

After dividing by `a^h`, the nonwrapping ratios are `P_h(n)` for `1<=n<=q-h`, and the wrapping ratios at `n=q-h+j`, `1<=j<=h`, are `(-1)^j j!(h-j)!`. Antisymmetry of `P_h` on `0,...,q-h` makes the nonwrapping sum `-h!`; the first `h-1` wrapped terms cancel in pairs and the last is `-h!`. The sum of all normalized ratios is therefore `-2h!`. Since the sum of all elements of `G` is 0 and the duplicate is `-h!`, the unique missing value is `+h!`. Matching the duplicate positions on the two sides of (8a) forces `v=0` (as `2h<q`); matching the missing values gives `b=(a^h h!)^(+/-k)`, and evaluating at `n=q` gives `K=1`. Evaluating at `n=2` and using Wilson gives the binomial condition (8c).

Because the missing and duplicated ratios are opposites, every even power sum of all normalized ratios is 0. On the other hand, for any such `r`, the explicit nonwrapping and wrapping formulas give

\[
 \sum_{n=1}^q(a^{-h}R_h(n))^r
 =\sum_{x\in\mathbb F_p}P_h(x)^r
   +(h!)^r\sum_{j=1}^{h-1}\binom hj^{-r}.
\]

The first sum equals minus the sum of the coefficients of `X^(mq)` for positive `m`, because `sum_(x in F_p)x^v` is `-1` for positive multiples of `q` and 0 otherwise. This proves (8e).

Finally, fix `t|q`, `th<q`, and put `m_i=iq/t` for `1<=i<t`. Since `u` is a unit modulo `q`, multiplication by `u` permutes the `m_i`. Use the adjacent-ratio equations at these indices and the equation at `n=t`. For `u=+h`, their binomial factors satisfy

\[
 \prod_{i=1}^{t-1}\binom{m_i+h}{h}
  =t^{-th}{(th)!\over(h!)^t},\qquad
 \left({(th)!\over(h!)^t}\right)^k=t!.
\]

Their left-side product is `(t-1)!/t^(t-1)`, yielding `t^(t(hk-1))=1`. For `u=-h`, replace the binomial factors by `binom(m_i,h)^(-1)`; their product before inversion is `(-1)^(h(t-1))t^(-th)(th)!/(h!)^t`, while the equation at `n=t` gives `((th)!/(h!)^t)^k=(-1)^(th+1)/t!`. As `h,k` are odd, this yields `t^(t(hk+1))=1`, which is (8d) for signed `u`. □

For instance, `(p,h)=(37,7)` and `(47,9)` lie beyond the square-root hypothesis of Theorem 2a. Their `r=2` tests vanish, but their `r=4` left sides in (8e) are respectively 24 and 44, so (8e) excludes both signs of both slopes. At `(p,h)=(257,107)`, even the `r=2` test and the conditions (8c)--(8d) allow candidate exponents `k=11` and `k=13` for the respective signs; nevertheless the `r=4` left and right sides of (8e) are 238 and 192. Such examples are exact finite certificates, not a proof that (8e) always eliminates the large-slope range.

## 2. What parameter-side Fourier smoothing actually proves

Use normalized multiplicative Fourier coefficients

\[
 \widehat C(\chi)={1\over q}\sum_{a\in G}C_2(a)\overline{\chi(a)},
 \qquad C_2(a)=\sum_{\chi}\widehat C(\chi)\chi(a).        \tag{9}
\]

If a nonprincipal parameter character has order `s`, its kernel is `G^s`. Expanding its coefficient in the `s` cosets and using (1) gives the **actual bound**

\[
 |\widehat C(\chi)|\ll s\tau(q)^2p^{9/10}.                 \tag{10}
\]

Consequently, for any `R>=1`,

\[
 \sum_{\substack{\chi\ne1\\\operatorname{ord}\chi\le R}}
 |\widehat C(\chi)|
 \ll R^2\tau(q)^3p^{9/10},                                \tag{11}
\]

because there are `phi(s)` characters of exact order `s` and
`sum_(s|q,s<=R) s phi(s)<=R^2 tau(q)`. This concerns the Fourier transform **in the parameter `a`**; it is different from bounding character sums in the target variable `x`.

A sharper bound controls the **whole low-order projection**, not the `l^1` norm of its individual coefficients. Let `P_(<=R)` retain exactly the parameter characters of order at most `R`, including the principal character, and put `B=(q-1)/2`, `F=C_2-B`. Then

\[
 \boxed{\quad
 \|P_{\le R}F\|_\infty
 \ll R\tau(q)^3{q\over\varphi(q)}p^{9/10},\qquad
 \|P_{\le R}\|_{\infty\to\infty}\le\tau(q)^2.\quad}    \tag{11a}
\]

Indeed, for `d|q`, the projection onto characters whose orders divide `d` is the averaging operator

\[
 (P_{\mid d}F)(a)={1\over|G^d|}\sum_{h\in G^d}F(ah),
 \qquad \|P_{\mid d}\|_{\infty\to\infty}=1.
\]

The coset estimate (1) bounds its absolute value by `O(d tau(q)^2 p^(9/10))`. Möbius inversion gives `P_(=s)=sum_(d|s) mu(s/d) P_(|d)`, and summing these over `s|q`, `s<=R`, yields (11a):

\[
 \sum_{\substack{s\mid q\\s\le R}}\sum_{d\mid s}d
 \le R\sum_{s\mid q}{\sigma(s)\over s}
 \le R\tau(q)\sum_{d\mid q}{1\over d}
 \le R\tau(q){q\over\varphi(q)}.
\]

Similarly, the operator norm is at most `sum_(s|q) tau(s)<=tau(q)^2`. The gain from `R^2` to `R` comes from retaining the cancellation built into subgroup averaging; it does **not** improve the separate coefficientwise `l^1` estimate (11).

There is also an exact odd-character improvement. Include index `0` and let
`C_2^*(a)=C_2(a)+r_a(1)`. Wilson makes `C_2^*(a)=C_2^*(-a)`, so for every `chi` with `chi(-1)=-1`,

\[
 \widehat C(\chi)=-\widehat{r_\bullet(1)}(\chi),\qquad
 |\widehat C(\chi)|\le \sum_{d\mid q}{\varphi(d)\over d}-1
 \le\tau(q)-1.                                             \tag{12}
\]

For the inequality, `a^n=(n!)^-1` has at most `gcd(n,q)` solutions, and the `n=q` term has no solution because `q!=-1`. Moreover, the *sum* of all odd parameter modes at any `a` is exactly `(C_2(a)-C_2(-a))/2=O(p^(2/3))`, using the actual uniform fibre bound.

Combining the sharper projection bound (11a) with the odd-mode identity yields, uniformly in `a`,

\[
 C_2(a)-{q-1\over2}
 =\sum_{\substack{\chi(-1)=1\\\operatorname{ord}\chi>R}}
       \widehat C(\chi)\chi(a)
 +O\!\left(R\tau(q)^3{q\over\varphi(q)}p^{9/10}+p^{2/3}\right). \tag{13}
\]

For example, `R=floor(p^(1/10-epsilon))`, with fixed `0<epsilon<1/10`, makes the error `o(p)`. At `a=1`, every character factor in the displayed high-frequency sum equals 1. **No cancellation in that sum has been proved.** Writing `P_even F(a)=(F(a)+F(-a))/2`, the surviving projection `Q_R=P_even(I-P_(<=R))` also satisfies

\[
 \|Q_R\|_{\infty\to\infty}\le1+\tau(q)^2.                 \tag{13a}
\]

This mild operator bound will let us combine (13) with independent target-character and endpoint estimates without assuming that an arbitrary Fourier cutoff preserves uniform bounds.

More explicitly, for `H=G^s`, Fourier orthogonality gives the exact transfer identity

\[
 C_2(1)-{1\over|H|}\sum_{a\in H}C_2(a)
 =\sum_{\chi|_H\ne1}\widehat C(\chi).                    \tag{14}
\]

The left average is known from (1) when `s tau(q)^2=o(p^(1/10))`; the complementary sum on the right is precisely the missing high-frequency control. Convolution of uniform subgroup measures does not concentrate at 1: if `s,t|q`, then

\[
 \nu_{G^s}*\nu_{G^t}=\nu_{G^{\gcd(s,t)}}.
\]

Intersecting subgroups instead replaces the index by `lcm(s,t)`, for which (1) may be ineffective; independent coset errors cannot simply be multiplied.

### An actual extension to exact parameter orders

For every `r|q`, Möbius inversion over subgroups gives

\[
 {1\over\varphi(r)}\sum_{\operatorname{ord}(a)=r} C_2(a)
 ={q-1\over2}+O\!\left(
 {q\tau(q)^2\tau(r)\over\varphi(r)}p^{9/10}\right).        \tag{15}
\]

Indeed the subgroup of order `r/d` has index `qd/r`; its contribution to the error in the *unnormalized* sum is `O(q tau(q)^2 p^(9/10))`, and there are at most `tau(r)` divisors. Thus the primitive twists, and more generally any exact-order class with `phi(r)>=p^(9/10+epsilon)`, have mean `(q-1)/2+o(p)`. For `r=1` the error is much larger than the individual elementary bound; (15) does not control `a=1`.

## 3. Uniform endpoint gap bounds and a proved tail high moment

Let `c_d(a)=#{1<=n<n+d<=q:f_a(n)=f_a(n+d)}`. Since `a^dP_d(n)-1` has degree `d`, `c_d(a)<=d`. More generally, if `I` is any interval of `N` indices, put `E_I(a)=sum_x r_{I,a}(x)^2`. Length-`H` zero-padded windows and Cauchy give

\[
 E_I(a)\le {N+H-1\over H^2}
 \left(NH+2\sum_{d=1}^{H-1}(H-d)d\right)
 ={N+H-1\over H^2}\left(NH+{H^3-H\over3}\right).       \tag{16}
\]

Thus `E_I(a)<<N^(3/2)` uniformly in `a,p,I`. For `1<=L<q`, every pair with `d>=q-L` has its first index in `[1,L]` and its second in `[q-L+1,q]`. Cauchy between the two interval histograms gives

\[
 \boxed{\quad\sum_{q-L\le d<q}c_d(a)\ll L^{3/2}.\quad}   \tag{17}
\]

The target at gap `d` here is constrained to be the same twist's `a^(-d)`; this is stronger than allowing arbitrary independent gap targets. At the other endpoint, `sum_(d<=H)c_d(a)<=H(H+1)/2`.

For a fixed `0<epsilon<1/2`, set `H=floor(p^(1/2-epsilon))`, `L=floor(p^(2/3-epsilon))`. Both endpoint contributions are `o(p)` uniformly in the actual twist. In fact their sum is `O(p^(1-3epsilon/2))`, so for every fixed integer `k>1/(3epsilon)`, its **proved** `2k`th parameter moment is `o(p^(2k-1))`. The total middle contribution still has mean `(q-1)/2+o(p)` by (1), but no corresponding high-moment estimate at `a=1` follows.

### 3.1. Simultaneous parameter, target, and gap localization

The parameter Fourier transform in Section 2 and the multiplicative characters used to test the **target** are different transforms. Nevertheless their frequencies are linked by the gap: if `chi` is a target character, its parameter character at gap `d` is `chi^d`. This yields the following exact reduction of the still-unproved discrepancy to a smaller arithmetic sum.

Fix `0<epsilon<1/10`, and take

\[
 R=\lfloor p^{1/10-\epsilon}\rfloor,\quad
 U=\lfloor p^{1/4-\epsilon}\rfloor,\quad
 H=\lfloor p^{1/2-\epsilon}\rfloor,\quad
 L=\lfloor p^{2/3-\epsilon}\rfloor.                         \tag{17a}
\]

For a nonprincipal target character set

\[
 T_{\chi,d}=\sum_{n=1}^{q-d}\chi(P_d(n)),\qquad
 P_d(X)=\prod_{j=1}^d(X+j).
\]

Then, **uniformly in every actual twist `a`**, 

\[
 \boxed{\quad
 C_2(a)-{q-1\over2}
 = {1\over q}\!\sum_{\substack{\chi\ne1\\\operatorname{ord}\chi>U}}
   \ \sum_{\substack{H<d<q-L\\
        \operatorname{ord}(\chi^d)>R\\\chi(-1)^d=1}}
     \chi(a)^d T_{\chi,d}
   +O_\epsilon\!\bigl(p^{1-\epsilon+o(1)}\bigr).
 \quad}                                                    \tag{17b}
\]

Here `ord(chi^d)=ord(chi)/gcd(ord(chi),d)`. In particular, for odd `d` the retained target character is even; for even `d` either target parity is possible. At `a=1` every factor `chi(a)^d` is 1. Thus the desired pair asymptotic is equivalent to this explicitly displayed **middle-gap, high-target-order, high-even-parameter-order sum** being `o(pq)`. This is a reduction, not such an estimate.

*Proof.* Target-character orthogonality gives the exact identity

\[
 C_2(a)-B={1\over q}\sum_{\chi\ne1}\sum_{d=1}^{q-1}
                  \chi(a)^d T_{\chi,d},\qquad B={q-1\over2}. \tag{17c}
\]

Let `A_U(a)` be the portion with target-character order at most `U`. Pairing each character with its conjugate and putting `S_chi(a)=sum_(n=1)^q chi(n!)chi(a)^n` gives

\[
 A_U(a)={1\over2q}\sum_{\substack{\chi\ne1\\\operatorname{ord}\chi\le U}}
              \bigl(|S_\chi(a)|^2-q\bigr).
\]

The actual uniform bound `|S_chi(a)|<<p^(7/8)` and the fact that there are at most `U tau(q)` such characters imply `||A_U||_infty << U tau(q) p^(3/4)`. Applying the parameter projection `Q_R` costs at most the factor `1+tau(q)^2` in (13a). This step is necessary: a sharp Fourier cutoff does not in general preserve a pointwise bound.

For the two discarded gap tails, set `F_tail=sum_(d<=H or d>=q-L)(c_d-(q-d)/q)` and let `A_(U,tail)` be its target-character portion of order at most `U`. The bounds above, (17), and the trivial `|T_(chi,d)|<=q-d` give

\[
 \|F_{\rm tail}\|_\infty
 \ll H^2+H+L^{3/2}+L^2/q,\qquad
 \|A_{U,\rm tail}\|_\infty
 \ll U\tau(q)(H+L^2/q).
\]

Thus `Q_R(F_tail-A_(U,tail))` is also `o(p)` by (13a). Combining this with (13) and the projected bound for `A_U`, and using `tau(q),q/phi(q)=p^(o(1))`, leaves exactly the sum in (17b). The total displayed error is `O_epsilon(p^(1-epsilon+o(1)))`. □

No estimate is claimed for the remaining sum, or for a corresponding middle-gap high moment. The removal of short/long gaps and two sets of Fourier modes does not itself supply the missing arithmetic smoothness at `a=1`.

## 4. Aggregate Chebotarev: all squarefree mixed gap moments

Put `F_d(X)=P_d(X)-1` and `rho_d(p)=#{x in F_p:F_d(x)=0}`. Each `F_d` is irreducible over `Q`: in a monic integer factorization `F_d=AB`, evaluation at `-1,...,-d` gives `A+B=0` at `d` points, impossible because it is a nonzero polynomial of degree less than `d`.

**Theorem 3.** For any fixed pairwise coprime integers `d_1,...,d_t>=2`,

\[
 \lim_{X\to\infty}{1\over\pi(X)}\sum_{p\le X}
 \prod_{i=1}^t\rho_{d_i}(p)=1.                            \tag{18}
\]

The same holds for every subcollection. In particular all mixed centered products with distinct chosen degrees have limiting mean 0.

*Proof.* In the compositum of the splitting fields, the Galois action on each root set is transitive. Any orbit in their Cartesian product projects onto every root set, so its size is divisible by every `d_i`. Their product divides its size, which is at most their product; hence there is a single orbit. Burnside and Chebotarev give (18), including for every subcollection. No independence of the splitting fields is assumed. □

There is a useful, but carefully qualified, probabilistic consequence. Fix `H`, let the chosen degrees be the primes `ell<=H`, and put `mu_H=sum_(ell<=H)1/ell`. Sample a uniformly random Galois element, independently selecting one of the `ell` algebraic roots for each `ell`. Equivalently, one may first sample a Frobenius conjugacy class with its Chebotarev density and then a representative: after random marking the conditional joint law is conjugacy-invariant. The events that the selected roots are fixed have every joint probability `prod 1/ell` by (18); hence they are **independent** Bernoulli variables with these parameters. This independence is for the extra marked roots, not for the root counts themselves.

For all sufficiently large `p` depending on this fixed `H`, the finitely many nonzero resultants and integers `ell!-1` are not divisible by `p`. Thus roots from different gaps give distinct nonfinal indices, and the factorial deficit `D_p=q-|{n!:1<=n<=q}|` is at least `sum rho_ell(p)`, which in turn dominates the number of marked successes. Therefore, for `0<delta<1`,

\[
 \limsup_{X\to\infty}{\#\{p\le X:D_p<(1-\delta)\mu_H\}\over\pi(X)}
 \le \exp(-\delta^2\mu_H/2).                              \tag{19}
\]

The limit in `X` is taken **before** increasing `H`. This supplies another genuine density-one divergence result, not a linear deficit. It does not replace the stronger effective density-one estimate in `DensityOneDeficit.md`. There is no uniform Chebotarev estimate here when `H` grows with `p`; moreover even a uniform mean of 1 for a pairwise-coprime family with degrees below `p` would give only `O(pi(p))=o(p)` mean collisions. All composite gap degrees and high joint/diagonal correlations would still have to be handled. Also, for every fixed `H`, infinitely many primes split all the `F_d`, `2<=d<=H`, so pointwise root counts cannot simply be replaced by their prime means.

## 5. A permutation/Wilson model with the correct twist mean and an exceptional 1

This section is a rigorous **obstruction**, not an actual-factorial estimate.

**Theorem 4.** Fix `K>1/2`. For every sufficiently large odd prime `p` there is a permutation `u_1,...,u_q` of `G` with `u_1=1` and `u_(q+1-i)=-u_i`. With `X_0=1`, `X_n=prod_(i<=n)u_i`, and `F_a(n)=a^nX_n`, its collision counts `C_2^X(a)` satisfy

\[
 \frac1q\sum_{a\in G}C_2^X(a)
 ={q-1\over2}+O_K\bigl(\tau(q)\sqrt{q\log q}\bigr),
 \qquad C_2^X(1),C_2^X(-1)\ge Kq.                         \tag{20}
\]

The exact Wilson identities hold for all twists. If `p=3 mod 4`, both square classes separately have the mean in (20), with the same error order. In particular every fixed high even moment around `q/2` is at least a positive constant times `q^(2k-1)`: the criterion needed to eliminate the exceptional twist fails.

*Construction and proof.* Let `m=q/2`, `L=ceil(sqrt(2Kq))`, and `D=2L+1`. For large `p`, choose `L` distinct generic four-orbits `{v,-v,v^-1,-v^-1}` in `G`, avoiding the sign-pair `{1,-1}`, and set the first `D` multipliers to

\[
 1,\quad v_1,v_1^{-1},\quad\ldots,\quad v_L,v_L^{-1}.   \tag{21}
\]

These occupy distinct sign-pairs. Choose one member of each of the remaining `N=m-D` sign-pairs and place them in the rest of the first half. Put `u_(q+1-i)=-u_i`. This is a permutation, has product `-1`, and gives `X_nX_(q-n)=(-1)^(n+1)`. The indices `1,3,...,2L+1` all have `X_n=1`; hence they produce at least `L(L+1)/2>=Kq` collision pairs at both twists `1` and `-1`.

Choose the orientations of the `N` remaining sign-pairs so that, for every nonprincipal character `chi` of `G`,

\[
 \left|\sum_{i=1}^N\chi(z_i)\right|\ll_K\sqrt{q\log q}. \tag{22}
\]

For an even character the full sign-pair sum is zero, so deleting the `D=O_K(sqrt q)` used pairs costs at most `D`. For an odd character independent random signs and Hoeffding's inequality give (22) simultaneously for the at most `q` characters with positive probability. Fix such orientations and uniformly permute these `N` chosen values within the remaining first-half positions.

We record the elementary bound used below. If `z_1,...,z_N` have modulus 1 and `1<=t<=N-1`, then

\[
 \left|{1\over\binom Nt}\sum_{|I|=t}\prod_{i\in I}z_i\right|^2
 \le {1\over N-1}+{\left|\sum_i z_i\right|^2\over N(N-1)}. \tag{23}
\]

For `t<=N/2`, expose a random `(t-1)`-subset and average the last factor over its complement; Cauchy and the exact second moment of a random subset give (23). For larger `t`, take complements and conjugate. A consequence is that, for a random permutation of the chosen values and exponents `e_i in {0,1,2}` having at least one `1` and at least one non-`1`,

\[
 \left|\mathbb E_\pi\prod_i\chi(z_{\pi(i)})^{e_i}\right|
 \ll_K\sqrt{\log q/q}.                                     \tag{24}
\]

To see this, group all exponent-1 positions with the larger of the exponent-0 and exponent-2 groups. Their union has at least `N/2` positions and both types occur. Condition on the labels in that union; (23) applies to a uniform subset of those labels, with `chi` or `chi^-1`. Averaging the squared label sum over the uniform random union gives `O(N+|sum chi(z_i)|^2)`; (22) proves (24).

For any pair of observed indices at gap `d`, character orthogonality gives

\[
 \mathbb E_a\mathbf1_{F_a(n+d)=F_a(n)}
 ={1\over q}\sum_{\chi^d=1}\chi(X_{n+d}/X_n).            \tag{25}
\]

Reflect indices in the second half to anchors in `[0,m]`. For anchors `x<y`, the quotient in (25), up to a sign and possible inversion, has exponents `0,1,2` on the random labels, with exponent 1 exactly on `(x,y]`. Thus (24) applies unless that interval contains none or all `N` random positions. The equal-anchor pairs cost `O(tau(q))` in the total mean. If no random position occurs, both anchors are at most `D`; their total cost is `O(D^2 tau(q)/q)`, using `sum_(d<=Y) gcd(d,q)<=Y tau(q)`. If all random positions occur, there are `O(D)` pairs and their total cost is `O(D)`. The contribution of all remaining nonprincipal terms is

\[
 O_K\!\left(\sqrt{\log q/q}\,{1\over q}
 \sum_{d<q}(q-d)\gcd(d,q)\right)
 =O_K(\tau(q)\sqrt{q\log q}).                              \tag{26}
\]

The principal terms give `(q-1)/2`. Consequently the **expectation over random orderings** has the mean asserted in (20).

To obtain one deterministic ordering with a two-sided estimate, connect an ordering with mean at most that expectation to one with mean at least it by adjacent swaps. Swapping adjacent first-half multipliers changes only two prefix values, at indices `i` and `q-i`. Changing a single prefix value changes the averaged collision count by at most `4 tau(q)`: each affected pair at gap `d` has collision probability at most `gcd(d,q)/q`, and there are at most two such pairs for each `d`. Thus a swap changes the mean by at most `8 tau(q)`. At the first crossing of the expectation, (20) holds. All swaps retain the forced prefix, permutation, and reflection.

Finally, for any reflected word and any target `x`,
`E_a r_a(x)<=q^(-1)sum_(n=1)^q gcd(n,q)<=tau(q)`. When `p=3 mod 4`, multiplication by `-1` interchanges the square classes. The Wilson endpoint identity
`C_2^X(a)-C_2^X(-a)=r_a(-1)-r_a(1)-1` therefore makes their two means differ by `O(tau(q))`, proving the final assertion. □

The model is deliberately not the ordered factorial word: its gap-two count at `a=1` is at least `L`, whereas the actual equation `(n+1)(n+2)=1` has at most two roots. The construction does not claim the actual uniform nonprincipal-character bound or full Costas properties. Thus it shows why the mean plus these particular symmetries is insufficient; it does not rule out an argument using the numerical order `1,2,...,q`.

## 6. Verification and remaining step

`python3 Submission/check_exceptional_twist_478.py` checks 63,700 actual `p`-cycle lag/ratio instances, 691,656 affine-power candidates, 902 `q`-cycle ratios and 665,136 `q`-cycle affine-power candidates (including nonunit exponents), 1,798 all-slope power-sum identities, 962 factorial multiplication identities, 1,669 Wilson/Fourier/order identities, 124,136 cyclic-group projection/divisor identities, 7,954 finite subgroup-projection and two-axis localization identities, 14,670 endpoint/window instances, and 360 finite symmetric-mean cases. It finds no additional near-surjective large `q`-cycle slope in the tested range; this does not prove their absence in general. It also checks short-gap root diagnostics on 666 primes and the construction and exact twist-mean identity at `p=503`. In that finite **synthetic** example, `q=502`, the twist mean is `251.2211`, the square/nonsquare means are `250.6534` and `251.7888`, but `C_2^X(1)=2408`, `C_2^X(-1)=2475`, and the gap-two count is 64. By contrast the actual factorial word at `p=503` has `C_2(1)=256` and twist mean `250.5279...` (the latter is `0.4980674 p`). These numbers are finite checks, not evidence of an asymptotic proof.

The unresolved step is an actual ordered-arithmetic bound for the even, high-order sum in (13), or another argument giving the needed pointwise/moment control of the middle gaps. Theorem 2 rules out a broad family of exact symmetries, not all possible transformations. Neither the subgroup means nor the fixed-degree Chebotarev result provides the necessary cancellation. The original support problem remains open in this investigation; no literature-wide novelty claim is made. `Submission/Spec.lean` retains SHA-256 `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
