# Marked factorial-gap root sums at polynomial scales

## Outcome and what is not proved

This note proves a genuine **all-prime**, polynomial-scale power saving over the degree-only sum, determines exactly why that saving is still insufficient for a global collision-energy improvement, and gives a polynomial-scale obstruction to several natural relaxed methods.  It does **not** prove `C_2 << p^(3/2-epsilon)`, nor a genuine factorial counterfamily to such a bound.  No assertion about the Erdős 478 density limit follows.  No novelty outside the checked local corpus is claimed.

For an odd prime `p`, set `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and

\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 \rho_d(a)=\#\{x\in\mathbb F_p:P_d(x)=a\},\quad a\ne0.
\]

For `1<=d<=q`, every such root has its least representative in `0<=n<=q-d`, so

\[
 \rho_d(a)=\#\{0\le n<n+d<p:P_d(n)=a\}.
\]

Thus `rho_d(1)` is the marked count with `n=0` included.  If `c_d` instead means the original positive-index count, then exactly

\[
 c_d=\rho_d(1)-{\bf1}_{d!\equiv1\ (p)},\qquad
 C_2=\sum_{1\le d<q}c_d.
\]

The field-root and ordinary nonwrapping formulations are genuinely equivalent; the endpoint is not silently discarded.

The main bound, uniform in `p`, `1<=H<=q` and `a,lambda in F_p^*`, is

\[
 \boxed{\ \sum_{d\le H}\rho_d(a\lambda^d)\le\tfrac52H\sqrt p.\ } \tag{1}
\]

The monic degree bound also gives `sum rho_d(a lambda^d)<=H(H+1)/2`. The targets in (1) may depend on `p`, but must have the displayed exponential dependence on `d`; they may **not** be chosen independently gap by gap. Section 1 first gives simpler constants `6` (when `a=1`) and `12` (arbitrary `a`); Section 1a proves the sharper form above.

The autocorrelation-smoothing argument in Section 1a also proves, uniformly for the target family in (1),

\[
 \sum_{d\le H}\rho_d(a\lambda^d)
 \le\bigl(H+\pi\sqrt{2p}\bigr)
     \left(\frac{\pi}{2\sqrt2}\sqrt p+\frac14\right).     \tag{1a}
\]

In particular, whenever `H/sqrt(p) -> infinity`, the upper bound is
`(pi/(2 sqrt(2))+o(1)) H sqrt(p)`, uniformly in `a,lambda`. This improves the constant, not the exponent.

For every fixed `1/2<alpha<1`, taking `H=floor(p^alpha)` gives the requested formal shape

\[
 \sum_{d\le H}c_d\le\sum_{d\le H}\rho_d(1)
 \ll p^{\alpha+1/2}
 \asymp H^{2-\delta_0},\qquad
 \delta_0=1-\frac1{2\alpha}>0.                           \tag{2}
\]

For example, `alpha=3/5` gives `sum c_d << p^(11/10)=H^(11/6)`, so `delta_0=1/6`.  **This is exactly the boundary, not an improvement of `C_2`.**  A fixed saving beyond it, e.g. `sum c_d << H sqrt(p) p^(-eta)` for `eta>0`, is the missing input.  Section 2 gives the exact threshold.  A consistent reflected word over `F_p^*` in Section 6 actually attains `H sqrt(p)` at every polynomial scale `alpha in (1/2,1)`, while satisfying all marked degree bounds and the marked pair-spacing bounds.  It is not the factorial word and therefore is not a counterexample to the genuine target.

There are also explicit consequences for simultaneous splitting.  For any `lambda != 0`, if all `P_d(X)-lambda^d` for `1<=d<=H` split into `d` **distinct** roots modulo `p`, then

\[
 \boxed{\quad
 p\ge \frac{1}{2\sin^2(\pi/[2(H+1)])}
   \ge \frac{2(H+1)^2}{\pi^2}.\quad}                    \tag{3}
\]

In addition, for any `epsilon>0`, at most `5 sqrt(p)/epsilon` degrees in `[H/2,H]` can satisfy `rho_d(lambda^d)>=epsilon d`.  Thus for `H=p^alpha`, `alpha>1/2`, a vanishing fraction of the upper-half degrees can be fully split.  This does not force a power saving over `H sqrt(p)`.

Finally, the actual complex roots are exponentially close to the consecutive integer roots of `P_d`, but their algebraic height grows like `log d`; a detailed calculation and a simultaneous-splitting example show why this Archimedean closeness is not a modular-closeness theorem.  The product of pairwise resultants has logarithmic size `Theta(H^4 log H)`, and the direct resultant-valuation incidence bound loses a factor of order `p` at the degree-saturation scale.  These are quantified in Sections 4--5.

## 1. A block-energy bound for a single marked target

We first prove a finite word lemma.  Let `w_0,...,w_(N-1)` be an arbitrary word, and put

\[
 e_d=\#\{0\le n<N-d:w_{n+d}=w_n\},\qquad
 E_I=\sum_z r_I(z)^2,
\]

where `r_I(z)` counts the letter `z` in an interval `I`.  Assume `e_d<=d` for every `1<=d<N`.  For any `1<=L<=H<=N`, let `E(L)=sum_(1<=d<L) e_d`.

For any interval `I` of length `M`, use all zero-padded length-`L` windows.  Every letter occurrence is counted `L` times, and there are `M+L-1` window positions.  Cauchy--Schwarz for each letter gives the exact finite inequality

\[
 E_I\le\frac{M+L-1}{L^2}
 \left(ML+2\sum_{1\le d<L}(L-d)e_d(I)\right)
 \le\frac{M+L-1}{L}\left(M+2\sum_{d<L}e_d(I)\right).  \tag{4}
\]

Here `e_d(I)` is the number of same-letter `d`-pairs with both endpoints in `I`.

Partition the word into consecutive blocks of length `H`, and let `I_j` be block `j` together with block `j+1` (truncated at the word end).  Each pair at distance at most `H` lies in some `I_j`; every position and every pair lies in at most two such intervals; and `|I_j|+L-1<=3H`.  Summing (4) gives

\[
 \sum_j E_{I_j}\le\frac{3H}{L}\bigl(2N+4E(L)\bigr).     \tag{5}
\]

For a fixed `a` acting bijectively on the letter set, the number of pairs `(x,y)` in `I_j^2` with `w_y=a w_x` is

\[
 \sum_z r_{I_j}(z)r_{I_j}(az)\le E_{I_j}                \tag{6}
\]

by Cauchy.  For `a=1`, the number of increasing equal-letter pairs is at most `E_{I_j}/2`.  Hence the count of pairs at distance `<=H` is bounded by half the right side of (5) at equality, and by its full right side for any fixed `a`.

Now set `w_n=f_n lambda^(-n)` for `0<=n<=q`; it is a word of length `N=p`.  Its equal-letter gap count is

\[
 e_d=\rho_d(\lambda^d)\le d.
\]

For `H>=L=ceil(sqrt(p))`, use `E(L)<=L(L-1)/2` in (5), and `p/L<=sqrt(p)`, `L-1<sqrt(p)`. This gives the preliminary bounds `6H sqrt(p)` for equality and `12H sqrt(p)` for the fixed multiplier `a`. For `H<L` the direct degree sum is already at most `H sqrt(p)`. In (6), multiplication by `a` is a permutation of `F_p^*`. This proof uses one common target/cocycle throughout; no target average is substituted for the marked root count.

The sharper root-rich consequence follows from (1): if `rho_d(lambda^d)>=epsilon d` for `d in [H/2,H]`, each such term is at least `epsilon H/2`.

### 1a. Sharper constant by smoothing the autocorrelations

The following argument also handles the arbitrary fixed multiplier `a` without losing a factor of 2. Let a word `w_0,...,w_(N-1)` have equality-gap counts `e_d<=d`, and let `T` be **any permutation** of its alphabet. Set

\[
 e_d^T=\#\{0\le n,n+d<N:w_{n+d}=T(w_n)\}\qquad(d\in\mathbb Z).
\]

For `L>=2`, choose nonnegative weights `k_0,...,k_(L-1)`, not all zero, and write `K=sum_i k_i`. Extend the word by zero outside its range, and define `F_t(z)=sum_i k_i 1_{w_(t+i)=z}`. Then, for every integer `D`,

\[
 C_D^T:=\sum_{t,z}F_t(z)F_{t+D}(Tz)
 =\sum_{i,j}k_i k_j e^T_{D+j-i}
 \le\sum_{t,z}F_t(z)^2=:C_0,                           \tag{6a}
\]

by Cauchy and the fact that `T` is a permutation. All terms are nonnegative. Summing over `2-L<=D<=H+L-1`, each `e_d^T`, `1<=d<=H`, occurs with total coefficient at least `K^2`: for every `i,j` choose `D=d+i-j`. Consequently

\[
 K^2\sum_{1\le d\le H}e_d^T\le (H+2L-2) C_0,\qquad
 C_0\le N\sum_i k_i^2+\sum_{i,j}|i-j|k_i k_j.          \tag{6b}
\]

For the second inequality use `e_d<=d`, with `e_d=0` for `d>=N`. Now take

\[
 k_i=\sin\!\left(\frac{\pi(i+1/2)}L\right),\quad 0\le i<L.
\]

The identities

\[
 K=\csc\!\left(\frac{\pi}{2L}\right),\qquad
 \sum_i k_i^2=\frac L2,\qquad
 \sum_{i,j}|i-j|k_i k_j=\frac L4 K^2                  \tag{6c}
\]

hold for every `L>=2`. For the last, put `K_b=sum_(i<b)k_i=K(1-cos(pi b/L))/2` and use
`sum_(i,j)|i-j|k_i k_j=2 sum_(b=1)^(L-1) K_b(K-K_b)`.
Thus

\[
 \sum_{1\le d\le H}e_d^T\le(H+2L-2)
 \left(\frac L4+\frac{NL}{2}\sin^2\frac{\pi}{2L}\right). \tag{6d}
\]

Choosing `L=ceil(pi sqrt(N/2))` and using `sin x<=x` yields the explicit bound

\[
 \sum_{1\le d\le H}e_d^T\le
 (H+\pi\sqrt{2N})\left(\frac{\pi}{2\sqrt2}\sqrt N+\frac14\right). \tag{6e}
\]

Apply this with `N=p`, `w_n=f_n lambda^(-n)`, and `T(z)=az` to get (1a). To obtain the uniform constant in (1), use the degree bound if `H<=4 sqrt(p)`:
`sum rho_d/(H sqrt(p)) <= 2+1/(2 sqrt(p))<5/2`. Otherwise `p>=17`, and (1a) gives

\[
 \frac{\sum_{d\le H}\rho_d(a\lambda^d)}{H\sqrt p}
 \le \frac{\pi}{2\sqrt2}+\frac{\pi^2}{8}+
 \frac{1/4+\pi\sqrt2/16}{\sqrt{17}}<\frac52.
\]

If `H/sqrt(p)->infinity`, the additive `O(p+H)` term in (1a) is lower order. This sharper estimate still has the boundary exponent in (10). Applied at every intermediate `j<=H` in the weighted window sum, it recovers the known leading constant `pi/(4 sqrt(2))` for `C_2=O(p^(3/2))`; it does not improve that exponent.

## 2. Exact exponent needed by the full collision problem

For `H<=q`, boundary-inclusive sliding windows on the positive-index factorial word give

\[
 q+2C_2\le\frac{q+H-1}{H^2}
 \left(qH+2\sum_{d<H}(H-d)c_d\right),                  \tag{7}
\]

and therefore

\[
 C_2\ll p^2/H+(p/H)\sum_{d<H}c_d.                       \tag{8}
\]

If at `H=floor(p^alpha)` one has `sum_(d<=H)c_d << H^(2-delta)`, then

\[
 C_2\ll p^{2-\alpha}+p^{1+\alpha(1-\delta)}.          \tag{9}
\]

Both exponents are strictly below `3/2` **if and only if**

\[
 \alpha>1/2,\qquad \delta>1-\frac1{2\alpha}.            \tag{10}
\]

The saving in (2) has equality in the second condition, so (9) gives no exponent improvement.  More precisely, if

\[
 \sum_{d\le H}c_d\ll H\sqrt p\,p^{-\eta}
\]

for fixed `alpha>1/2`, `eta>0`, then (8) yields
`C_2 << p^(3/2-min(alpha-1/2,eta))`.  The relaxed word in Section 6 shows that a proof of this stronger input must use additional arithmetic beyond the properties listed there.

## 3. A spectral prime-size constraint for simultaneous splitting

For an arbitrary finite word of length `N`, the autocorrelations `e_d`, with `e_0=N`, form a positive-semidefinite Toeplitz matrix: for real `v_0,...,v_H`,

\[
 \sum_{i,j=0}^{H}v_iv_j e_{|i-j|}
 =\sum_{a,t}\left(\sum_{j=0}^{H}v_j{\bf1}_{w_{t-j}=a}\right)^2\ge0, \tag{11}
\]

where the word is extended by zero outside its index interval.

If every `P_d(X)-lambda^d`, `1<=d<=H`, has `d` distinct roots over `F_p`, the twisted factorial word in Section 1 has `N=p` and `e_d=d` for all `d<=H`.  Take `n=H+1` and

\[
 v_j=\cos\left(\frac{\pi(j+1/2)}n\right),\qquad 0\le j<n.
\]

Then `sum_j v_j=0`, `sum_j v_j^2=n/2`, and, writing `V_k=sum_(0<=j<k)v_j`,

\[
 V_k=\frac{\sin(\pi k/n)}{2\sin(\pi/(2n))},\quad
 \sum_{i,j}v_iv_j|i-j|=-2\sum_{k=1}^{n-1}V_k^2
 =-\frac{\sum_jv_j^2}{2\sin^2(\pi/(2n))}.
\]

Substitute into (11) to get the first inequality in (3); `sin x<=x` gives the second.  More generally, putting `b_d=d-rho_d(lambda^d)>=0`, the same test and `|sum_j v_j v_(j+d)|<=sum_j v_j^2` give the quantitative finite deficit

\[
 \sum_{d\le H}b_d\ge\frac12\left[
 \frac1{2\sin^2(\pi/[2(H+1)])}-p\right]_+.              \tag{11a}
\]

This supplies a constant-fraction degree deficit when `H/sqrt(p)` is large, but not the extra power required by (10).  Importantly, all field roots, including a possible zero start, were counted, so no assumption such as `p>H!` is needed.  For fixed `H`, Chebotarev still supplies arbitrarily large primes splitting all `P_d-1`, on which `sum_(d<=H)rho_d(1)=H(H+1)/2`.  If additionally `p>H!`, the positive-index sum is that quantity minus 1.  Thus (3) merely proves the explicit necessary condition `H+1 <= (pi/sqrt(2))sqrt(p)` and does not contradict fixed-`H` saturation.

## 4. Actual complex roots, units, and heights

Write `F_d=P_d-1`.  It is irreducible over `Q`: a nontrivial factorization into monic `G,K in Z[X]` gives `G(-j)K(-j)=-1`, hence `G(-j)+K(-j)=0` at `d` different integers, while the nonzero polynomial `G+K` has degree `<d`.

For `d>=7`, set

\[
 A_{j,d}=(j-1)!(d-j)!,\quad
 A_* = \lfloor(d-1)/2\rfloor!\,\lceil(d-1)/2\rceil!.
\]

Then `A_*>4(d-1)`.  On `|z+j|=2/A_(j,d)`,

\[
 |P_d(z)|\ge2\prod_{i\ne j}\left(1-\frac{2}{A_{j,d}|i-j|}\right)
 \ge2\left(1-\frac{2(d-1)}{A_*}\right)>1.
\]

Rouché gives one root of `F_d` in each of these disjoint discs.  Complex conjugation shows that these roots `alpha_j=-j+t_j` are all real and simple, and

\[
 |t_j|<\frac2{A_{j,d}},\qquad \operatorname{sgn}(t_j)=(-1)^{j-1}. \tag{12}
\]

Every `alpha+j` is an algebraic unit: its norm is `(-1)^d F_d(-j)=(-1)^(d+1)`.  For the absolute logarithmic height, using all `d` conjugates and (12), uniformly in `1<=j<=d`,

\[
 h(\alpha)=\frac{\log d!}{d}
  +O\!\left(\frac{\log(2d)}{dA_*}\right),\qquad
 h(\alpha+j)=\frac{\log A_{j,d}}{d}
  +O\!\left(\frac{\log(2d)}{dA_*}\right).                \tag{13}
\]

For the second identity compare `log^+|j-i+t_i|` with `log|j-i|` when `i!=j`; the `i=j` term is zero.  Both heights are `log d+O(1)` uniformly in `j`, rather than tending to zero.  In particular, an exponentially small one of the real conjugates of a unit does not make its global height small.

If `B_d=prod_(k=1)^(d-1) k!`, then

\[
 \left|\log\frac{\operatorname{disc}(F_d)}{B_d^2}\right|
 \le\frac{16d\,\mathcal H_{d-1}}{A_*},\qquad
 \log\operatorname{disc}(F_d)
 =d^2\log d-\tfrac32d^2+O(d\log d),                       \tag{14}
\]

where `Harmonic` `mathcal H_m=sum_(j<=m)1/j`.  To prove the first bound, compare each root difference with `j-i` and use `|log(1+u)|<=2|u|` for `|u|<=1/2`.  Thus the discriminant is *relatively* close to an integer square, but it still has `exp(Theta(d^2 log d))` size.

**Modular versus real closeness.**  For any fixed `H,K`, Chebotarev gives infinitely many primes splitting all `F_2,...,F_H` into distinct roots.  Exclude finitely many primes dividing the nonzero integers `F_d(-j+t)` for `2<=d<=H`, `1<=j<=d`, `|t|<=K`.  For the remaining primes, *every* modular root has circular distance greater than `K` from *every* `-j`, while (12) makes the corresponding complex roots extremely close to those integers.  An integer root of `F_d` cannot occur by irreducibility.  Taking `K=H` and choosing one arbitrarily large such prime for each `H` gives an actual-factorial diagonal example.  Its primes may be enormous relative to `H`; it is **not** a counterexample when `H=p^alpha`.

As one explicit discriminant constraint, for even `d=2k<p` put `A=(2k-1)!!/2^k` in `F_p`.  If `F_(2k)` splits distinctly, its roots occur in pairs about `-(2k+1)/2`, and

\[
 \left(\frac{A^2-(-1)^k}{p}\right)=1.                   \tag{15}
\]

This is a necessary quadratic-character condition, not a proved simultaneous-splitting density estimate.

## 5. Resultants: exact height loss

The irreducibility above gives `R_(d,e)=Res(F_d,F_e) != 0` for `d<e`.  Every complex root `alpha` of `F_d` has `|alpha|<=d+1`, and `F_e(alpha)=prod_(j=d+1)^e(alpha+j)-1`.  Hence for `e<=H`,

\[
 |R_{d,e}|\le 2^d(2H+1)^{d(e-d)},\qquad
 R_{d,d+1}=(-1)^{d+1}.                                   \tag{16}
\]

For `B_H=prod_(1<=d<e<=H)|R_(d,e)|`, summing the exponents yields

\[
 \log B_H\le {H+1\choose3}\log2+{H+2\choose4}\log(2H+1)
 =O(H^4\log H).                                           \tag{17}
\]

The scale in (17) is genuinely sharp for the full product.  For `d,h=e-d` in `[H/4,H/3]`, (12) gives, for all sufficiently large `H`,

\[
 \prod_{k=1}^{h}(d+k-i+t_i)\ge\tfrac34\frac{(e-i)!}{(d-i)!}
 \ge\tfrac34 h!,\qquad |R_{d,e}|\ge(h!/2)^d.
\]

There are `Theta(H^2)` such pairs, each with logarithm `Omega(H^2 log H)`; hence

\[
 \boxed{\log B_H=\Theta(H^4\log H).}                     \tag{18}
\]

Let `nu_(d,e)` count distinct common field roots.  The Sylvester matrix modulo `p` has nullity at least `nu_(d,e)`, so `nu_(d,e)<=v_p(R_(d,e))`.  If `S=sum_(d<=H)rho_d(1)`, Cauchy over `p` possible starts gives

\[
 \frac12\left(\frac{S^2}{p}-S\right)
 \le\sum_{d<e}\nu_{d,e}
 \le\frac{\log B_H}{\log p}.                             \tag{19}
\]

At `H=p^alpha`, the right side is `O(H^4)`; at the hypothetical fully saturated scale `S~H^2`, the forced overlap is only `Omega(H^4/p)`.  Thus this straight product-height argument has a factor-`p` gap and even falls short of the trivial degree sum.  (18) rules out fixing this by a better estimate of the *ordinary size of the entire resultant product*.  It does not rule out a new bound on its `p`-adic valuation or a more structured subproduct.

## 6. A polynomial-scale, reflected, consistent nonfactorial obstruction

This section is an explicit **relaxed model**, not a factorial counterexample.  It shows sharpness of the exponent in (1), even if one insists on all of the following:

* a single word over `F_p^*`, with `w_0=w_1=1`, `w_q=-1`, and the exact Wilson reflection `w_n w_(q-n)=(-1)^(n+1)`;
* all marked gap bounds `e_d<=d` and, for all `d,h>=1`,
  `#{n:w_n=w_(n+d), w_(n+h)=w_(n+d+h)}<=h-1`;
* the genuine cocycle relation for gap ratios of a single word and its induced even/odd reflection.

For every sufficiently large prime `p`, such a word has

\[
 \sum_{d\le\lfloor p^\alpha\rfloor}e_d\asymp_\alpha p^{\alpha+1/2}
 \quad\text{for each fixed }1/2<\alpha<1.                 \tag{20}
\]

Its multipliers are **not** the actual sequence `1,2,...,p-1`; no permutation or nonzero-target polynomial bounds are claimed.

### 6a. An auxiliary finite-field word

Let `ell>=5` be an odd prime, `B=ell-1`, `N_0=ell B`, and define

\[
 u_{b\ell+r}=(b+1)r+b^2\pmod\ell,
 \quad 0\le b<B,\quad 0\le r<\ell.                      \tag{21}
\]

Each block is a permutation of all `ell` letters.  Let `a_d` be its equal-letter gap counts and `t_d(h)` the corresponding equal-root pair counts.  We claim

\[
 a_d\le2d,\qquad a_d\le2\ell,\qquad t_d(h)\le2h.      \tag{22}
\]

For `d<ell`, no within-block pair has equal letters.  A crossing pair with `d=s` and remainder `r>=ell-s` satisfies

\[
 (s+2)b+r+2s+1=0\pmod\ell.
\]

Unless `s=ell-2`, each of the `s` possible `r` determines `b`; in the exceptional case there are at most `B-1=ell-2=s` possible blocks.  Thus `a_d<=d`.  If `d>=ell`, then, for each block and each of the two possible carries, the equality has a nonzero coefficient of `r`, so there are at most two starting positions per block: `a_d<=2ell<=2d`.

For `h<ell`, if neither of the equal endpoints crosses a block boundary when shifted by `h`, the distinct block slopes make a second equality impossible.  Hence the first remainder `r`, or the second remainder `r'`, lies in the last `h` positions of a block; there are at most `2h` possible `r`.  For each such `r`, there is at most one starting block `b`: writing the block difference as `A>=1` and `v=d mod ell`, the first equality is

\[
 (v+2A)b+A r+(A+1)v+A^2=0.                              \tag{23}
\]

If its coefficient of `b` is nonzero this is immediate.  Otherwise, when exactly one endpoint crosses, the shifted equality has coefficient `+/-2`; when both cross, its difference from (23) is `A h !=0`.  (All arithmetic here is modulo the odd prime `ell`.)  Thus `t_d(h)<=2h`.  For `h>=ell`, `t_d(h)<=a_d<=2ell<=2h`, proving (22).

For any `T<=B-1`, every pair of blocks at distance `t<=T` gives exactly `ell` equal-letter pairs, all at ordinary index distance `<(t+1)ell`.  Therefore

\[
 \sum_{d<=(T+1)\ell}a_d\ge
 \ell\sum_{t=1}^{T}(B-t).                                \tag{24}
\]

### 6b. Embedding with reflection

By Bertrand's postulate choose, for every sufficiently large `p`, a prime `ell` with `ell asy sqrt(p)` and `p>=400 ell^2`; for instance choose a prime between `floor(sqrt(p)/40)` and twice that integer.  Put the old word `u_i` at positions `2+10i`, using `ell` field values `a_0,...,a_(ell-1)` selected from **different** generic orbits `{a,-a,a^(-1),-a^(-1)}` in `F_p^*`; choose `a_0!=2`, which is possible within its four-element orbit.  The entire old word fits in the left half `2,...,m-1`, `m=q/2`.  At the reflected positions place `-a_i^(-1)`.  These `ell` reflected letters are distinct from all old letters.

Set `w_0=w_1=1`, `w_(q-1)=1`, `w_q=-1`.  At the midpoint choose `w_m=-1` if `m` is odd; if `m` is even choose a square root of `-1`.  For all other left-half indices, assign private reflected pairs of field letters using unused generic four-orbits: two left positions of the same parity use the two disjoint pairs of one orbit under `a -> (-1)^(n+1)/a`.  There are enough orbits: with `F=m-2-N_0` filler positions, at most `F/2+1=q/4-N_0/2` orbits are needed, while at least `(q-4)/4-ell` remain, and `N_0/2>=ell+1`.  All filler letters are unique across the full word and avoid the old and exceptional letters.  This constructs the exact reflection, with no unwanted collisions.

For gaps within the old span, equality edges are two reflected copies of the auxiliary edges, and occur only at multiples of 10; the only other edges are the few forced ones among the endpoints and possibly the midpoint.  Thus `e_d<=d`: for old gaps use `2a_(d/10)<=4d/10`, and each forced gap carries only one edge.  For `t_d(h)`, pairs entirely in a half contribute at most `4h/10` when `10|h` and zero otherwise.  Cross-half pairs contribute at most `4ell^2` and require
`h>=q-4-20N_0>300ell^2` for large `p`.  Their sum is therefore at most `h-1`; forced gaps have a single root.  This proves the marked spacing assertion.

Equation (24), the dilation by 10, and the two copies imply (20): when `H=p^alpha`, `H/ell -> infinity` and `H/N_0 ->0`, giving a lower bound `>>H ell >> H sqrt(p)`; the upper bound is the word lemma in Section 1.  Define `Q_d(n)=w_(n+d)/w_n` in the nonwrapping range and zero outside.  Then `Q_(d+e)(n)=Q_d(n)Q_e(n+d)` and `Q_d(q-d-n)=(-1)^d Q_d(n)` exactly.  Nevertheless `Q_1(1)=w_2/w_1=a_0!=2`, and the functions are not the factorial polynomials.  Thus (20) is an obstruction only to deductions from the displayed relaxed conditions, not a counterfamily for actual `P_d`.

## 7. Structured values and cross-gap continuation

The companion [`MarkedRootIncidence478.md`](MarkedRootIncidence478.md) proves the genuine all-prime restriction

\[
 \#\{n,d:1\le d\le H,\ 0\le n<n+d<p,\ f_n=f_{n+d}\in B\}
 \le5H\,p^{1/3}|B/B|^{1/6}.                             \tag{25}
\]

Thus marked collisions **whose common factorial value lies in** a set with `|B/B|<=p^(1-epsilon)` save `p^(-epsilon/6)` relative to `H sqrt(p)`. This does not control unrestricted collisions. The continuation also proves an explicit subgroup-only triple bound, and isolates the same-start count `T_H=sum_(d<e<=H)|R_d intersect R_e|`: an open estimate `T_H<<H^(2-tau)` at `H=p^alpha`, `alpha>1/2`, would yield
`C_2<<p^(2-alpha)+p^(3/2-alpha tau/2)`. Its proposed finite-field point-curve estimate is **conditional**; the analogous complex theorem does not automatically transfer to `F_p`.

## 8. Local sources and verification

The local corpus checked includes Garaev--Luca--Shparlinski, *Character Sums and Congruences with n!* (`/corpus/src/math_0403422/math0403422.tex`, Theorem `AverValues`); Grebennikov--Sagdeev--Semchankau--Vasilevskii, *On the sequence n! mod p* (`/corpus/src/2204.01153/2204.01153.tex`); and Klurman--Munsch, *Distribution of factorials modulo p* (`/corpus/src/1505.01198/factorialsfinal.tex`).  Existing exact root identities and the stronger all-target triple-overlap theorem are in `Submission/GlobalCollisionInvestigation478.md`.  The all-target theorem has a different quantifier from (1).

`Submission/check_marked_root_sum_478.py` checks the finite-word and exact autocorrelation-smoothing inequalities, the genuine factorial counts including the zero-start boundary and exponential targets, the explicit reflected obstruction, every marked degree and pair-spacing condition on the tested instances, and the Gram inequality. `Submission/check_marked_root_geometry_478.sage` checks exact algebraic root isolation, heights/discriminants, resultants, and the even-degree character condition in small cases. `Submission/check_marked_incidence_478.sage` checks finite-characteristic instances of the geometry in the companion note. These checks do not replace the proofs and do not establish an asymptotic factorial saving beyond (2). `Submission/Spec.lean` was not edited.
