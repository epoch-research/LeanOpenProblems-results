# A subgroup-generation barrier to special-prime factorial correlations

## Status

The all-prime image limit in Erdős 478 is **not proved or disproved** here. No infinite family with a fixed positive deviation of the actual factorial image from `1-1/e` is obtained. This note isolates and proves an obstruction to a natural number-theoretic special-prime construction using *many simultaneous factorial multiplication identities*. The obstruction is global; it does not use fixed-gap root counts. No literature-wide novelty claim is made. `Submission/Spec.lean` is unchanged.

Let `p` be an odd prime, `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and let `2<=B<p`. Put

\[
 H_B=\langle k^k:2\le k\le B\rangle\le\mathbb F_p^*,\qquad
 L_B=|H_B|=\operatorname{lcm}_{2\le k\le B}\operatorname{ord}_p(k^k).
\]

The main facts proved below are:

1. If `m(B,p)` is the number of primes `ell<=B` with `ell` not dividing `q`, and `h=floor(log q/log B)`, then whenever `m>=h`,
   \[
     L_B\ge {m\choose h}. \tag{1}
   \]
2. For fixed `A>1`, if `B >= (log p)^A`, then
   \[
     L_B\ge p^{1-1/A-o(1)}. \tag{2}
   \]
   In particular, if `B` grows faster than every fixed power of `log p`, then `L_B=p^{1-o(1)}`. If `L_B<=p^{1-delta}` for a fixed `delta>0`, then for every `eta>0` one eventually has `B < (log p)^(1/delta+eta)`.
3. For fixed `eta>0`, if
   \[
      B\ge \exp\big((1+\eta)\sqrt{\log p\log\log p}\big), \tag{3}
   \]
   then, for all sufficiently large `p`, `L_B>p/B`. Consequently there are **no off-diagonal matched pairs** in the simultaneous duplication-through-`B` ratio vectors over their full common index interval.
4. Using the standard Burgess character-sum theorem, for every fixed `epsilon>0`, if `B>=p^(1/4+epsilon)` then `H_B=F_p^*` for all sufficiently large `p`. This is stronger as a subgroup-generation conclusion, but (3) reaches a much shorter common-index threshold for the absence of ratio matches.

These assertions limit one proposed source of long global correlations. They do not estimate the support of `f_n`.

## 1. Simultaneous multiplication ratios and their exact collision count

For `2<=k<p`, define

\[
 t_{k,a}=\lfloor ap/k\rfloor\quad(0\le a<k),\qquad
 C_k=\prod_{a=0}^{k-1}f_{t_{k,a}},
\]
\[
 R_k(n)=\frac{\prod_{a=0}^{k-1}f_{t_{k,a}+n}}{C_k f_{kn}}
 \quad(0\le n\le\lfloor p/k\rfloor).
\]

All subscripts lie between 0 and `q`. In `F_p`,

\[
 R_k(n)=k^{-kn}.                                             \tag{4}
\]

Indeed the remainders `r_a=ap-k t_{k,a}` permute `0,...,k-1`; hence `t_{k,a}=-r_a/k` in the field, and

\[
 \prod_{a=0}^{k-1}(t_{k,a}+j)
 =k^{-k}\prod_{r=0}^{k-1}(kj-r)
 =k^{-k}\frac{f_{kj}}{f_{k(j-1)}}.
\]

Multiplying over `j=1,...,n` gives (4). No divisibility condition `k|p-1` is needed.

Set `N=floor(p/B)`, and let `V(n)=(R_2(n),...,R_B(n))`, `1<=n<=N`. Then

\[
 V(n)=V(s)\quad\Longleftrightarrow\quad L_B\mid(n-s).       \tag{5}
\]

Writing `N=a L_B+b`, `0<=b<L_B`, the exact number `T_B` of **ordered off-diagonal** matches is

\[
 T_B=L_Ba(a-1)+2ab\le N^2/L_B.                              \tag{6}
\]

Thus (3) immediately gives `T_B=0`. By (2), when `B` grows faster than every fixed power of `log p`, (6) gives `T_B<=p^(1+o(1))`. A bound of order `p^(1+o(1))` still permits `Omega(p)` matches, and these matches are equalities of ratios of products, not singleton factorial collisions.

## 2. Why the subgroup cannot be too small

If `ell<=B` is prime and `ell` does not divide `q`, then `ell^ell` is one of the generators of `H_B`, and raising it to an integer power inverse to `ell` modulo `q` shows `ell in H_B`. Each product of `h` distinct such primes is a different positive integer at most `B^h<=q`, hence a different element of `H_B`. This proves (1).

For (2), replace `B` by `B_0=floor((log p)^A)` and write `m=m(B_0,p)` and `h=floor(log q/log B_0)`. The prime number theorem, or a Chebyshev lower bound, and `omega(q)<=log q/log 2` give

\[
 m\gg \frac{(\log p)^A}{\log\log p},\quad
 h\sim\frac{\log p}{A\log\log p},\quad
 \log(m/h)=(A-1+o(1))\log\log p.
\]

Since `binom(m,h)>=(m/h)^h`, the logarithm of (1)'s right side is at least `(1-1/A-o(1)) log p`. This proves (2). The two stated corollaries follow by choosing fixed `A` arbitrarily large or any fixed `A>1/delta`.

For (3), write `b=log B`, `t=ceil(log q/b)`, and `y=floor(q^(1/t))`. Then `y<=B`. Under (3), `t=O(sqrt(log p/log log p))` and `y` is much larger than every fixed power of `log p`. At least `c y/log y` primes at most `y` do not divide `q`, for an absolute `c>0`. Their `t`-element products are distinct elements of `H_B`, and therefore

\[
 \log L_B\ge t\log\frac{c y}{t\log y}
 \ge \log q-t\log(C\log p)-o(1)                            \tag{7}
\]

for an absolute constant `C`. The last inequality uses `t log y=log q+o(1)` and `t log y<=log q`. Moreover `t<=log q/b+1`, so the ratio of `t log(C log p)` to `b` is at most `(1+o(1))/(1+eta)^2`. Thus (7) is strictly greater than `log(p/B)` for large `p`, proving `L_B>p/B`. This proof needs only the ordinary lower bound for prime counting, not Chebotarev or character sums.

## 3. Burgess-strength full generation

Suppose `H_B` were proper. Choose a nonprincipal multiplicative character `chi` of order `d>1` trivial on `H_B`. For every `n<=B`, `chi(n)^n=1`; hence

\[
 \chi(n)=1\quad\text{whenever }n\le B\text{ and }(n,d)=1.  \tag{8}
\]

Fix `0<epsilon<3/4` and suppose `B>=p^(1/4+epsilon)`. Put `X=floor(p^(1/4+epsilon))` and `T=p^(epsilon/4)`. The Burgess bound for prime modulus, with a sufficiently large fixed integer parameter, supplies a constant `kappa=kappa(epsilon)>0` such that uniformly for nonprincipal `chi` and `M>=p^(1/4+epsilon/2)`,

\[
 \left|\sum_{n\le M}\chi(n)\right|\ll_\epsilon M p^{-\kappa}.
\]

This follows from the standard bound `M^(1-1/r) p^((r+1)/(4r^2)+o(1))`; the prime modulus is cube-free and permits arbitrary fixed `r`. By Möbius inversion, using Burgess for divisors `t<=T` and the trivial estimate for `t>T`,

\[
 \left|\sum_{\substack{n\le X\\(n,d)=1}}\chi(n)\right|
 \ll_\epsilon X\tau(d)(p^{-\kappa}+T^{-1})
 \ll X p^{-\kappa'}                                      \tag{9}
\]

for some fixed `kappa'>0` and large `p`, since `d|p-1` and `tau(d)=p^{o(1)}`. However, by (8) the same sum equals

\[
 X\frac{\varphi(d)}d+O(\tau(d))=X p^{-o(1)},                 \tag{10}
\]

where `phi(d)/d>=1/tau(d)`. Equations (9) and (10) contradict each other. Therefore `H_B=F_p^*`. If `epsilon>=3/4` the displayed condition is eventually impossible because `B<p`. A statement of Burgess' bound covering prime moduli appears in `/corpus/src/2010.09530/2010.09530.tex`, introduction, equation `burgess`.

## 4. The special-prime construction and its precise failure

For any fixed positive integers `B,D`, Chebotarev gives arbitrarily large rational primes splitting completely in

\[
 \mathbb Q(\zeta_D,2^{1/D},3^{1/D},\ldots,B^{1/D}).
\]

At such primes, `D|q` and every `2<=k<=B` is a `D`th power; hence `H_B` is contained in the subgroup of `D`th powers and `L_B<=q/D`. From Cauchy or (6),

\[
 T_B\ge N^2/L_B-N\ge D N^2/q-N.                            \tag{11}
\]

Taking `B=j`, `D=j^3`, and then choosing the splitting prime `p_j` sufficiently large and increasing gives an unconditional infinite prime sequence with `T_B/p_j` tending to infinity. These are exact coincidences among the **derived vectors** `V(n)`, not actual equal factorial residues. Our lower bound (2) shows quantitatively why one cannot prescribe a power-saving `L_B<=p^(1-delta)` in such a construction while allowing `B` to grow faster than `(log p)^(1/delta+eta)`. Chebotarev treats each `B,D` as fixed before choosing `p`; it supplies no conflicting bound on `B` in terms of that prime.

The distinction between ratio equality and singleton equality is explicit even for real factorials. At `p=17`, `k=2`, `n=2`, `s=6`, the two ratios in (4) are both 4. But their six factorial values, at indices `(2,10,4,6,14,12)`, are `(2,14,7,6,8,12)` and are pairwise distinct. A large number of identities of form (5) therefore supplies no lower bound for the number of equal factorial values without an additional argument.

Precisely, with `r(a)=#{1<=n<=q:f_n=a}`, define `C_j=sum_a binom(r(a),j)` and `D_p=q-|A_p|`. For all primes,

\[
 C_2-C_3\le D_p\le C_2.                                     \tag{12}
\]

A fixed-epsilon disproof would follow, for instance, from `C_2/p<=1/e-epsilon` or `(C_2-C_3)/p>=1/e+epsilon` along an infinite prime sequence. None of (1)--(11) implies either inequality. Conversely, the sufficient Poisson-moment route `C_j/p -> 1/j!` for every fixed `j` is not established. Even obtaining the second moment alone would not determine support.

## 5. Long-gap separation for the actual factorial word

There is an unconditional quantitative way to see that the abundant ratio matches in (11) do not automatically become singleton collisions. This argument uses a uniform **long-gap character sum**, not the fixed-gap polynomial-root bounds.

For a divisor `d|q`, let `E_B` be the number of ordered pairs `n!=s`, both in `[1,N]`, for which `V(n)=V(s)` and in addition `f_n=f_s`. If `L_B<=N/2`, then, uniformly in `p,B,d`,

\[
 \frac{E_B}{T_B}\le\frac1d+
 O\!\left(\frac{L_B+p^{7/8}(\log(2p))^{1/4}}{N}\right).     \tag{13}
\]

In particular, choose the Chebotarev sequence in section 4 with `B=j`, `D=d=j^3` and primes so large that `j p_j^(-1/8)(log(2p_j))^(1/4)->0`. Since `L_B/N<=O(j^-2)`, both (11) and (13) hold and give

\[
 T_B/p_j\to\infty,\qquad E_B/T_B\to0.                       \tag{14}
\]

Thus almost all the **actual**, phase-matched multiplication-ratio pairs on this infinite prime sequence have `n! != s!`. This still does not bound `E_B/p_j`: an `o(1)` fraction of a superlinear set of pairs can contain `Omega(p_j)` singleton coincidences. Nor does it imply that any specified number of all other factorial pairs collide.

To prove (13), use the following standard shift-and-Weil estimate, valid for any nonprincipal multiplicative character `chi`, any interval `I` contained in `[1,q-h]`, and `K<=h<=q-K`, where `K=floor(p^(1/4)/(log(2p))^(1/2))`:

\[
 \left|\sum_{n\in I}\chi\!\left(\prod_{j=1}^h(n+j)\right)\right|
 \ll p^{7/8}(\log(2p))^{1/4}.                               \tag{15}
\]

For completeness, average shifts `0<=s<K`. For `u<s`, the ratio of the two shifted interval products is

\[
 \prod_{j=u+1}^{s}\frac{n+h+j}{n+j}.
\]

Its zeros and poles are distinct because `K<=h<=q-K`; hence it is not a power of the character order. The Weil bound and interval completion give `O(K sqrt(p) log(2p))` for each off-diagonal shifted correlation. Cauchy--Schwarz gives a total bound

\[
 O\!\left(K+\frac p{\sqrt K}
       +p^{3/4}\sqrt{K\log(2p)}\right),
\]

which is (15); intervals shorter than `K` are trivial.

For `h=jL_B` with `K<=h<N`, character orthogonality on the index-`d` subgroup of `F_p^*` bounds the number of singleton collisions at this gap by `(N-h)/d+O(p^(7/8)(log(2p))^(1/4))`. For `h<K` use the trivial bound `N-h`. Summing these bounds over positive multiples of `L_B` and both orientations, the short gaps contribute `O(N(K/L_B+1))` and the character errors contribute `O((N/L_B)p^(7/8)(log(2p))^(1/4))`. Finally `T_B>=N^2/L_B-N>=N^2/(2L_B)` under `L_B<=N/2`, and `K` is dominated by the displayed character error. This proves (13).

## 6. Prime-divisor bottleneck and verification

For `1<=i<j<p`, the singleton collision is equivalent to

\[
 p\mid \Bigl(\prod_{t=i+1}^j t-1\Bigr).                      \tag{16}
\]

Summing over primes `X<p<=2X`, the bare bound on the size of this integer permits `O(j-i)` prime divisors above `X`; summing over all `i<j<=2X` gives only `O(X^3)`. The Poisson-scale total would be `O(X^2/log X)`. Thus an actual prime-divisor construction or prime-average proof needs a much sharper, collective distribution estimate for these long factorial differences; Chebotarev for a fixed field or the ratio identities do not provide it.

`python3 Submission/check_prime_factor_global_barrier478.py` checks (1), (4)--(6), and the displayed `p=17` example over all odd primes below 200. At `p=65537`, `B=2`, `N=32768`, `L_B=16`, a direct count gives `T_B=67076096` but only `E_B=1064` matching pairs also satisfy `n! = s!`; this is a finite diagnostic, not (14). These finite tests do not prove the asymptotic statements. At `p=2^31-1`, the previously recorded actual value `|A_p|=1357475164` has ratio `0.63212363265088`, near `1-1/e=0.63212055882856`; that single prime is neither an infinite family nor a disproof. `Submission/Spec.lean` remains SHA-256 `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
