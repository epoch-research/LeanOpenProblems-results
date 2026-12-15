# Factorial character sums: special-function and spectral L² barriers

## Status and normalization

No all-prime bound `C2=O(p)` or Poisson second-moment asymptotic is proved here, and no such result was found in the local sources checked. The search is not an exhaustive or current literature search: external DNS was unavailable. `Submission/Spec.lean` was not modified. In particular, none of the artificial words below is claimed to be the factorial word.

The results below include: an exact unitary Mellin--Gauss reduction; an explicit all-prime leading constant at the existing `p^(5/2)` scale; a true factorial target-1 Chebotarev obstruction; a p-adic nondivisibility result; and two precise spectral/countermodel obstructions. The strongest countermodel satisfies Wilson reflection, all individual zero-target gap bounds, and substantially stronger simultaneous individual character/twisted-interval bounds than those currently known for the actual factorials, yet has nonprincipal family L² of order `p^(5/2)`. It necessarily fails the actual ordered factorial recurrence, and in particular fails multiplier permutation. No claim of literature-wide novelty is made.

Throughout let `p` be odd, `q=p-1`, `G=F_p^*`, `f_n=n! mod p` for `0<=n<=q`, and

\[
 r(a)=\#\{1\le n\le q:f_n=a\},\quad
 C_2=\sum_{a\in G}{r(a)\choose2},\quad
 E=\sum_{a\in G}r(a)^2=q+2C_2.
\]

For `p=2` the only character is principal and `C2=0`. Orthogonality gives the exact identities

\[
 \boxed{\quad \sum_\chi |S_\chi|^2=qE=q^2+2qC_2,
 \qquad \sum_{\chi\ne1}|S_\chi|^2=2qC_2.\quad}             \tag{1}
\]

Thus **total** family `O(p^2)` is equivalent to `C2=O(p)`, because the principal character already contributes `q^2`. This would imply the linear image bound `|A| >> p` by `|A|>=q^2/E`; no such bound appeared in the sources checked. The independent-uniform occupancy model predicts `C2=(q-1)/2+o(q)`, hence nonprincipal sum `~p^2` but total sum `~2p^2`. If the displayed `sum_chi |S_chi|^2~p^2` is interpreted with the principal character included and leading constant 1, it instead demands `C2=o(p)`. This would force `|{f_1,...,f_q}|=q-o(p)`, since `q-|A|<=C2`, contrary to the conjectural `(1-1/e)p` image size. Neither limiting assertion is proved. Convergence of the occupancy proportions at each fixed multiplicity alone also needs uniform integrability before one may infer the second moment.

The exact Wilson reflection `f_n f_(q-n)=(-1)^(n+1)` holds for `0<=n<=q`. The inclusive sum is `T_chi=S_chi+1`; for `chi(-1)=1`, reflecting proves `T_chi=conjugate(T_chi)`, and hence `S_chi` is real. Every `S_chi` is a cyclotomic integer.

## 1. An explicit all-prime bound at the existing exponent

For `1<=d<q` define

\[
 c_d=\#\{1\le n\le q-d:f_{n+d}=f_n\}.
\]

The collision equation is `prod_(j=1)^d(n+j)=1`, so `c_d<=d` and `C2=sum_d c_d`. Set `c_d=0` for `d>=q`. For every integer `H>=1`,

\[
 \boxed{\quad E\le { (q+H-1)(H+1)\over4}
  \left[1+(2q-1)\tan^2\!\left({\pi\over2(H+1)}\right)\right].\quad} \tag{2}
\]

Consequently, taking `H` nearest to `pi sqrt(q/2)`,

\[
 C_2\le {\pi\over4\sqrt2}\,q^{3/2}+O(q),\qquad
 \sum_{\chi\ne1}|S_\chi|^2
 \le {\pi\over2\sqrt2}\,q^{5/2}+O(q^2).                 \tag{3}
\]

This is only an explicit constant at the known exponent, not an improvement to `O(p^2)`. The `O(p N^(3/2))` family bound on an interval, and the individual bound used below, are in Garaev--Luca--Shparlinski.

**Proof.** Put `w_j=sin(pi(j+1)/(H+1))` for `0<=j<H`, and `W=sum w_j`. Use all `q+H-1` zero-padded length-`H` windows of the word. Cauchy gives

\[
 W^2 E\le(q+H-1)\left(q\sum_jw_j^2+
      2\sum_{1\le d<H}c_d\sum_j w_jw_{j+d}\right).
\]

Replace `c_d` by `d`. With `theta=pi/(H+1)`,

\[
 W=\cot(\theta/2),\quad \sum_jw_j^2=(H+1)/2,\quad
 \sum_{i,j}|i-j|w_iw_j={(H+1)\cos\theta\over4\sin^2(\theta/2)}.
\]

These identities give (2). The displayed choice of `H` minimizes the leading term and yields (3). The estimate holds for every word satisfying `c_d<=d`, not just for factorials. □

The known individual estimate is, uniformly over nonprincipal characters, intervals `I` of length `N`, and fixed-degree additive phases,

\[
 \left|\sum_{n\in I}\chi(f_n)e_p(P(n))\right|
 \ll_{\deg P} N^{3/4}p^{1/8}(\log p)^{1/4}.              \tag{4}
\]

For example, characters of order at most `B` are at most `B^2` in number, so their total `|S_chi|^2` is at most `O(B^2 p^(7/4) sqrt(log p))`. This is `o(p^2)` when `B=o(p^(1/8)/(log p)^(1/4))`; it says nothing about the remaining high-order family.

## 2. Complete Mellin and Gauss transforms are an exact L² isometry

Let `e_p(x)=exp(2 pi i x/p)`,

\[
 H(t)=\sum_{n=1}^q e_p(tf_n),\qquad
 g(\psi)=\sum_{t\in G}\psi(t)e_p(t).
\]

For **every** character, including the principal one,

\[
 \boxed{\quad \sum_{t\in G}\overline{\chi(t)}H(t)
       =g(\overline\chi)S_\chi.\quad}                    \tag{5}
\]

For `chi!=1`, `|g(conjugate chi)|=sqrt(p)`; for the principal character, `g(1)=-1`. Multiplicative Parseval therefore gives

\[
 \sum_{\chi\ne1}|S_\chi|^2
 ={q\over p}\sum_{t\ne0}|H(t)|^2-{q^2\over p},\qquad
 \sum_{t\ne0}|H(t)|^2=q+2pC_2.                            \tag{6}
\]

Thus the normalized Gauss factors are phases on the entire nonprincipal character subspace: applying (5), Gross--Koblitz, or Mellin Parseval **without a new bound on the transformed factorial observable** preserves exactly the missing L² energy. This does not rule out an argument that exploits new arithmetic in `H`.

There is also an exact parity split. Put `E_-=sum_a r(a)r(-a)`. Then

\[
 \sum_{\chi(-1)=1}|S_\chi|^2={q\over2}(E+E_-),\quad
 \sum_{\chi(-1)=-1}|S_\chi|^2={q\over2}(E-E_-).           \tag{7}
\]

Both sides are nonnegative, but the realness of the even family by itself supplies no upper bound of order `p^2`.

## 3. Gross--Koblitz, p-adic gamma, divisibility, and holonomy

Choose an embedding of the `q`th roots of unity into `Q_p` and let `omega` be the Teichmüller character. For `1<=j<=q-1`, Gross--Koblitz gives, with `pi^q=-p` and `pi= zeta_p-1 mod (zeta_p-1)^2`, 

\[
 g(\omega^{-j})=-\pi^j\Gamma_p(j/q).                      \tag{8}
\]

Morita's definition gives, for all `0<=n<=q`,

\[
 \Gamma_p(n+1)=(-1)^{n+1}n!,\qquad
 S_{\omega^j}=\sum_{n=1}^{q}
       \omega\!\left((-1)^{n+1}\Gamma_p(n+1)\right)^j.   \tag{9}
\]

Formula (8) explicitly evaluates the **Gauss multiplier** in (5), not the remaining factorial observable. Formula (9) exactly repackages its terms. For even `j` the sign disappears, but the Teichmüller phase is locally constant on each `p`-adic residue disk: `Gamma_p(n+p)/Gamma_p(n)=1 mod p` follows directly from Wilson. The `p` sampled residues are therefore precisely the different disks, not many points in one analytically oscillating disk. For odd `j` the extra alternating sign is not continuous as a function on `Z_p`. These are obstacles to a naive p-adic stationary-phase argument, not a theorem excluding all possible p-adic methods.

Reduction modulo `p` makes the holonomic issue explicit. For `1<=j<=q-1` put

\[
 F_j(z)=\sum_{n=0}^{q}(n!)^jz^n\in F_p[z],\qquad
 \vartheta=z\frac d{dz}.
\]

Then the exact, truncated identity is

\[
 \boxed{\quad (1-z(\vartheta+1)^j)F_j(z)=1,\qquad
 F_j(1)\equiv 1+S_{\omega^j}\pmod p.\quad}               \tag{10}
\]

The formal differential order ranges up to `p-2`; knowing valuations of individual sums does not by itself control their complex absolute values. In fact the **complete** set of reductions already encodes every collision fiber. If `M_j=sum_(n=1)^q f_n^j in F_p` for `0<=j<q`, then

\[
 r(a)\equiv q^{-1}\sum_{j=0}^{q-1}M_j a^{-j}\pmod p.
\]

Since `0<=r(a)<=q<p`, its residue determines `r(a)` as an integer. Thus evaluating the entire family in (10) would recover the original occupancy exactly; the identity alone does not supply the needed estimate. As a separate interpolation check, let `P_p(X)` be the degree-`<p` polynomial with `P_p(n)=n!` on `F_p`. Lagrange interpolation and `sum n n!=-1 mod p` give

\[
 [X^{p-2}]P_p=1,\qquad
 [X^{p-1}]P_p=-\sum_{n=0}^{p-1}n!\pmod p.                 \tag{11}
\]

So its degree is `p-2` or `p-1`, and the standard degree-only Weil estimate for `chi(P_p(x))` or `e_p(tP_p(x))` is vacuous. A future argument might exploit special factorization or different low-conductor structure, but it is not supplied by this interpolation.

For a character of exact order `d=ell^a`, all its values are `1 mod (1-zeta_d)`, so

\[
 S_\chi\equiv q\equiv0\pmod{1-\zeta_d}.                   \tag{12}
\]

When nonzero its cyclotomic norm is a nonzero integer divisible by `ell`. Norm/divisibility alone gives no archimedean upper bound. In the other direction, universal divisibility by `p` is false on an infinite actual-factorial family:

**Proposition.** For every prime `p=5 mod 8`, the quadratic character `lambda` satisfies

\[
 \boxed{\quad S_\lambda\equiv2\pmod4,\qquad p\nmid S_\lambda.\quad} \tag{13}
\]

**Proof.** Put `m=q/2`, which is even. Wilson gives `(m!)^2=-1`. Since `p=5 mod 8`, `-1` is not a fourth power, so `lambda(m!)=-1`. Reflection gives

\[
 S_\lambda+1=2\sum_{n=0}^{m-1}\lambda(f_n)+\lambda(f_m)
 \equiv-1\pmod4,
\]

because the sum of `m` signs is even. Thus `S_lambda=2 mod 4`. It is a nonzero integer of absolute value at most `q<p`, so `p` does not divide it. Dirichlet gives infinitely many such primes. □

## 4. Actual target 1 can be maximally exceptional in a full target average

For `1<=H<q` and `a in G`, define

\[
 M_H(a)=\sum_{d=1}^H\#\{1\le n\le q-d:f_{n+d}=a f_n\}.
\]

The complete target average is exactly

\[
 {1\over q}\sum_{a\in G}M_H(a)
 =H-{H(H+1)\over2q}.                                      \tag{14}
\]

Nevertheless, for **every fixed** `H>=2`, a positive-density set of arbitrarily large actual primes has

\[
 \boxed{\quad M_H(1)=\sum_{d=2}^H d={H(H+1)\over2}-1.\quad} \tag{15}
\]

Thus, along a diagonal with `H->infinity` and `p` arbitrarily large relative to `H`, target 1 is a factor `~H/2` above the full target average and simultaneously saturates every degree bound `c_d<=d` for `2<=d<=H`. This does **not** show `C2` is superlinear: the diagonal may be chosen with `H^2=o(p)`.

**Proof.** For `d>=2`, `F_d(X)=prod_(j=1)^d(X+j)-1` is irreducible over `Q`. Indeed a nontrivial monic integral factorization `F_d=AB` would give `A(-j)B(-j)=-1`, hence `A(-j)+B(-j)=0` at `d` distinct integers although `A+B` is nonzero of degree `<d`. It is therefore separable. Chebotarev supplies a positive-density set of primes splitting the composite splitting field of `F_2,...,F_H` completely. Delete finitely many primes dividing discriminants and take `p>H!`. Then every `F_d` has `d` distinct roots. A root cannot lie in `p-d,...,p-1`, where a factor vanishes, or at 0, because `0<d!-1<p`. Thus every root is a valid starting index. The `d=1` root is 0 and excluded. This proves (15), while counting all pairs proves (14). □

For a finite check, the actual prime `p=449` has `(c_1,c_2,c_3,c_4)=(0,2,3,4)`; the average of `M_4(a)` is `3.977678...`, while `M_4(1)=9`.

The missing full-family cancellation can be written without any heuristic. Let

\[
 A_\chi=\sum_{1\le n<m\le q}\chi(f_m/f_n).
\]

Then `2 Re A_chi=|S_chi|^2-q`, and

\[
 C_2-{q-1\over2}={1\over2q}\sum_{\chi\ne1}(|S_\chi|^2-q). \tag{16}
\]

The Poisson second-moment prediction is exactly that the signed right-hand numerator is `o(q^2)`. A mean over targets, or bounds on a few characters, does not establish it.

## 5. The unmarked spectral operator has no factorial information

On `(t,y) in (Z/qZ) x G`, let `a_t=t+1` in `F_p`, and use the cyclic skipped-base map `T(t,y)=(t+1,a_t y)`. Its character-`chi` Koopman block is

\[
 (U_\chi v)(t)=\chi(a_t)v(t+1).
\]

Write `d_t=chi(f_t) lambda^(-t)` with `lambda^q=chi(-1)` and `D=diag(d_t)`. If `B` is the cyclic shift, then

\[
 \boxed{\quad U_\chi=D^{-1}(\lambda B)D,\quad
 \operatorname{Spec}(U_\chi)=\{z:z^q=\chi(-1)\}.\quad}   \tag{17}
\]

In fact the same spectrum holds for **any ordering** of the multipliers in `G`, not just numeric order. `T^q(t,y)=(t,-y)` and all `q/2` orbits have length `2q`, so the unmarked spectrum/zeta function is independent of the order. The factorial information is in the eigenvectors and the marked observable.

This limitation can be witnessed by two explicit nonfactorial words. Let `q=4r`, `t=2r`, fix a primitive `g`, and write `x_n=g^{s_n}`.

* Low-support word: `s_0=0`, `s_(2k-1)=0`, `s_(2k)=k` for `1<=k<=t`. Its `q` multipliers form a permutation of `G`, it has the exact Wilson reflection, and `C2=binom(t,2)`.
* Higher-support word: set `s_0=0`, `s_(2k+1)=k` for `0<=k<r`, `s_(2k)=t-k` for `1<=k<=r`, `s_q=t`, and `s_(q-i)=(i+1)t-s_i` for `1<=i<t`. It too has multiplier permutation and exact Wilson reflection, but `C2=r`.

Thus their **same** `chi`-indexed spectra (17) accompany nonprincipal L² sums `q t(t-1) ~ q^3/4` and `q^2/2`, respectively. Infinitely many primes satisfy `q=0 mod 4`. The low word violates the true small-gap root bounds; neither word uses the actual order `a_t=t+1`. Hence the example disproves a deduction from the unmarked spectrum, multiplier multiset, and Wilson alone, not one using the full factorial recurrence.

A marked trace makes the remaining problem explicit. Let `D_z` multiply by `z` on `y=1` and by 1 elsewhere; let `U f=f o T`, `K_z=U D_z`, `J f(t,y)=f(t,-y)`, and let `P_0` project to phase 0. Then

\[
 {1\over q}\operatorname{tr}(P_0 K_z^qJ)
 ={1\over q}\sum_{a\in G}z^{r(a)},\qquad
 q^2\left.\frac{d^2}{dz^2}{1\over q}\operatorname{tr}(P_0 K_z^qJ)\right|_{z=1}
 =\sum_{\chi\ne1}|S_\chi|^2.                              \tag{18}
\]

Indeed `K_z^qJ` is diagonal, with its phase-0 entry at ordinate `y` equal to `z` raised to the number of `j` with `yf_j=1`. Thus estimating the marked derivative is exactly the original energy problem, not a consequence of (17).

## 6. Strong individual estimates plus all zero-target gap bounds still allow `p^(5/2)`

The following theorem is a countermodel to a proposed deduction, not a bound for the actual factorials.

**Theorem.** Fix an integer `d>=0`. For every sufficiently large odd prime `p`, there are `x_0,...,x_q in F_p^*` with `x_0=x_1=1`, `x_q=-1`, exact Wilson reflection, and the following properties:

1. For every `h>=1`, the number of pairs `1<=n<n+h<=q` with `x_n=x_(n+h)` is at most `h`.
2. Simultaneously for every nonprincipal multiplicative character, every interval `I subset [1,q]` of length `N`, and every `P in F_p[X]` of degree at most `d`,

\[
 \left|\sum_{n\in I}\chi(x_n)e_p(P(n))\right|
 \ll_d N^{3/4}\sqrt{\log p}.                              \tag{19}
\]

3. Nevertheless

\[
 C_2(x)\ge\left({1\over8\sqrt2}+o(1)\right)q^{3/2},\qquad
 \sum_{\chi\ne1}\left|\sum_{n=1}^q\chi(x_n)\right|^2
 \gg p^{5/2}.                                             \tag{20}
\]

The sums in (19) are cyclotomic integers for `P=0`, and the even ones are real by reflection. The bound (19) is stronger than (4) for every fixed `d` and sufficiently large `p`. It even holds for any polynomial-size family of bounded deterministic weights prescribed before the random relabeling, in place of the polynomial phases; it does not cover weights chosen adaptively from the resulting word.

**Construction and proof.** Work additively in the exponent group `Z/qZ`, set `t=q/2`, and choose the largest odd prime `Q<=sqrt(t-2)`. By the prime number theorem, `Q^2/t->1`. Let `L=t-Q^2-2`, so `L=o(t)` and `2Q+L<t/2` for large `t`. Put `s_0=s_1=0` and, for `0<=a,b<Q`,

\[
 s_{2+aQ+b}=1+Q(a\bmod2)+((b+a^2)\bmod Q).             \tag{21}
\]

Fill the remaining `L` positions before `t` with the distinct colors `2Q+1,...,2Q+L`. Set `s_t=0` if `t` is odd and `s_t=t/2` if `t` is even; set `s_q=t`; finally reflect by

\[
 s_{q-i}=(i+1)t-s_i\pmod q\qquad(1\le i<t).             \tag{22}
\]

The distinct nonzero colors appearing at positions `1<=i<t` lie in `(0,t/2)` and belong to pairwise distinct orbits under sign and addition of `t`. Their reflected nonzero colors are outside `(0,t/2)`.

To check the gap bound in the `Q`-by-`Q` block, write `h=uQ+v`, `0<=v<Q`. Same colors require equal row parity, so only one of the no-carry row shift `u` and carry shift `u+1` can occur. If the eligible shift is a nonzero even `s<Q`, equality requires

\[
 2sa+s^2+v=0\pmod Q,
\]

which fixes at most one row `a`. Consequently the block has no collisions for `h<Q`, at most `v` for `h=Q+v`, and at most `Q` for `h>=2Q`. In each case twice its count is at most `h`; reflection contributes at most a second copy. Fillers are unique and have no cross-half collisions. The only additional repeated zeros occur at indices `{1,q-1}` (and also `t` if `t` is odd), at gaps greater than any block gap; they do not violate `c_h<=h`.

The `Q` even-row colors occur `(Q+1)/2` times apiece in the first block, and the `Q` odd-row colors occur `(Q-1)/2` times apiece. Hence that block alone supplies

\[
 Q\left[{(Q+1)/2\choose2}+{(Q-1)/2\choose2}\right]
 ={Q(Q-1)^2\over4}
 \sim {q^{3/2}\over8\sqrt2},
\]

proving (20).

It remains to establish (19) while preserving every collision. Let `g` be primitive. Independently choose a uniformly random injection of the `2Q+L` source color-orbits into all generic four-orbits `{a,-a,a+t,t-a}` of `Z/qZ`, and choose one of the four orientations of each selected orbit uniformly and independently. Fix the exceptional orbits `{0,t}` and, if present, `{t/2,3t/2}`. Extend equivariantly and, if desired, arbitrarily to a bijection of the unused orbits. Replacing each `s_i` by its relabeled value preserves (22) and all equalities/inequalities among positions. Set `x_i=g^(relabeled s_i)`.

For any length-`N` interval `I`, let `b_a` count the positions of `I` coming from generic source color `a`, including its reflected copies. An interval and its reflected preimage meet at most `ceil(N/Q)+1` rows each, and a color appears once in any row. Hence

\[
 b_a\ll 1+N/Q,\quad \sum_a b_a\le N,\quad
 \sum_a b_a^2\ll N^{3/2},                               \tag{23}
\]

using `N<=q=O(Q^2)`. Filler colors have `b_a<=2`, and only `2Q` block colors can have `b_a>2`. Consequently

\[
 \int_0^\infty\sqrt{\#\{a:b_a>u\}}\,du
 \ll \sqrt N+(1+N/Q)\sqrt{\min(N,2Q)}
 \ll N^{3/4}.                                             \tag{24}
\]

Fix a nonprincipal `chi`, an interval, and deterministic weights of modulus at most 1. Conditional on the selected destination orbits, the contribution from each source orbit is independent and bounded by `b_a`. If `chi` is odd, its orientation average is zero. If `chi` is even, it is `c_a X_{\pi(a)}`, where `|c_a|<=b_a` and `X_r=Re chi(g^r)` for a representative `r` of a generic destination orbit. Since `sum_G chi=0`, the mean of the finite population `{X_r}` is `O(1/p)`.

Hoeffding's independent-variable inequality and (23) bound the orientation fluctuation by `O(N^(3/4) sqrt(log p))`, except with probability `p^(-A)` for any prescribed fixed `A`, after adjusting the constant. For the even mean, use sampling without replacement: every fixed subset `J` of source colors obeys

\[
 \left|\sum_{a\in J}(X_{\pi(a)}-\overline X)\right|
 \ll_A\sqrt{|J|\log p}
\]

with the same failure probability. Decompose the real and imaginary parts of the complex coefficients `c_a` into positive and negative level sets, integrate this inequality, and use (24). Only polynomially many distinct level sets occur for a polynomial-size prescribed weight family, all characters, and all intervals. A union bound therefore gives one relabeling for which (19) holds simultaneously; the population-mean term is `O(N/p)=O(1)`. Polynomial additive phases of any fixed degree form such a family. □

This model fails a genuine factorial feature: row 0 and row 2 traverse the same cyclic list of colors, so they share many directed adjacent color edges. The adjacent multipliers repeat, whereas the actual multipliers are exactly `1,2,...,q` and form a permutation. It also does not satisfy the factorial/gamma recurrence. Thus (19)--(20) rule out only an argument using the listed properties; they are not an impossibility theorem for all richer special-function or spectral methods.

## 7. Numerical checks and sources

Exact collision counting for the true factorial word gives:

| p | C2 | nonprincipal sum / q^2 | total sum / q^2 |
|---:|---:|---:|---:|
| 1,009 | 534 | 1.05952381 | 2.05952381 |
| 10,007 | 4,942 | 0.98780732 | 1.98780732 |
| 100,003 | 50,247 | 1.00491990 | 2.00491990 |
| 1,000,003 | 500,145 | 1.00028800 | 2.00028800 |

These are finite data, not an asymptotic proof. `python3 Submission/check_special_functions_l2.py` checks the Gauss/Mellin and even/odd identities, interpolation/recurrence and modular fiber inversion, the sine-window inequality, the two reflected permutation words, the actual `p=449` example, (13) for 314 primes below 10000, and multiple instances of the high-energy countermodel. At `p=59,103` it additionally exhausts all nonprincipal characters, all linear additive twists, and all intervals for the chosen random labels. Independent tests checked the countermodel and every gap for 197 eligible primes below 1500 with two seeds each, the sine-window bound for 9445 prime/window pairs, the marked trace as a matrix for `p=3,5,7,11`, and the matrix gauge for `p=5,13,17,29,37,41`. The probabilistic existence statement is proved above, not inferred from these examples.

Local sources checked:

* M. Garaev, F. Luca, I. Shparlinski, [Character Sums and Congruences with n!](https://arxiv.org/abs/math/0403422), Theorems on individual character sums and `O(p N^(3/2))` character-family moments.
* R. Barman and N. Saikia, [p-adic Gamma function and traces of Frobenius of elliptic curves](https://arxiv.org/abs/1304.3321), §2 for Morita gamma and the Gross--Koblitz normalization.
* O. Klurman and M. Munsch, [Distribution of factorials modulo p](https://arxiv.org/abs/1505.01198), for gap polynomials and prime averaging.
* A. Grebennikov, A. Sagdeev, A. Semchankau, A. Vasilevskii, [On the sequence n! mod p](https://arxiv.org/abs/2204.01153), for the factorial-image problem and known lower bounds.
* C. Cobeli and A. Zaharescu, [Factorials mod p and the average of modular mappings](https://arxiv.org/abs/2011.07582), explicitly distinguishing the factorial Poisson conjecture from averaged random-map theorems.
