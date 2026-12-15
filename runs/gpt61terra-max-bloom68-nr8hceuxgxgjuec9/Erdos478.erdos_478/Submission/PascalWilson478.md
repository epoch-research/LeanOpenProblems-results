# Wilson, Pascal rows, and the singleton obstruction in Erdős 478

## Scope and principal results

Erdős 478 asks for `|{n! mod p:1<=n<p}|/p -> 1-1/e` for **all** primes. No proof or disproof of that assertion, or of factorial Poisson occupancy, is obtained here. The following are unconditional, with constants uniform in the odd prime `p`; fixed-slope constants may depend on the strides:

* the exact Pascal reformulation includes a diagonal of `p` entries and a boundary equal to the multiplicity of the residue `1` (Section 1);
* the target counts in even long rows have an exact parity obstruction to a Poisson law, including for the actual varying factorial targets (Section 2);
* every Pascal ray with fixed nonnegative strides in the two factorial indices has `O(p^(2/3))` selected hits, uniformly in the intercept and in every nonzero solution of the factorial-target recurrence. In particular, a central band of half-width `A` has `O((A+1)p^(2/3))` hits (Section 2a);
* for each fixed `H`, positive-density sets of primes make the actual target hit every possible root in each of the long rows corresponding to gaps `2,...,H`; consequently an unqualified uniform `H+o(H)` estimate for their integrated singleton count is false (Section 3);
* an independently derived restricted-gap theorem gives `O(p^(7/5))` hits in the `p^(3/4)` longest rows, even when each row target is chosen adversarially (Section 3a). It does not improve the full-triangle exponent;
* there is a genuine, non-circular power-saving bound for the **target-normalized triangle tested against any one nonprincipal multiplicative character**, and hence for cosets of subgroups of small index (Section 5). Its error is far too large for an individual residue, including `1`;
* an exact Fourier/energy identity pinpoints the missing `o(p^2)` character aggregate. The elementary singleton bound remains `O(p^(3/2))`, not the `p/2+o(p)` that a Poisson pair moment would predict (Sections 4 and 6).

The diagonal and character estimates are derived below; no literature-wide novelty claim is made. The restricted-gap theorem is credited to the separate local investigation cited in Section 3a. The endpoint issue matters: the entire row `k=p-1` is the zero gap, not an `O(1)` correction. `Submission/Spec.lean` was not modified.

## 1. Exact signed triangle and endpoints

Let `p` be an odd prime, `q=p-1`, and `f_n=n! mod p` for `0<=n<=q`. Set

\[
 \beta_{k,x}=(-1)^x\binom{k}{x},\qquad
 t_k=(-1)^{k+1}f_k,\qquad
 N_k(a)=\#\{0\le x\le k:\beta_{k,x}=a\},\quad a\ne0.
\]

All displayed field equations are modulo `p`, but counts are ordinary integers. Wilson's formula `f_{q-v} f_v=(-1)^(v+1)` gives, with `h=q-k`,

\[
 \boxed{\frac{\beta_{k,x}}{t_k}=\frac{f_{x+h}}{f_x}},
 \qquad 0\le x\le k\le q.                                  \tag{1}
\]

Equivalently, `f_(x+h)=f_x` iff `binom(k,x)=(-1)^(x+k+1) k!`. The sign `(-1)^x` is essential: an unsigned row multiplicity, without separation by the parity of `x`, is not the required target count. Pascal and the target satisfy

\[
 \beta_{k+1,x}=\beta_{k,x}-\beta_{k,x-1},\quad
 t_{k+1}=-(k+1)t_k,\quad t_0=-1,                            \tag{2}
\]

with the usual zero convention for out-of-range subscripts. The two recurrences together determine the complete problem; stating them alone does not estimate the target hits.

Write

\[
 C_2=\#\{1\le x<y\le q:f_x=f_y\},\qquad
 r_1=\#\{1\le y\le q:f_y=1\}.
\]

The bijection `(k,x) -> (x,x+q-k)` for `k<q` gives the **exact** identities

\[
 \boxed{\sum_{k=0}^{q-1}N_k(t_k)=C_2+r_1,\qquad
        \sum_{k=0}^{q}N_k(t_k)=p+C_2+r_1.}                 \tag{3}
\]

Indeed `x=0` contributes `r_1`, and every one of the `q+1=p` entries in row `k=q` is a zero-gap diagonal hit. Thus the question's `O(1)` endpoint description is not correct without explicitly removing these sets. We do not assert that `r_1` is unbounded; the known elementary uniform bound `r_1 << p^(2/3)` is nevertheless only `o(p)`, not an established `O(1)` correction.

For the fibre estimate, if `R` indices in `[0,q]` have one common factorial value, count consecutive gaps. At most `q/(K+1)` gaps exceed `K`, and at most `d` consecutive gaps have any given length `d<=K`, because `prod_(j=1)^d(X+j)-1` has degree `d`. Hence

\[
 R\le1+\frac q{K+1}+\frac{K(K+1)}2\ll p^{2/3}.          \tag{4}
\]

## 2. Exact row-parity obstruction

For even `k`, `beta_(k,k-x)=beta_(k,x)`. Every occurrence of a target is paired except possibly the center `x=k/2`. For `k=2m<q`, that center hits the *actual target* precisely when

\[
 (m!)^2=(-1)^{m+1}.                                         \tag{5}
\]

More generally, for the target `c t_k` the center hits precisely when `(m!)^2=(-1)^(m+1)/c`. For each fixed nonzero `c`, this restricts `m!` to at most four field values. Applying (4) to those fibres yields the simultaneous uniform bound

\[
 \boxed{\sup_{c\ne0}\#\{0\le k<q:k\text{ even},\ N_k(c t_k)\text{ odd}\}
        \ll p^{2/3}.}                                       \tag{6}
\]

Thus, on any interval containing `asymp p` even rows, the fraction with an odd number of actual target hits is `O(p^(-1/3))`; the same holds uniformly for every scalar `c`. It is **not** a Poisson law with parameter bounded below: `P(Poisson(lambda) odd)=(1-e^(-2lambda))/2` is then bounded away from zero. In particular, the naive independent-entry row model with parameter `lambda_k=(k+1)/q` fails even when the actual targets are used.

There is an even more elementary average-target obstruction. For a fixed even `k<q`, all row multiplicities are even except possibly the one central target. For a uniformly sampled `a in F_p^*`, the chance that `N_k(a)` is odd is at most `1/q`, whereas the mean is `(k+1)/q`. Therefore `N_k(a)` cannot approach a Poisson law with parameter bounded away from zero, in particular not the Poisson law with parameter `(k+1)/q` when `k/q` stays bounded away from zero. At most `k/2+1<=q/2` values are present. For every even `2<=k<q`, `a=1` occurs at both endpoints, while at least `q/2` nonzero targets are absent. Choosing `1` versus an absent target in each such row changes the integrated count by at least `q-2` without changing a single Pascal entry or any row-character statistic. These two arbitrarily chosen target sequences need not satisfy (2); the example only shows why target-independent row information is insufficient. The scalar family in Section 4 does preserve (2).

This parity obstruction is about **row target counts**, not the factorial residue-occupancy marginals. It is not a disproof of Erdős 478 or of a Poisson(1) marginal law for `#{n:n!=a}`.

### 2a. A target-recurrence estimate on Pascal rays and central bands

The following estimate is uniform for the *specified singleton*, not an average over row targets. Let nonnegative integer strides `r,s`, not both zero, and integers `u_0,v_0` be given. On a nonempty consecutive integer interval `I` of length `L`, suppose

\[
 u_m=u_0+rm\ge0,\quad v_m=v_0+sm\ge0,\quad
 k_m=u_m+v_m<q.                                               \tag{6a}
\]

Then, for `p>max(r,s)`, every `c in F_p^*` and every positive integer `K` satisfy

\[
 \boxed{\quad
 \#\{m\in I:\beta_{k_m,u_m}=c\,t_{k_m}\}
 \le1+\frac{L-1}{K+1}+\frac{(r+s)K(K+1)}2.\quad}             \tag{6b}
\]

For each *fixed* `r,s`, this is `O_(r,s)(p^(2/3))`, uniformly in `p`, the intercepts, the interval, and `c`. The fixed-slope constant may depend on `r,s`; (6b) states the dependence explicitly. This applies to **every nonzero target sequence satisfying (2)**, since its unique solution is `c t_k` for some `c`.

**Proof.** Set `G_m=(-1)^(v_m+1) f_(u_m) f_(v_m)`. By Wilson and (1),

\[
 \frac{\beta_{k_m,u_m}}{t_{k_m}}=G_m^{-1},\qquad
 \frac{G_{m+1}}{G_m}=(-1)^s
 \prod_{j=1}^r(u_m+j)\prod_{j=1}^s(v_m+j).                 \tag{6c}
\]

The multiplier is a polynomial of degree `r+s` with nonzero leading coefficient, because `p>max(r,s)`. If two `G` values at distance `d` are equal, their starting parameter is a root of a nonzero polynomial of degree `(r+s)d`, obtained by multiplying the `d` consecutive multipliers and subtracting 1. The valid `m` occupy fewer than `p` residues, since `k_m` increases by `r+s>=1`. Among consecutive equal-target parameters, at most `(L-1)/(K+1)` gaps exceed `K`, and at most `(r+s)d` have each length `d<=K`. Summing proves (6b). No equidistribution or factorial collision asymptotic is assumed. □

A concrete consequence holds across **all rows**, not just a fixed gap. For `A>=0` define

\[
 B_A(c)=\#\{(k,x):0\le k<q,\ 0\le x\le k,\
 |2x-k|\le2A+1,\ \beta_{k,x}=c\,t_k\}.
\]

Write `k=2m+eta` with `eta in {0,1}` and `M=(p-3)/2`. The band consists of the positions `x=m-a` and `x=m+eta+a`, `0<=a<=A`, when valid. Each is a ray with `r=s=1`. Therefore, uniformly in all nonzero `c`,

\[
 \boxed{\quad B_A(c)\le4(A+1)\left(1+\frac{M}{K+1}+K(K+1)\right)
       \ll(A+1)p^{2/3}.\quad}                                 \tag{6d}
\]

Take `K=floor(p^(1/3))`. In particular, for `A=o(p^(1/3))` this band has `o(p)` hits for the **actual** targets, and simultaneously for every scalar multiple of them. The conclusion is not true for independent rowwise targets: taking `tau_k=beta_(k,floor(k/2))` makes all `q` rows hit the central band, but already `tau_0=tau_1=1` violates `tau_1=-tau_0` for odd `p`. Thus (6d) uses the target recurrence rather than row-character averages. It controls only a thin part of the triangle and does not imply `C_2=O(p)`.

## 3. Near-bottom rows: exact singleton fluctuations and splitting

For `1<=h<=q`, put `k=q-h`. The signed negative-binomial identity and Wilson give

\[
 \beta_{q-h,x}=\binom{x+h}{h},\quad t_{q-h}=\frac1{h!},\quad
 N_{q-h}(t_{q-h})=
 \#\{0\le x\le q-h:\prod_{j=1}^h(x+j)=1\}.              \tag{7}
\]

There is an elementary `p`-uniform multiplicity bound for **every** nonzero target in a row. Put `P_h(X)=prod_(j=1)^h(X+j)`. If `k=q-h<q` and `K>=1`, then

\[
 N_k(a)\le \min\!\left(h,\ 1+\frac{k}{K+1}+\frac{K(K-1)}2\right).
                                                                  \tag{7a}
\]

Choosing `K` of order `(k+1)^(1/3)` gives `N_k(a) << min{h,(k+1)^(2/3)}`, with an absolute constant. The first bound is the degree of `P_h(X)-h!a`. To prove the second, if two target entries are distance `d` apart, the product identity gives `P_d(x+h)=P_d(x)`. The difference has degree `d-1` and nonzero leading coefficient `dh`, so there are at most `d-1` starts at that distance. Count consecutive hits with gaps at most `K` and larger than `K`, as in (4). In particular adjacent signed entries in every row `k<q` are distinct. The `O(p^(2/3))` long-row bound remains much larger than the row-average singleton count of order one, so it is not equidistribution.

For `h=2`, the root polynomial is `X^2+3X+1`, and for every prime `p>5`,

\[
 \boxed{N_{q-2}(t_{q-2})=1+\left(\frac5p\right).}         \tag{8}
\]

Both roots, if present, have valid nonzero starting indices. By quadratic reciprocity the count is `2` for `p=+-1 mod 5` and `0` for `p=+-2 mod 5`; both cases occur for infinitely many primes. In particular, even a long row with `k/p -> 1` does **not** have its selected singleton count equal to its average `(k+1)/q=1+o(1)` with an `o(1)` error uniformly in `p`.

The phenomenon extends to every fixed gap. Set `F_h(X)=prod_(j=1)^h(X+j)-1`. Its irreducibility and prime-averaged roots are already used by Klurman--Munsch (Section 7); here is the short irreducibility proof. In any monic integer factorization `F_h=GH` with positive-degree factors, `G(-j)H(-j)=-1`, so `G(-j)+H(-j)=0` for `h` distinct values while `G+H` is a nonzero polynomial of degree at most `h-1`. It is also separable in characteristic zero.

For fixed `h>=2`, the Galois group acts transitively on the roots. Burnside's lemma gives average fixed-point count `1`; since the identity fixes `h` roots, there is also a derangement. Chebotarev therefore gives positive-density prime sets with respectively `h` and `0` roots of `F_h mod p`. For all sufficiently large such `p`, all roots have representatives in `[0,q-h]` because the product vanishes outside this interval, and `x=0` is not a root since `p>h!-1`. The prime average of the exact singleton count in (7) tends to `1` for each fixed `h`, but the count is not pointwise close to `1`; the Chebotarev error is allowed to depend on `h` and cannot be summed over growing `h` without new uniform estimates.

More strongly, for every fixed `H` the primes splitting the compositum of the splitting fields of `F_2,...,F_H` have positive density. Excluding finitely many primes and taking `p>H!`, all `h` roots occur in the proper range and avoid `x=0`. Thus on those primes,

\[
 \boxed{\sum_{h=2}^{H}N_{q-h}(t_{q-h})
       =\sum_{h=2}^{H}h=\frac{H(H+1)}2-1.}                \tag{9}
\]

Choosing one arbitrarily large such prime for each `H` yields a sequence `H=H(p)->infinity` with, for example, `H=o(p^epsilon)` for every fixed `epsilon>0`, on which (9) holds. The sum of the row-averaged targets over this same tail is only `H-1+o(H)`. The elementary bound `N_(q-h)(t_(q-h))<=h` is therefore simultaneously sharp for every `2<=h<=H` on these primes. This is an explicit obstruction using the **actual factorial targets and their exact recurrence**, not merely artificial target choices. It does not rule out a new estimate when `H` lies in a prescribed polynomial range such as `p^delta`.

### 3a. An all-target integrated bound for the longest rows

A separate local investigation, [`GlobalCollisionInvestigation478.md`](GlobalCollisionInvestigation478.md), proves a restricted-gap estimate using three-root incidences. In the present notation it yields, for any nonempty set `D` of gaps in `{1,...,q}`,

\[
 \boxed{\quad
 \sum_{h\in D}\max_{a\ne0}N_{q-h}(a)
 \le(2+2^{1/3})\left(|D|+
      \left[\sum_{h\in D}(p-h)\right]^{4/5}\right).\quad}   \tag{9a}
\]

This is genuinely uniform over *independently selected nonzero singleton targets* in the indicated rows, and is not an average-target assertion. For example, with `H=floor(p^(3/4))`,

\[
 \sum_{h=1}^{H}N_{q-h}(t_{q-h})
 \le\sum_{h=1}^{H}\max_{a\ne0}N_{q-h}(a)
 \ll p^{7/5}.                                                \tag{9b}
\]

Here the simple degree bound gives `O(H^2)=O(p^(3/2))`, while summing the elementary `O(p^(2/3))` individual-row bound gives only `O(p^(17/12))`. Nevertheless the sum of row-average predictions is only `asymp H`; (9b) is not an asymptotic. Applying (9a) to all rows gives `O(p^(8/5))`, weaker than the full singleton bound `O(p^(3/2))` in Section 6.

For completeness, the mechanism of (9a) is as follows. Put `P_h(X)=prod_(j=1)^h(X+j)`. Every root of `P_h=a!=0` has a representative in `[0,p-h-1]`, and `N_(q-h)(a)=#{x:P_h(x)=h!a}`. Across *all* gaps and nonzero targets, the number of triples of equal-target roots with span at most `W<p` is at most `binom(W,4)/2`. Indeed, a triple with consecutive spacings `d,e` injects into an unordered off-diagonal solution of

\[
 P_d(X)=P_d(Y),\qquad P_e(X+d)=P_e(Y+d).
\]

After removing the diagonal, the two curves have degrees `d-1,e-1`; their common points at infinity are smooth with different tangents because `d+e<p`. Bézout gives at most `(d-1)(e-1)/2` unordered affine solutions. Summing over `d+e<=W` gives the triple bound. The cited note supplies the complete intersection argument.

For chosen row targets, partition the `N=sum_(h in D)(p-h)` admissible positions into at most `B<=N/W+|D|` boxes of length `W`. If `u_i` roots fall in box `i`, the triple bound gives `sum_i binom(u_i,3)<=binom(W-1,4)/2`. Hölder, using `binom(u,3)>=(u-2)_+^3/6`, yields `sum_i u_i<=2B+(3B^2 binom(W-1,4))^(1/3)`. Taking `W=ceil(N^(1/5))<p` and simplifying gives (9a). The implicit geometry does not supply a near-linear estimate at the actual singleton target.

## 4. Scaling the target while preserving its recurrence

For `c in F_p^*` define

\[
 D(c)=\sum_{k=0}^{q-1} N_k(c t_k)
     =\#\{0\le x<y\le q:f_y=c f_x\}.                     \tag{10}
\]

Every target sequence `c t_k` satisfies the same recurrence (2). Exactly

\[
 \sum_{c\ne0}D(c)=\binom p2=\frac{pq}{2},\qquad
 \frac1q\sum_{c\ne0}D(c)=\frac p2,\qquad D(1)=C_2+r_1.    \tag{11}
\]

The average holds even with the full target recurrence built in; it gives no information by itself about the particular scalar `c=1`. An individual-character or coarse-coset estimate is possible, as follows, but it does not fix that problem.

## 5. A non-circular uniform character and coset estimate

**Proposition.** For all odd primes `p` and all nonprincipal multiplicative characters `chi mod p`,

\[
 \boxed{\left|\sum_{k=0}^{q-1}\sum_{x=0}^{k}
  \chi(\beta_{k,x}/t_k)\right|
  =\left|\sum_{0\le x<y\le q}\chi(f_y/f_x)\right|
  \ll p^{7/4}\log(2p).}                                    \tag{12}
\]

The constant is absolute and the bound is simultaneous in all nonprincipal characters. Consequently, if `H<=F_p^*` has index `d`, then uniformly over its cosets `cH`,

\[
 \boxed{\sum_{a\in cH}D(a)=\frac{pq}{2d}
       +O(p^{7/4}\log(2p)).}                                \tag{13}
\]

In particular there is relative equidistribution of target-normalized entries in every coset whenever `d=o(p^(1/4)/log p)`. Formula (13) is about genuine row targets `t_k` and their scalar cosets, not arbitrary-row averages. At singleton scale `d=q`, however, its error is `O(p^(7/4) log p)` while the main term is only `p/2`: it is useless there. It does not improve the `O(p^(3/2))` singleton bound in Section 6.

**Proof of (12).** Write `e(z)=exp(2 pi i z)` and

\[
 U_\chi(\theta)=\sum_{n=0}^{p-1}\chi(f_n)e(\theta n).
\]

We first prove the uniform-in-real-`theta` bound

\[
 \sup_{\theta\in\mathbb R}|U_\chi(\theta)|\ll p^{7/8}.   \tag{14}
\]

Take `1<=K<p` and `P_j(X)=prod_(r=1)^j(X+r)`. With

\[
 W=\sum_{n=0}^{p-K}\chi(f_n)e(\theta n)
       \sum_{j=0}^{K-1}\chi(P_j(n))e(\theta j),
\]

shifting the complete `p`-term sum shows `W=K U_chi(theta)+O(K^2)`. Cauchy gives

\[
 |W|^2\le p\sum_{n=0}^{p-K}
      \left|\sum_{j=0}^{K-1}\chi(P_j(n))e(\theta j)\right|^2.
\]

For `i<j`, the product of characters inside the last sum equals `bar chi(P_(j-i)(n+i))` on the nonzero summation interval. The complete sum over `F_p` has absolute value at most `(j-i-1)sqrt(p)` by the Weil bound: the consecutive linear factors are distinct, so this polynomial is not an order-`chi` power. Removing the at most `K-1` omitted field points costs `O(K)`. Consequently

\[
 |U_\chi(\theta)|^2\ll p^2/K+p^{3/2}K+pK+K^2.
\]

Choose `K=floor(p^(1/4))` to obtain (14). The real phase only introduces the constant `e(theta(i-j))` after differencing, so no unproved completion or fixed-character assumption is used.

Now zero-pad `u_n=chi(f_n)` to length `L=2p`, and let `K_+(d)` be the indicator of `1<=d<=p-1` in `Z/LZ`, with `hat K_+(r)=sum_(d=1)^(p-1)e(-rd/L)`. Because no wraparound is possible for pairs `0<=x,y<=p-1`,

\[
 \sum_{x<y}\overline{u_x}u_y
  =\frac1L\sum_{r=0}^{L-1}\widehat K_+(r)
     \left|\sum_{n=0}^{p-1}u_n e(rn/L)\right|^2.
\]

The geometric-series estimate gives `sum_r |hat K_+(r)| << L log L`. Inserting (14) proves (12). Finally, average (12) over the `d` characters trivial on `H` to get (13), with the principal term `pq/(2d)`. □

## 6. What the rich generating function does and does not supply

The familiar signed bivariate Pascal polynomial is

\[
 \sum_{k=0}^{q-1}\sum_{x=0}^{k}\beta_{k,x}u^x v^{k-x}
 =\sum_{k=0}^{q-1}(v-u)^k
 =\frac{1-(v-u)^q}{1-v+u}                                  \tag{15}
\]

in `F_p[u,v]`. This is an identity about **field-valued linear combinations of coefficients**. Coefficient equality to a target is nonlinear: replacing a coefficient by a zero-indicator is not a ring homomorphism. The finite-field identity `1_{z=0}=1-z^(p-1)` permits a formal count, but summing it in `F_p` recovers an integer count only modulo `p`; moreover its degree grows with `p` and it needs all those moments. This is not an asymptotic for the integer count.

One exact character-resolved generating function makes the obstruction transparent. Put `epsilon=chi(-1)` and

\[
 F_\chi(z)=\sum_{n=0}^{q}\overline{\chi(f_n)}z^n.
\]

Then

\[
 S_\chi:=\sum_{k<q}\sum_{x\le k}\chi(\beta_{k,x}/t_k)
 =\epsilon\,[z^{q-1}]\frac{F_\chi(z)F_\chi(\epsilon z)}{1-z}.
                                                                  \tag{16}
\]

For odd `chi`, `F_chi(z)F_chi(-z)` is even, explaining cancellation of the odd rows. This formula is useful for the non-circular bound (12), but evaluating its full character sum at the identity collapses to the original factorial energy. Specifically, with `T_chi=sum_(n=0)^q chi(f_n)`,

\[
 2\operatorname{Re}S_\chi=|T_\chi|^2-p,\quad
 D(1)-\frac p2=\frac1{2q}\sum_{\chi\ne\chi_0}(|T_\chi|^2-p).\tag{17}
\]

Equivalently, `sum_chi |T_chi|^2=q(p+2D(1))`. Thus the `p/2+o(p)` pair prediction is equivalent, exactly, to the target-sensitive aggregate

\[
 \sum_{\chi\ne\chi_0}(|T_\chi|^2-p)=o(p^2).                \tag{18}
\]

A saving for each fixed character is not (18); there are `q-1` nonprincipal characters. By (3)-(4), (18) would give `C_2=p/2+o(p)`, but that second moment alone would still not determine the image density. For `q` divisible by 6, the abstract occupancy profiles `2 on q/2 labels, 0 on q/2` and `3 on q/6, 1 on q/2, 0 on q/3` both have `q` inputs and `C_2=q/2`, but supports `q/2` and `2q/3`. They are logical countermodels, not claimed factorial models. All fixed factorial occupancy moments, with Bonferroni inequalities, would suffice for the Erdős density limit.

For reference, the actual integrated singleton count does have the following elementary all-prime bound. Let `c_d^*` count equal-factorial pairs at gap `d` among `0,...,q`; then `c_d^*<=d`. Sliding windows of length `K` with zero padding, followed by Cauchy, give

\[
 p+2D(1)\le\frac{p+K-1}{K^2}
  \left(pK+2\sum_{d=1}^{K-1}(K-d)c_d^*\right)
 \le\frac{p+K-1}{K^2}\left(pK+\frac{K^3-K}{3}\right).
\]

Taking `K` nearest `sqrt(3p)` yields

\[
 D(1)\le\frac1{\sqrt3}p^{3/2}+O(p),\quad C_2\ll p^{3/2}.\tag{19}
\]

This is a non-circular singleton estimate but not a linear bound; no improvement of the known `p^(3/2)` exponent is claimed.

## 7. Literature checked and limits of the search

Internet DNS was unavailable. The search used the local arXiv source/metadata corpus; it is not a claim of a comprehensive current literature search. The following statements were checked against the linked sources.

* Hexel--Sachs (1978) and Garfield--Wilf (1992): exact residue-count formulas/generating polynomials for a row. See Rowland, [*Two binomial coefficient conjectures*](https://arxiv.org/abs/1102.1464), Section 2, and Meštrović, [*Lucas' theorem: its generalizations, extensions and applications*](https://arxiv.org/abs/1409.3820), Section 6. Garfield--Wilf factors the row enumerator by base-`p` digits. Here `k<p` has one digit, so that factorization is the identity `R_k=R_k`, not a `p`-uniform estimate. It also concerns unsigned residue counts, whereas (1) needs a signed or parity-refined row.
* Mattarei, [*Modular periodicity of binomial coefficients*](https://arxiv.org/abs/math/0510100) and [*Linear recurrence relations for binomial coefficients modulo a prime*](https://arxiv.org/abs/math/0511417), prove nonperiodicity/nonexistence of certain short constant-coefficient recurrences; e.g. the latter excludes recurrence order `r` when `2r<=k<p-r`. This does not bound visits to a particular residue, nor the triangular count with `t_k`.
* Garaev--Luca--Shparlinski, [*Character Sums and Congruences with n!*](https://arxiv.org/abs/math/0403422), give factorial character and collision-moment bounds including the `O(p^(3/2))` pair scale and a `O(p^(2/3))` singleton fibre bound. Their [*Exponential Sums and Congruences with Factorials*](https://arxiv.org/abs/math/0403424) proves distribution of products in a discrepancy sense. For the full `p`-scale square, the displayed additive sum bound with parameters `k=l=2` is `O(p^(47/24))`; Fourier inversion using that bound alone gives an error of this size for a single product target, whose main term is only `asymp p`. It is therefore not a singleton asymptotic, and it is also not the parity-dependent triangular target in (7).
* Klurman--Munsch, [*Distribution of factorials modulo p*](https://arxiv.org/abs/1505.01198), use the irreducible polynomials `F_h(X)` (after the shift `X -> X+1`) and prime-ideal counts for their roots, and study factorial-square equations. Their prime-averaged root information is not a pointwise-in-`p` singleton estimate.
* Cobeli--Zaharescu, [*Factorials mod p and the average of modular mappings*](https://arxiv.org/abs/2011.07582), prove results for random mappings and state the factorial Poisson law as a conjecture. Grebennikov--Sagdeev--Semchankau--Vasilevskii, [*On the sequence n! mod p*](https://arxiv.org/abs/2204.01153), prove a sublinear `(sqrt(2)+o(1))sqrt(p)` lower bound on the factorial image; neither result proves 478.

## 8. Checks

`python3 Submission/check_pascal_wilson_478.py` checks, for 45 odd primes through 199, all signs, target recurrences, row symmetry, exact endpoint counts, the complete scalar-target histogram, the `h=2` Legendre-symbol count, and the finite bivariate generating identity. It checks the one-row multiplicity bound, exhausts every central-band offset and scalar target, checks the ray multiplier and fibre bounds for several additional slopes, and tests (9a) on several gap families. It checks the complex-character coefficient/energy, zero-padded kernel, and coset Fourier identities for primes through 43, and verifies the fully split long-row example `p=449`, where the actual counts for `h=2,3,4` are `2,3,4`. `python3 Submission/check_global_collision_478.py` independently checks the finite all-target triple-incidence and Bézout-count predictions. Finite checks do not replace the proofs, Bézout, or Chebotarev/Weil.
