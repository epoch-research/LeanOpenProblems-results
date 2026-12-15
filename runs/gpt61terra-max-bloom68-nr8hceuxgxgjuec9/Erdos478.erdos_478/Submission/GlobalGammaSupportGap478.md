# Global factorial interpolation, support gcd, and a twist-averaged estimate

## Status

The requested all-prime limit is **not proved or disproved** here. In particular, neither the gcd identity nor the twist mean below estimates the support at the distinguished twist `a=1`. No fixed-positive-epsilon infinite family for the actual factorial word is obtained. The local 2022 preprint of Grebennikov–Sagdeev–Semchankau–Vasilevskii, `/corpus/src/2204.01153/2204.01153.tex` lines 44–71, explicitly states the target asymptotic as a conjecture; this is not a claim about all subsequent literature. `Submission/Spec.lean` was not modified.

Let `p` be an odd prime, `q=p-1`, and `f_n=n! (mod p)` for `0<=n<=q`. Put `A={f_1,...,f_q}`, `S=|A|`, and `r(a)=#{1<=n<=q:f_n=a}` for `a in F_p^*`.

## 1. Exact global interpolation and a full-support gcd

Let `P` be the unique polynomial of degree `<p` with `P(n)=f_n` on `F_p`, and let `K=sum_{n=0}^q f_n` in `F_p`. Lagrange interpolation gives `[X^q]P=-K`. Comparing field values and leading coefficients gives the exact ordinary polynomial identity

\[
 P(X+1)-(X+1)P(X)=1-(X+1)^q+K(X^p-X).                \tag{1}
\]

At `X!=-1` the left side vanishes, and at `X=-1` it equals `1`; its leading coefficient is `K`.

Define `S_j=sum_{n=1}^q f_n^j` in `F_p` for `0<=j<q` and

\[
 H(T)=\sum_{j=0}^{q-1} S_j T^{q-1-j}.
\]

For every `a!=0`, geometric orthogonality gives

\[
 H(a)=-a^{-1}r(a)\quad\text{in }\mathbb F_p.             \tag{2}
\]

Since `0<=r(a)<=q<p`, this vanishes **if and only if** the residue is missing. Thus

\[
 \boxed{\quad S=q-\deg\gcd(H(T),T^q-1).\quad}              \tag{3}
\]

This identity controls the entire support exactly, not just pair correlations. It does not estimate its gcd. The exact unresolved asymptotic for this approach is

\[
 \deg\gcd(H(T),T^{p-1}-1)=p/e+o(p)                         \tag{4}
\]

for all primes. An infinite subsequence on which this gcd degree is separated from `p/e` by a fixed positive multiple of `p` would instead disprove the desired limit. Neither is shown here.

There is a special-function formula for **all** coefficients of `H`. For each `1<=j<q`, set `theta=z d/dz` and `F_j(z)=sum_{n=0}^q f_n^j z^n`. Then

\[
 (1-z(\theta+1)^j)F_j=1,\quad
 [z(\theta+1)^j]^p=0,\quad S_j=F_j(1)-1.                    \tag{5}
\]

The first identity uses that the nominal `z^p` coefficient vanishes in characteristic `p`; the second uses `theta^p=theta` on `F_p(z)` and the Weyl commutation relation. The case `j=0` is separate: `S_0=q=-1`. Formula (5), although exact and factorial-specific, does not yield a root-count estimate for (3). In particular, the order `j` grows to `p-2`; fixed-order differential-equation or fixed-degree value-set theorems do not supply (4).

## 2. A uniform global twist mean (not the original support theorem)

For `u in F_p^*` let `f_u(n)=u^n f_n` and

\[
 C_2(u)=\sum_{a\in F_p^*}\binom{\#\{1\le n\le q:f_u(n)=a\}}2.
\]

For every divisor `s|q` and every `b in F_p^*`, write `Q=q/s` and `B=b(F_p^*)^s`. The following all-prime estimate has an absolute implied constant:

\[
 \boxed{\displaystyle
 \frac1{|B|}\sum_{u\in B} C_2(u)
 =\frac{q-1}{2}+O\!\left(s\,\tau(Q)\,p^{7/8}(\log(2p))^{1/4}\right).}
                                                                    \tag{6}
\]

It sharpens the exponent `9/10` in the locally documented `Submission/TwistedFactorialConcentration478.md` twist-mean bound (up to divisor/log factors); no literature-wide novelty is claimed. In particular the mean over all twists is `p/2+o(p)`, and the estimate is uniform over cosets when `s tau(Q) = o(p^(1/8)/(log p)^(1/4))`. This is still only a **twist average of a second moment**, not a support asymptotic or even an estimate for `C_2(1)`.

### Proof

For `d<q`, write `N=q-d`, `P_d(X)=prod_{i=1}^d(X+i)`, and let `c_d(u)` be the number of pairs at gap `d`. Then

\[
 c_d(u)=\sum_{n=1}^N \mathbf1_{u^dP_d(n)=1},\qquad C_2(u)=\sum_{d=1}^{q-1}c_d(u). \tag{7}
\]

All displayed `P_d(n)` are nonzero. The new input is a uniform cancellation bound, valid simultaneously for every nonprincipal multiplicative character `chi` and every `K<=d<=q-K`, where `2<=K<=q/2`:

\[
 \left|\sum_{n=1}^{q-d}\chi(P_d(n))\right|
 \ll K+\frac p{\sqrt K}+p^{3/4}\sqrt{K\log(2p)}.             \tag{8}
\]

For `0<=t<v<K` and `1<=n<=N-K`, the exact cancellation of interval products gives

\[
 \frac{P_d(n+v)}{P_d(n+t)}
 =\prod_{j=t+1}^v\frac{n+d+j}{n+j}.                          \tag{9}
\]

The numerator and denominator roots are pairwise disjoint in `F_p`: the difference `d` lies between `K` and `q-K`, while `v-t<K`. Hence the rational function in (9) has `2(v-t)` simple zeros and poles and is not an `ord(chi)`-th power. The mixed multiplicative/additive Weil bound, followed by standard completion of an interval, gives a uniform bound `O(K sqrt(p) log(2p))` for each off-diagonal correlation in `n`. A statement of this standard Weil-plus-completion input, including its uniformity in the character, is used in Garaev–Luca–Shparlinski, `/corpus/src/math_0403422/math0403422.tex` lines 381–409; here the rational function has the same relevant simple-zero/pole and conductor hypotheses.

Averaging shifts `0,...,K-1` changes the original sum by `O(K)`; Cauchy gives the square of the shifted sum at most

\[
 N\{KN+O(K^3\sqrt p\log(2p))\}.
\]

Division by `K` proves (8), including the case `N=K` by the trivial boundary estimate. Taking `K=floor(p^(1/4)/sqrt(log(2p)))`, for all sufficiently large `p`, bounds (8) by `O(p^(7/8)(log(2p))^(1/4))`.

Character orthogonality on the coset yields

\[
 \mathbb E_{u\in B}c_d(u)
 =\frac1q\sum_{\chi^{ds}=1}\chi(b)^d
       \sum_{n=1}^{q-d}\chi(P_d(n)).                        \tag{10}
\]

The principal characters give `(q-1)/2` after summing `d`. The number of summands in (10) is `gcd(ds,q)=s gcd(d,Q)`, and

\[
 \sum_{d=1}^{q-1}\gcd(ds,q)\le s q\tau(Q).                 \tag{11}
\]

For `K<=d<=q-K`, (8) and (11) give total error `O(s tau(Q) p^(7/8)(log(2p))^(1/4))`. For `d<K`, the trivial bound `N<=q` and `gcd(ds,q)<=sd` cost `O(sK^2)`. For `q-d<K`, put `h=q-d`; then `gcd(ds,q)=s gcd(h,Q)<=sh` and `N=h`, so the total cost is `O(sK^3/q)`. These boundary terms are absorbed by the stated error. This proves (6).

## 3. Why the new estimate does not answer Erdős 478

Even (6) for every small-index coset permits the single value `u=1` to be exceptional: the mean has no pointwise concentration, and at `u=1` a collision error of order `p` changes a full-field mean by only `O(1)`. Furthermore `C_2(1)=p/2+o(p)`, if established, would still not determine the support. For example, two abstract histograms with `q` total observations and `C_2=q/2` can have supports `q/2` (multiplicity two on half the labels) or `2q/3` (multiplicity three on `q/6` labels and multiplicity one on `q/2` labels). These are counterexamples to an inference, not factorial counterexamples. The unresolved support-gcd estimate (4) is the exact global gap.

## 4. Verification

`check_global_shift_478.py` checks 107,514 instances of (9), and 1,655 exact coset/counting identities underlying (10), over all odd primes below 80. `check_global_gcd_478.sage` checks (1)–(3) over all odd primes below 80 using independent polynomial interpolation and gcd arithmetic. These are finite correctness diagnostics, not evidence for the asymptotic statement. The analytic argument relies only on the explicitly stated Weil/interval-completion theorem above and elementary character orthogonality. The SHA-256 of unchanged `Spec.lean` is `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
