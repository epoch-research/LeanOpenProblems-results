# Erdős 478: a marked-target transfer test via powered curves

## 1. Outcome

The limit
\[
 \frac{|\{n!\bmod p:1\le n<p\}|}{p}\longrightarrow 1-e^{-1}
\]
is **not proved or disproved** here. Nor is `C_2(p)~p/2` proved. The results below are an unconditional double-average estimate and an actual-factorial obstruction to transferring it to the singleton target. They do not give an infinite counterexample to Erdős 478.

The main new route studied here is to twist the actual factorial word by `lambda^n`. For any set `D` of distinct odd prime gaps at most `D_max<p-2`, each coprime to `p-1`, its total gap-collision count has the exact mean and quantitative variance
\[
 \mathbb E_\lambda S(\lambda)=M-\frac1{p-1}\sum_{d\in D}d,\qquad
 \left|\operatorname{Var}_\lambda S(\lambda)-M\right|
 \le 20M^2\frac{D_{\max}^3}{\sqrt p},                    \tag{1.1}
\]
where `M=|D|` and `lambda` is uniform in `F_p^*`. In particular, for every fixed `0<epsilon<1/6`, taking the eligible primes in `[D_max/2,D_max]` with `D_max=floor(p^(1/6-epsilon))` gives
\[
 S(\lambda)=(1+o(1))M
 \quad\text{for all but }o(p)\text{ twists}.                \tag{1.2}
\]
The proof uses new powered curves `P_d(X)^e=P_e(Y)^d` and a normalization/genus calculation, in addition to the diagonal curve estimate of Grebennikov--Sagdeev--Semchankau--Vasilevskii (GSSV). The error, endpoint removals, and characteristic restrictions are all accounted for below.

Crucially, there is also an **infinite actual-factorial exceptional construction**. There are increasing sets of eligible odd prime gaps `D`, and arbitrarily large primes for each set, such that `D_max=p^{o(1)}`, the variance in (1.1) is at most `2M`, but
\[
 S(1)=S(-1)=\sum_{d\in D}d\ge M(M+2).                    \tag{1.3}
\]
Indeed, both `1` and `-1` belong to a set of at most `8/(M(M+1)^2)` of all twists, in relative size, whose `S` value is at least halfway between its mean and `S(1)`. This construction uses the genuine factorial recurrence and all finite multiplication identities. It proves that the displayed almost-all-twists conclusion cannot simply be specialized to `lambda=1`, even for an arbitrarily slowly growing set of prime degrees. The selected primes can be enormous relative to the degrees; (1.3) does **not** rule out marked uniformity in a fixed polynomial bulk range, and its contribution to `C_2` is `o(p)`.

I do not claim literature-wide novelty for these estimates. The literature check was confined to the local corpus and the existing workspace notes. No `Spec` file was edited.

## 2. Exact collision and support accounting

Let `p` be an odd prime, `q=p-1`, `G=F_p^*`, `f_n=n! mod p` for `0<=n<=q`, and
\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 c_d(\lambda)=\#\{1\le n\le q-d:\lambda^dP_d(n)=1\}.
\]
Here `1<=d<q`, `lambda in G`, and the factorials and equalities are in `F_p`. The original collision count is
\[
 C_2(p)=\sum_{a\in G}{r(a)\choose2}=\sum_{d=1}^{q-1}c_d(1),
 \quad r(a)=\#\{1\le n\le q:f_n=a\}.                       \tag{2.1}
\]
Each pair of equal factorials has a unique positive gap. For every `t in F_p`, define
\[
 \rho_d(t)=\#\{x\in F_p:P_d(x)=t\}.
\]
The zeros of `P_d` are the distinct elements `-1,...,-d`. Consequently every nonzero-value root has its least representative in `[0,q-d]`, and exactly
\[
 c_d(\lambda)=\rho_d(\lambda^{-d})
                 -{\bf1}_{\lambda^d d!=1}.                 \tag{2.2}
\]
The subtracted start `0` matters. In particular `c_d(1)<=d`.

The putative pair asymptotic is equivalent to controlling the **signed marked bulk discrepancy**
\[
 C_2(p)-\frac{q-1}{2}
 =\sum_{d=1}^{q-1}\left(c_d(1)-\frac{q-d}{q}\right)=o(p),  \tag{2.3}
\]
where the baseline is exactly the twist mean for an individual gap only when `gcd(d,q)=1`. It must not be assumed pointwise at `lambda=1`. Moreover, from `c_d(1)<=d`, all gaps `d<=H` contribute at most `H(H+1)/2`; hence `H=o(sqrt(p))` contributes only `o(p)`, regardless of any improvement in their distribution.

Even (2.3) would not by itself establish the support constant. For example, in two abstract occupancy profiles on `q` labels, with `6|q`, take respectively `q/2` labels of multiplicity 2, or `q/6` labels of multiplicity 3 and `q/2` labels of multiplicity 1. Both have total mass `q` and `C_2=q/2`, but supports `q/2` and `2q/3`. These are not factorial counterexamples. A sufficient, stronger route is `C_j/p -> 1/j!` for every fixed `j`, where `C_j=sum_a binom(r(a),j)`: the finite Bonferroni inequalities
\[
 \sum_{j=1}^{2L}(-1)^{j+1}C_j\le |\{f_n:1\le n\le q\}|
 \le\sum_{j=1}^{2L+1}(-1)^{j+1}C_j                         \tag{2.4}
\]
give the support limit on taking first `p -> infinity` and then `L -> infinity`. The support limit alone is not asserted to imply these moments.

## 3. What the cited curve estimates do and do not transfer

GSSV, *On the sequence n! mod p*, `/corpus/src/2204.01153/2204.01153.tex`, prove absolute irreducibility and point counts for `P_d(X)=P_e(Y)` when `d,e` are distinct odd primes, and for the divided difference when `d=e` is an odd prime. They use these to control images and pairwise intersections of images of arithmetic progressions, and deduce
\[
 |A_pA_p|\ge p-O\bigl(p^{13/14}(\log p)^{4/7}\bigr),\qquad
 A_p=\{1!,\ldots,(p-1)!\}\bmod p.
\]
This is a product-set result, not a pointwise count at the ratio target 1.

To make the averaging explicit, for complete-field counts and distinct odd primes `d,e<p-2`, their results give
\[
 \sum_{t\in F_p}\rho_d(t)\rho_e(t)
    =p+O(D^2\sqrt p),\quad
 \sum_{t\in F_p}\rho_d(t)^2
    =2p+O(D^2\sqrt p),                                     \tag{3.1}
\]
where `D=max(d,e)`. For the diagonal, the full curve is the union of `X=Y` and the irreducible divided-difference curve; their intersection has at most `d-1` points. The sums in (3.1) are over **all** targets, including 0.

Thus if `T(t)=sum_(d in D) rho_d(t)` for `M` such prime degrees at most `D_max`, then `sum_t T(t)=pM` and
\[
 \sum_{t\in F_p}(T(t)-M)^2
   =pM+O(M^2D_{\max}^2\sqrt p).                            \tag{3.2}
\]
For an absolute constant `C`, the direct pointwise consequence is only
\[
 |T(1)-M|\le\sqrt{pM+C M^2D_{\max}^2\sqrt p}.            \tag{3.3}
\]
The `sqrt(pM)` term alone is at least `M` for `M<=p`; this inequality cannot give an `o(M)` error at a particular value. A variance or an almost-all-target statement is not a singleton estimate.

There is a literal no-go for the GSSV image/intersection information alone. Put `Q_d(X)=P_d(X)+1`. For every set `I`,
\[
 Q_d(I)=P_d(I)+1,\quad
 Q_d(I)\cap Q_e(I)=(P_d(I)\cap P_e(I))+1,\quad
 Q_d(X)-Q_e(Y)=P_d(X)-P_e(Y).
\]
All the cited curve equations, image sizes, and pairwise intersection sizes are unchanged, whereas `Q_d(X)=1` has exactly `d` distinct field roots. This is **not** a factorial counterexample: `Q_d` does not obey the original multiplicative recurrence. It only proves that output-translation-invariant curve data cannot by themselves single out 1. Section 6 gives a separate obstruction using actual factorials and the exact recurrence.

## 4. Powered-curve lemma

The second moment for twists does not lead back to `P_d(X)=P_e(Y)`. For coprime `d,e`, it leads to
\[
 P_d(X)^e=P_e(Y)^d.                                        \tag{4.1}
\]
We record a uniform point bound with the singularities treated explicitly.

**Lemma.** Let `2<=d,e<p` and `gcd(d,e)=1`. Let `N_aff(d,e)` be the number of `(x,y) in F_p^2` satisfying (4.1). Then the curve is absolutely irreducible and
\[
 |N_{\rm aff}(d,e)-p|
 \le \{2+de(d+e-4)\}\sqrt p+de+(d-1)(e-1)+1.             \tag{4.2}
\]

*Proof.* Work first over an algebraic closure `k` of `F_p`. The plane projective curve
\[
 X_d:\quad \prod_{j=1}^d(X+jZ)=T^d
\]
is smooth of degree `d`: if `T!=0` the `T` derivative is nonzero; at `T=0` the roots of `P_d` are simple; at infinity `Z=0`, the equation forces `T!=0`. Its genus is `(d-1)(d-2)/2`. The equation `t^d-P_d(x)` is Eisenstein at the simple root `x=-1`, so `X_d` is geometrically irreducible and `k(X_d)/k(t)` has degree `d`. Similarly, `X_e` is smooth and has degree `e` over `k(t)`.

Since `gcd(d,e)=1`, the compositum of these two function fields has degree `de` over `k(t)`: its degree is a multiple of both `d,e` and at most their product. Thus the normalized fibre product is geometrically integral. For nonzero `P_d(x),P_e(y)`, integers `u,v` with `ud+ve=1` recover the unique parameter
\[
 t=P_d(x)^uP_e(y)^v,\qquad P_d(x)=t^d,\quad P_e(y)=t^e.
\]
The locus where both products vanish consists of only `de` points, so the plane curve has no additional component there. Its projective equation has `de` distinct smooth points at infinity, because its leading part is `X^(de)-Y^(de)` and `p` divides neither `d` nor `e`. In particular the equation is not a proper power. This proves absolute irreducibility.

Let `C` be the smooth projective normalization of (4.1). We next bound its genus. Both `t`-covers are tame: every ramification index is at most `d` or `e`, respectively, and both are `<p`. The total ramification of `X_e -> P^1_t` is
\[
 R_e=2g(X_e)-2+2e=e(e-1).                                  \tag{4.3}
\]
At a geometric point of the `t`-line, write the two local ramification indices as `a,b`. Normalizing `u^a=v^b` gives `gcd(a,b)` branches, each with ramification index `b/gcd(a,b)` over `X_d`; the total relative contribution is `b-gcd(a,b)<=b-1`. Summing over at most `d` points of `X_d` above each `t` gives `R(C/X_d)<=d R_e`. Riemann--Hurwitz therefore gives
\[
 2g(C)-2\le e\{d(d-3)\}+de(e-1)
             =de(d+e-4),                                    \tag{4.4}
\]
and hence `2g(C)<=2+de(d+e-4)`.

It remains to compare the affine plane curve with its normalization. At the `de` points with both products zero, the local equation is a unit change of `u^e=v^d`; coprimality gives one branch, so a rational point there has exactly one rational preimage. Away from these points, a singularity can occur only when `P_d'(x)=P_e'(y)=0`. If `a-1` and `b-1` are the respective derivative-root multiplicities, the first nonconstant local terms of `P_d^e` and `P_e^d` have orders `a,b`; their coefficients are nonzero since `a,b,d,e<p`. Extracting the corresponding formal roots of units changes the local equation to `u^a=v^b`. Thus the number of local branches is `gcd(a,b)` and
\[
 \gcd(a,b)-1\le(a-1)(b-1).
\]
The derivative degrees are `d-1,e-1` because `d,e<p`, so the sum of these excesses over all geometric affine singularities is at most `(d-1)(e-1)`. A rational plane point with one geometric preimage has a rational preimage; if it has `m>=2`, the difference between its contribution and that of its rational preimages is at most `m-1`. Finally there are at most `de` rational points at infinity. Hasse--Weil applied to `C`, followed by these two losses and `|p+1-p|=1`, proves (4.2). □

The genus and branch calculation is important: applying a generic total-degree `de` plane-curve estimate would have an error of order `d^2e^2 sqrt(p)`, rather than `de(d+e)sqrt(p)`. Neither estimate is being applied to an unspecified large-degree singular curve without accounting for normalization.

## 5. The double-average theorem

Let `D` be a nonempty set of `M` distinct odd primes `3<=d<=D_max<p-2`, each coprime to `q`. Define
\[
 S(\lambda)=\sum_{d\in D}c_d(\lambda),\qquad
 \mu=\sum_{d\in D}\frac{q-d}{q}
    =M-\frac1q\sum_{d\in D}d.                              \tag{5.1}
\]

**Theorem.** For every such `p,D`,
\[
 \mathbb E_{\lambda\in G}S(\lambda)=\mu,\qquad
 \bigl|\operatorname{Var}_{\lambda\in G}S(\lambda)-M\bigr|
 \le20M^2\frac{D_{\max}^3}{\sqrt p}.                       \tag{5.2}
\]
Consequently, for every `eta>0`,
\[
 \frac1q\#\{\lambda:|S(\lambda)-\mu|\ge\eta M\}
 \le\frac1{\eta^2 M}
       +\frac{20D_{\max}^3}{\eta^2\sqrt p}.               \tag{5.3}
\]

*Proof.* For each eligible `d` and each start `1<=x<=q-d`, `lambda^d=P_d(x)^(-1)` has exactly one solution in `G`. Therefore
\[
 \mathbb E_\lambda c_d(\lambda)=\frac{q-d}{q}=:\mu_d.       \tag{5.4}
\]

For distinct `d,e`, let `N_de` count pairs of **positive, nonwrapping** starts `x,y` satisfying (4.1). Since `gcd(d,e)=1`, the equations `lambda^d P_d(x)=lambda^e P_e(y)=1` have exactly one common solution `lambda` precisely when (4.1) holds. Thus
\[
 \sum_{\lambda\in G}c_d(\lambda)c_e(\lambda)=N_{de}.       \tag{5.5}
\]
No assumption of independent collisions is used. To obtain `N_de` from the complete affine count, remove `de` zero-product points. At `x=0`, the equation is `P_e(y)^d=(d!)^e`; since `gcd(d,q)=1`, its nonzero right side has a unique `d`th root in `G`, so there are at most `e` possible `y`. Similarly `y=0` costs at most `d` points. The remaining nonzero values automatically have representatives in the correct nonwrapping intervals. From (4.2),
\[
 |N_{de}-p|\le\{2+de(d+e-4)\}\sqrt p+3de+2
             \le4D_{\max}^3\sqrt p.                       \tag{5.6}
\]
The final inequality uses `D_max>=3` and `sqrt(p)>=1`.

On the diagonal, because `d` is invertible modulo `q`,
\[
 \sum_\lambda c_d(\lambda)^2
 =\#\{1\le x,y\le q-d:P_d(x)=P_d(y)\}=:N_{dd}.           \tag{5.7}
\]
GSSV's absolutely irreducible divided difference has `p+O(d^2 sqrt(p))` points; its intersection with `X=Y` has at most `d-1` points. The full equality curve is their union. Removing `d^2` zero-product points and at most `2d` points with a start at 0 gives explicitly
\[
 |N_{dd}-2p|\le d^2\sqrt p+d^2+4d\le4d^2\sqrt p.          \tag{5.8}
\]
The last inequality uses `d>=3`.

Since `q>=p/2`, (5.6) and (5.8) yield, for `d!=e`,
\[
 \begin{aligned}
 \left|\mathbb E(c_dc_e)-\mu_d\mu_e\right|
 &\le\frac{4D_{\max}^3\sqrt p}{q}
       +\frac{1+d+e}{q}
 \le\frac{10D_{\max}^3}{\sqrt p},\\
 \left|\operatorname{Var}(c_d)-1\right|
 &\le\frac{4d^2\sqrt p}{q}+\frac{2+2d}{q}
 \le\frac{10d^2}{\sqrt p}.
 \end{aligned}                                              \tag{5.9}
\]
Here we used `p/q-mu_d mu_e=(1+d+e)/q-de/q^2>=0` and `2p/q-mu_d^2-1=(2+2d)/q-d^2/q^2>=0`. Summing the diagonal and `M(M-1)` off-diagonal errors proves (5.2), with room in the constant 20. Chebyshev gives (5.3). □

For the concrete range in (1.2), put `D_max=floor(p^(1/6-epsilon))` and select primes in `[D_max/2,D_max]` that do not divide `q`. The prime number theorem gives `M~D_max/(2 log D_max)`: at most `log(q)/log(D_max/2)=O_epsilon(1)` of these primes divide `q`. Moreover `D_max^3/sqrt(p)=O(p^(-3epsilon))`, and `mu/M=1+O(D_max/p)`. Put `a_p=1/M+20D_max^3/sqrt(p)` and `eta=a_p^(1/4)` in (5.3): the exceptional fraction is at most `sqrt(a_p)`, and the relative error is at most `a_p^(1/4)+O(D_max/p)`. This proves (1.2). Even the elementary bound `sum_(d<=D_max)d=O(D_max^2)=o(p)` shows why this is not yet a linear-scale collision or support theorem.

The exact loss on selecting one twist is also visible directly. Since the squared deviation at `lambda=1` is one nonnegative summand in the variance,
\[
 |S(1)-\mu|\le\sqrt{qM+20qM^2D_{\max}^3/\sqrt p}.       \tag{5.10}
\]
Even with a zero error in the variance, the first term divided by `M` is `sqrt(q/M)`, not `o(1)` when `M<=q`. Equivalently, for `0<eta<=1`, the right-hand side of the count bound obtained from (5.3) is not less than one: its first summand after multiplying by `q` is `q/(eta^2 M)`. Section 6 shows that this is a real marked obstruction in the stated range, not just a loose use of Cauchy.

A separate earlier workspace result, proved in `Submission/TwistedFactorialConcentration478.md`, Section 3, controls the **full** twist mean:
\[
 \frac1q\sum_{\lambda\in G}C_2(\lambda)
 =\frac{q-1}{2}+O\!\left(\tau(q)^2p^{9/10}\right)
 =\frac{q-1}{2}+o(p),                                     \tag{5.11}
\]
where `C_2(lambda)=sum_d c_d(lambda)`. Consequently the full pair asymptotic would follow if the still-unproved signed difference
\[
 C_2(1)-\frac1q\sum_{\lambda\in G}C_2(\lambda)=o(p)       \tag{5.12}
\]
could be established. Equation (5.11) alone does not imply (5.12): even changing two out of `q` twist values by a fixed multiple of `p` changes their average by only `O(1)`. This observation is not a factorial counterexample; (5.11) is cited as prior work, not used to prove (5.2) or the construction below.

## 6. Actual primes where twist 1 is exceptionally large

We now prove (1.3) without relying on a synthetic model or on unproved independence of splitting fields. This also supplies a precise obstruction to the transfer step in Section 5.

First, for every `d>=1`, `F_d(X)=P_d(X)-1` is irreducible over `Q`. Otherwise Gauss's lemma gives a factorization into nonconstant monic integer polynomials `U,V`. At each of `-1,...,-d`, `UV=-1`, so `U+V=0`. But `U+V` is a nonzero polynomial of degree `<d`, a contradiction. Hence `F_d` is separable and its discriminant is nonzero.

Construct increasing odd primes `ell_1,ell_2,...` as follows. Set `ell_1=3`. Having chosen `ell_1,...,ell_(j-1)`, choose an arbitrarily large prime
\[
 \ell_j\equiv1\pmod{\prod_{i<j}\ell_i^2}
\]
that divides none of the finitely many discriminants of `F_(ell_i)`, `i<j`. Dirichlet's theorem supplies such a prime. For example, `ell_2=19` is permitted: `19=1 (mod 9)` and `disc(F_3)=-23`, since `F_3(X)=(X+2)^3-(X+2)-1`.

Let `r=ell_i` be earlier and put `ell_j=rk+1`; then `r|k`. In `F_r[X]`, writing `A=X^r-X`,
\[
 P_{\ell_j}=A^k(X+1),\quad P_{\ell_j}'=A^k.
\]
A root of `F_(ell_j)=A^k(X+1)-1` has `A!=0`, so `F_(ell_j)` is squarefree modulo `r`. Also
\[
 F_r\equiv X^r-X-1\pmod r,\qquad F_r'\equiv-1\pmod r.
\]
Thus, for every finite initial set, every `F_(ell_j)` is squarefree at **every** chosen prime `ell_i`: for later primes this was required in the induction; for earlier ones it follows from the displayed calculation. Their compositum `K` of splitting fields is consequently unramified at all the chosen primes.

Fix `M` and put `N=product_(i<=M) ell_i`, `D_max=ell_M`. The intersection `K intersect Q(zeta_N)` is unramified at primes dividing `N` because it is a subfield of `K`; it is unramified at every other finite prime because it is a subfield of the cyclotomic field. A nontrivial number field cannot be unramified at all finite primes, so the intersection is `Q`. Since both extensions are Galois, they are linearly disjoint. Chebotarev therefore supplies arbitrarily large primes satisfying simultaneously
\[
 p\text{ splits completely in }K,\qquad p\equiv2\pmod N.     \tag{6.1}
\]
Exclude the finitely many divisors of the polynomial discriminants. Make `p` additionally so large that
\[
 p>D_{\max}!+1,\qquad p>D_{\max}^{12},\qquad
 \sqrt p\ge20M D_{\max}^3.                                \tag{6.2}
\]
This is possible for each fixed `M`.

By (6.1), every selected degree is coprime to `q=p-1`. Each `F_d` splits into `d` distinct roots modulo `p`; the roots are nonzero-value roots of `P_d` and hence lie in `[0,q-d]`. The start `0` is not one of them because `d!` is an integer between 2 and `p-2`. Therefore
\[
 c_d(1)=d,\qquad B:=S(1)=\sum_{i=1}^M\ell_i.              \tag{6.3}
\]
For odd `d`, the exact reflection `P_d(q-d-x)=-P_d(x)` pairs the roots at targets `1` and `-1`. Since `d!` is neither `1` nor `-1` modulo `p`, also `c_d(-1)=d`, so `S(-1)=B`.

The `i`th distinct odd prime is at least `2i+1`; hence `B>=M(M+2)`. By (5.2) and (6.2), `Var S<=2M`, while `mu<=M`. Chebyshev with threshold `(B-mu)/2` gives
\[
 \frac1q\#\left\{\lambda:S(\lambda)\ge\frac{B+\mu}{2}\right\}
 \le\frac{8M}{(B-\mu)^2}
 \le\frac{8}{M(M+1)^2}.                                    \tag{6.4}
\]
Both `lambda=1` and `lambda=-1` belong to the exceptional set. Selecting one such `p` for each increasing `M` proves the infinite construction. More generally, for any function `H(p)->infinity`, the selected `p` can be made large enough that `D_max<=H(p)`: choose the finite degree set first, then choose its splitting prime. Because `p>D_max!`, Stirling's formula gives `D_max=p^{o(1)}`; because `p>D_max^12`, `B<=M D_max<=D_max^2=o(p)`. Thus the construction **does not** contradict either `C_2~p/2` or the support limit. It refutes the proposed marked transfer on the stated short, sparse degree sets.

## 7. Affine and multiplication symmetries: exact scope

The following elementary rigidity makes the affine-input proposal precise. If `2<=d<=p-2` and
\[
 P_d(uX+v)=cP_d(X),\qquad u,c\in G,\ v\in F_p,
\]
then the only possibilities are
\[
 (u,v,c)=(1,0,1)\quad\text{or}\quad(-1,-d-1,(-1)^d).      \tag{7.1}
\]
Indeed the affine map must stabilize the root interval. Translate it to `I={0,...,d-1}`. For integer `1<=t<=p-1`,
\[
 |I\cap(I+t)|=(d-t)_++(d-(p-t))_+.
\]
Its maximum `d-1` occurs only at `t=1,p-1`: for `2<=t<=p-2`, either one summand is at most `d-2`, or both sum to `2d-p<=d-2`. An affine stabilizer therefore has `u=+/-1`. A proper nonempty subset of the prime additive group has no nonzero translation stabilizer, so the shift is uniquely the identity shift or the displayed reflection. The leading coefficient then gives `c=u^d`. This classifies same-degree affine input maps preserving the polynomial up to a scalar; it does not classify nonlinear maps or transformations mixing degrees.

In particular,
\[
 P_d(aX+b)=a^d\prod_{j=1}^d\left(X+\frac{b+j}{a}\right).  \tag{7.2}
\]
The new factors have arithmetic-progression step `a^(-1)`; except in the stabilizer cases, they are not the same consecutive-factor polynomial. One cannot convert (7.2) into a typicality statement for the original marked fibre merely by renaming the input.

The finite factorial multiplication formula also holds for **every** twist. If `2<=k<p`, put
\[
 t_a=\lfloor ap/k\rfloor,\quad N=\lfloor p/k\rfloor,\quad
 w_\lambda(n)=\lambda^n n!,\quad C_k(\lambda)=\prod_{a=0}^{k-1}w_\lambda(t_a).
\]
For `0<=n<=N`,
\[
 \prod_{a=0}^{k-1}w_\lambda(t_a+n)
  =C_k(\lambda)\,k^{-kn}w_\lambda(kn).                    \tag{7.3}
\]
To verify it, the residues `r_a=ap-k t_a` permute `0,...,k-1`, and for each `j<=N`,
\[
 \prod_a(t_a+j)=k^{-k}\prod_{r=0}^{k-1}(kj-r)
              =k^{-k}\frac{(kj)!}{(k(j-1))!}.
\]
Multiplying over `j` proves (7.3). All indices are `<p`: `kN<=p-1` and `t_(k-1)+N=p-1`, since `p` is not divisible by `k`. Wilson also gives `w_lambda(n)w_lambda(q-n)=(-1)^(n+1)` because `lambda^q=1`.

For example, with `m=q/2`, duplication at `n,s<=m` gives
\[
 \frac{w_\lambda(n)w_\lambda(m+n)}
      {w_\lambda(s)w_\lambda(m+s)}
 =4^{-(n-s)}\frac{w_\lambda(2n)}{w_\lambda(2s)}.           \tag{7.4}
\]
Even if `w_lambda(n)=w_lambda(s)`, equality at the shifted indices is equivalent to a ratio at the **moving target** `4^(n-s)`, not generally to equality at the doubled indices. Thus this identity does not by itself transport a collision at target 1 into another collision.

Consequently the exceptional actual primes of Section 6 satisfy these identities exactly, and the identities themselves also hold for the typical twists. They do not justify specializing (1.2) to 1. This does not exclude a future argument using more precise, parameter-specific arithmetic consequences of (7.3), especially in the uncontrolled bulk.

## 8. Verification and remaining gap

Independent finite checks, not substitutes for the proofs, gave:

* 615 distinct-prime-gap cases with primes `p<160` verified the exact twist first- and cross-moment identities, including endpoints. Independent exact enumeration also checked the mean and variance in (5.2) for 316 sets on 49 primes below 250.
* 1,791 coprime-degree cases with `p<300`, `2<=d<e<12` verified the complete powered-curve count against (4.2). Separate computer algebra factorizations over `F_p` were checked in six small examples; the geometric irreducibility is proved above, not inferred from those factorizations.
* 390 pairs `(p,d)` with `p<60` verified the interval-autocorrelation criterion for (7.1); 32 pairs verified the squarefree congruence used in Section 6. The twisted multiplication identity (7.3) was checked in 9,363 finite instances, and (7.4) for selected twists and all primes below 150.
* For `p=4337`, `q=4336`, and `D={3,5}`, both degrees are coprime to `q`. The actual target-1 roots are
  `R_3={538,663,3130}` and `R_5={592,1019,1169,2255,3624}`; hence `S(1)=S(-1)=8`, while `mu=2-8/4336=1.99815498...`. Across all 4,336 twists the histogram of `S` is
  \[
   (S;\#)=(0;548),(1;1313),(2;1071),(3;729),(4;453),
            (5;138),(6;76),(8;8),
  \]
  with variance `2.02767187...`. This finite example illustrates, but does not prove, the exceptional construction.

The unresolved task is a **marked** estimate in the large-gap bulk, strong enough to prove the signed `o(p)` sum in (2.3), or a different direct argument for support. The powered-curve variance provides almost-all-twist control only in a short range, and Section 6 shows that no unqualified transfer to `lambda=1` is valid. A proof or infinite disproof of Erdős 478 would require additional arithmetic not supplied here.

References used locally: GSSV, `/corpus/src/2204.01153/2204.01153.tex`; Garaev--Luca--Shparlinski, `/corpus/src/math_0403422/math0403422.tex`; the finite-multiplication and previous global/twist bounds in `Submission/GaussFactorialMultiplication.md`, `Submission/GlobalCollisionInvestigation478.md`, and `Submission/TwistedFactorialConcentration478.md`. Standard inputs are Dirichlet, Chebotarev, Riemann--Hurwitz, and Hasse--Weil.
