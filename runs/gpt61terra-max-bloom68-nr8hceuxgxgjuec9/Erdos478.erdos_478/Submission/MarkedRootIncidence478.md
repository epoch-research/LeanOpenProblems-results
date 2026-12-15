# Cross-gap incidences and structured marked factorial collisions

## Outcome

This is a continuation of [`MarkedRootSum478.md`](MarkedRootSum478.md). It gives unconditional restrictions on **where** marked collisions can concentrate, and isolates two explicit incidence estimates that would improve the full collision exponent. Neither missing incidence estimate is proved. In particular, this note does **not** prove `C_2 << p^(3/2-epsilon)` or construct a genuine factorial counterfamily.

Let `p` be an odd prime, `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and `P_d(X)=prod_(j=1)^d(X+j)`. Let `B subset F_p^*`, and put

\[
 M(B)=\#\{0\le n\le q:f_n\in B\},\qquad D(B)=|B/B|,
\]
\[
 S_H(B)=\#\{(n,d):1\le d\le H,\ 0\le n<n+d<p,\ f_n=f_{n+d}\in B\}.
\]

For every nonempty `B` and `1<=H<=q`, the following **all-prime** bounds hold:

\[
 \boxed{\quad S_H(B)\le\tfrac52H\sqrt{M(B)}
       \le5H\,p^{1/3}D(B)^{1/6}.\quad}                  \tag{1}
\]

Thus `D(B)<=p^(1-epsilon)` implies the genuine power saving
`S_H(B) <= 5 H sqrt(p) p^(-epsilon/6)` at **every** scale `H`. For a subgroup coset `bG` of size `K`, there is the stronger bound

\[
 S_H(bG)\ll H\begin{cases}
 p^{1/3}K^{1/6},&K\le p^{1/2},\\
 p^{5/12},&p^{1/2}\le K\le p^{2/3},\\
 (pK)^{1/4},&p^{2/3}\le K\le p-1.
 \end{cases}                                               \tag{2}
\]

For instance, if `K<=sqrt(p)` then `S_H(bG)<<H p^(5/12)`, a saving `p^(1/12)` relative to `H sqrt(p)`. These bounds restrict the **factorial value** of both endpoints; they do not control the sum over all values, since an arbitrary rich value set can have `B/B=F_p^*`. In the other direction, if `S_H(B)>=c H sqrt(p) p^(-eta)`, then

\[
 M(B)\ge \frac{4c^2}{25}p^{1-2\eta},\qquad
 D(B)\ge \frac{c^6}{15,625}p^{1-6\eta}.                   \tag{3}
\]

So a fixed positive fraction of the boundary-scale marked collisions cannot be concentrated in value sets with `|B/B|=o(p)`.

There is also an unconditional, ordered-factor incidence result for **subgroup cosets**. For any `h,r>=1` with `h+r<p`, and any multiplicative subgroup `G` of order `K<=p^(3/4)/2`,

\[
 \boxed{\quad
 \#\{t\in\mathbb F_p:P_h(t)\in G,\ P_r(t+h)\in G\}
 \le100(hr)^5K^{2/3}.\quad}                               \tag{4}
\]

Consequently this is an upper bound on the number of nonwrapping `n` for which `f_n,f_(n+h),f_(n+h+r)` all belong to a common coset of `G`; that coset need not be specified in advance. The proof uses an auxiliary-polynomial lemma from Konyagin--Shparlinski--Vyugin, with the degree dependence and range tracked explicitly in Section 4. For example, if `K<=sqrt(p)` and `h+r<=p^(1/100)`, (4) is `O(p^(13/30))`. The coset restriction is essential; no analogous bound for arbitrary factorial-correlated `B` is claimed.

Finally, the surface and incidence analysis below proves several uniform nondegeneracy facts, but **not** a finite-field Cartesian point-curve bound. The complex Elekes--Szabo theorem does give a polynomial-in-gap saving for the analogous problem over `C`. Applying that complex result directly over `F_p` would be invalid. Section 3 states the exact hypothetical finite-field analogue needed and calculates an explicit consequence: it would imply `C_2<<p^(3/2-1/504)`.

## 1. Collisions restricted to a value set

The root of `P_d(X)-1` at a collision start lies in `[0,q-d]`, and there are at most `d` such roots. Let

\[
 e_d(B)=\#\{0\le n<n+d<p:f_n=f_{n+d}\in B\}\le d.
\]

For an interval `I` of indices, write `m_I` for the number of marked positions `n` with `f_n in B` and `E_I(B)=sum_(a in B) r_I(a)^2`. Zero-pad the marked word and slide all windows of length `L`. Cauchy gives

\[
 E_I(B)\le \frac{|I|+L-1}{L^2}
 \left(Lm_I+2\sum_{d<L}(L-d)e_d(B;I)\right).
\]

Partition `[0,q]` into blocks of length `H` and take each block together with its successor. Every pair at distance `<=H` is in at least one such interval; each marked point and each pair is in at most two, and each interval length plus `L-1` is at most `3H` if `L<=H`. Consequently

\[
 S_H(B)\le \tfrac12\sum_I E_I(B)
 \le \frac{3H}{L}\left(M(B)+2\sum_{d<L}e_d(B)\right). \tag{5}
\]

If `M(B)=0`, all the bounds are trivial, even when `B` itself is nonempty. Otherwise, (5) with `L=ceil(sqrt(M(B)))` gives the coarser bound `S_H(B)<=6H sqrt(M(B))` when `H>=L`; for `H<L` use the direct degree sum.

The sharper first bound in (1) follows by applying the sine-kernel autocorrelation argument of Section 1a in the companion note to the **partially marked** word: an unmarked position contributes zero to every letter indicator. Its zero-shift energy is `M=M(B)`, while `e_d(B)<=d`, so the same proof yields

\[
 S_H(B)\le(H+\pi\sqrt{2M})
 \left(\frac{\pi}{2\sqrt2}\sqrt M+\frac14\right).       \tag{5a}
\]

If `H<=4 sqrt(M)`, the degree sum gives `S_H(B)/(H sqrt(M))<=2+1/(2 sqrt(M))<=5/2`. If `H>4 sqrt(M)` and `M>=16`, the ratio in (5a) is at most

\[
 \frac{\pi}{2\sqrt2}+\frac{\pi^2}{8}+
 \frac{1/4+\pi\sqrt2/16}{4}<\frac52.
\]

Finally, when `H>4 sqrt(M)` and `1<=M<=15`, the total number of marked pairs is at most `M(M-1)/2`, giving a ratio at most `(M-1)/8<5/2`. This proves the `5/2` bound uniformly, including sparse words with `H>M`.

For the quotient-set input, sort all `M(B)` hit indices and let `g_d` count their consecutive gaps of length `d`. The corresponding factorial ratio is in `B/B`, so `g_d<=D(B)d`. The sum of all these gaps is at most `p-1`. For every `L>=1`,

\[
 M(B)-1\le \frac pL+\frac{D(B)L(L+1)}2.
\]

Take `L=floor((p/D(B))^(1/3))`; since `1<=D(B)<p`, this yields
`M(B)<=4p^(2/3)D(B)^(1/3)`. Together with the improved `5/2` bound this proves (1) and the constants in (3).

For (2), if `B=bG`, the difference set is `G`, proving the first regime. For the remaining two, let `t=(p-1)/K`. Character orthogonality and the complete multiplicative Weil bound, using the distinct simple roots of `P_d` for `d<p`, give

\[
 \#\{x\in\mathbb F_p:P_d(x)\in G\}
 \le K+(d-1)\sqrt p.
\]

The weighted consecutive-gap inequality therefore yields, for `1<=L<=p`,

\[
 M(bG)\le1+\frac pL+\frac{K(L-1)}2
       +\frac{\sqrt p\,(L-1)(L-2)}6.                     \tag{6}
\]

Choose `L` of order `p^(1/6)` in the middle range and of order `sqrt(p/K)` in the final range; handle bounded endpoint choices with the trivial `M<=p`. Applying (5) completes (2). All targets and sets may depend on the factorial word and on `p`.

## 2. Same-start root intersections: an exact saving criterion

Let `R_d={x in F_p:P_d(x)=1}`, `rho_d=|R_d|`, and

\[
 T_H=\sum_{1\le d<e\le H}|R_d\cap R_e|.
\]

Every root has a nonwrapping representative because the target `1` is nonzero, so `T_H` counts exactly triples

\[
 0\le n<n+h<n+h+r<p,\quad h+r\le H,\quad
 f_n=f_{n+h}=f_{n+h+r}.                                  \tag{7}
\]

In particular it is a **same-start cross-degree** incidence count, not the equal-gap root energy. Put `S_H=sum_(d<=H)rho_d`. Cauchy over the `p` possible starts gives

\[
 S_H^2\le p(S_H+2T_H),\qquad
 S_H\le p+\sqrt{2pT_H}.                                  \tag{8}
\]

If, as an **open hypothesis**, `T_H << H^(2-tau)` at `H=floor(p^alpha)` for fixed `alpha>1/2` and `tau>0`, then (8) and the exact sliding-window inequality in the companion note imply

\[
 \boxed{\quad C_2\ll p^{2-\alpha}+p^{3/2-\alpha\tau/2}.\quad} \tag{9}
\]

Both exponents are strictly below `3/2`. Even `T_H=o(H^2)` at such a fixed polynomial scale would give `C_2=o(p^(3/2))`. These are conditional implications. The simple polynomial-degree bound in (7) is only `T_H<=sum_(h+r<=H)min(h,r)=O(H^3)`; the full ordinary resultant product yields the still weaker `O(H^4 log H/log p)` in the polynomial range.

There can be more than one same-start intersection even when the prime is much larger than the degrees. An exact example is

\[
 p=678334693,\qquad \gcd_{\mathbb F_p[X]}(P_6-1,P_{12}-1)
   =X^2+13X+323030985,
\]

with distinct roots `186158894,492175786`. The integer resultant is
`2^6 3^6 * 10331 * 678334693^2`, so even the second Sylvester determinantal condition can contain a large prime. The two roots are related by the actual Wilson reflection. This is one finite example, not an infinite counterfamily or an asymptotic lower bound.

## 3. Arbitrary-set incidence: verified geometry, missing finite-field theorem

Fix positive `h,r` and write

\[
 F(t)=P_h(t),\qquad G(t)=P_r(t+h),\qquad
 U_{h,r}(B)=\#\{(b,t):b\in B,\ b/F(t)\in B,\ bG(t)\in B\}.
\]

Division is only used when `F(t)!=0`; the last condition also forces `G(t)!=0`. Every actual triple in (7) with its three values in `B`, but not necessarily equal, injects into `U_(h,r)(B)` via `b=f_(n+h),t=n`.

### 3a. An explicit conditional exponent

Suppose, **hypothetically**, that constants `A>=0` and `0<kappa<=1` exist such that, uniformly in all odd primes,

\[
 U_{h,r}(B)\ll (h+r)^A |B|^{2-\kappa}                  \tag{10}
\]

whenever `|B|<=p^(1/2+kappa/8)` and `h+r<=p^theta`, where

\[
 \theta=\frac{\kappa}{4(A+3)}.
\]

Then the unconditional combinatorial deductions below give

\[
 \boxed{\quad C_2\ll p^{3/2-\kappa/[8(A+3)]}.\quad}      \tag{11}
\]

To see this, set `M=M(B)`. For `M>=16`, partition the `p` positions into blocks of length `J=ceil(8p/M)`. There are at most `2p/J<=M/4` blocks. If their occupancies are `m_i`, then

\[
 \sum_i{m_i\choose3}\ge
 \frac1{6}\frac{(M-2\#\text{blocks})^3}{(\#\text{blocks})^2}
 \ge\frac{M^3J^2}{192p^2}.
\]

At most `J^2/2` pairs of positive gaps occur, hence some `h+r<J` has at least `M^3/(96p^2)` triples of hits. If `M<=16p^(1-theta)` we are done; otherwise, for large `p`, `J<=p^theta`, and (10) gives

\[
 M^{A+3}\ll p^{A+2}|B|^{2-\kappa}.
\]

With `|B|<=p^(1/2+kappa/8)`, its exponent is at most `1-theta`, so `M(B)<<p^(1-theta)`.

Now let `r(a)=#{0<=n<=q:f_n=a}` and choose `T=ceil(p^(1/2-kappa/8))`. The `T`-rich value set has at most `p/T<=p^(1/2+kappa/8)` elements, and its total mass is `O(p^(1-theta))`. The all-prime tail estimate

\[
 \sum_{r(a)\ge U}{r(a)\choose2}\ll p^2/U                \tag{12}
\]

is proved in `FactorialFiberTail.md`, Section 1; its consecutive-gap proof applies verbatim to the inclusive index `0`, since the inclusive equal-gap counts also satisfy `e_d<=d`. Split the energy into `r<T`, `T<=r<U`, and `r>=U`, taking `U=ceil(p^(1/2+theta/2))`. The three contributions are respectively `O(pT)`, `O(U p^(1-theta))`, and `O(p^2/U)`. This proves (11); the original positive-index `C_2` is no larger than the inclusive energy used here.

For example, the **unproved finite-field statement**

\[
 U_{h,r}(B)\ll(h+r)^{15/2}|B|^{11/6},
 \quad |B|\le p^{25/48},\quad h+r\le p^{1/252},           \tag{13}
\]

would give `C_2<<p^(3/2-1/504)`. No such finite-field theorem was found in the local corpus. The unproved (13) must not be confused with the complex result in Section 3c.

### 3b. Degree and component multiplicity of the actual incidence family

Cauchy gives `U_(h,r)(B)^2<=K E`, `K=|B|`, where `E` counts solutions

\[
 F(t)=bu,\quad F(s)=cv,\quad bG(t)=cG(s),\quad
 b,c\in B,\quad u,v\in B^{-1}.                           \tag{14}
\]

The contribution `b=c` is at most `hr K^2`. For `b!=c`, let `C_(b,c)` be the geometric image of `bG(t)=cG(s)` under `(t,s) -> (F(t)/b,F(s)/c)`. The map is finite because `t,s` are integral over the corresponding image coordinates. Thus its irreducible curve components have total degree at most `hr`, and there are at most `r` of them: intersect with a generic line, whose preimage has degree `h`, and use Bezout with the degree-`r` source curve.

**Uniform component-multiplicity lemma.** If `h+r<p`, every geometric irreducible component occurs in at most `h+r` of the curves `C_(b,c)` with `b!=c`, even when `b,c` range over the algebraic closure. Consequently the off-diagonal contribution in (14) is at most `h^2(h+r)` times the number of incidences of `B^(-1) x B^(-1)` with the set of distinct components; there are at most `rK^2` such components, each of degree at most `hr`. Distinct components meet in at most `(hr)^2` points unless they coincide, by Bezout.

**Proof.** The centers of the consecutive-root polynomials are `c_F=(h+1)/2`, `c_G=h+(r+1)/2`; put `Delta=(h+r)/2`, nonzero. In the local coordinates `T=t+c_G`, `S=s+c_G`,

\[
 F(t)=T^h-h\Delta T^{h-1}+O(T^{h-2}),\quad
 G(t)=T^r+O(T^{r-2}).
\]

On a branch at infinity of the source curve, `S=xi T+O(T^(-1))` with `xi^r=b/c`. If `u=F(t)/b`, `v=F(s)/c`, then on the image branch

\[
 m:=\lim v/u=\xi^{h+r},\qquad
 \lambda:=\lim\frac{(v-mu)^h}{u^{h-1}}
 =\frac{[m h\Delta(1-\xi^{-1})]^h}{b}.                 \tag{15}
\]

Both limits are intrinsic to the chosen image branch; `lambda!=0` because `b!=c` implies `xi!=1`. Every parameter pair whose image contains a fixed component lifts each chosen branch of that component, by finiteness of the map. For fixed `m,lambda`, there are at most `h+r` choices of `xi` satisfying `xi^(h+r)=m`, and each determines `b` from (15) and then `c=b/xi^r`. This proves the lemma. The derivation works also when `h=1` or `r=1`; in characteristic `p`, `p>h+r` makes all displayed leading coefficients nonzero. □

These facts remove a curve-coincidence obstruction with **polynomial** gap dependence, but Bezout and elementary incidence counting alone still give the boundary-sized `O(K^3)` energy. Stevens--de Zeeuw is a point-**line** theorem, not an arbitrary point-curve theorem. For `h=r=1`, (14) does reduce to lines and yields `U_(1,1)(B)<<K^(15/8)` when `K^3<<p^2`; this does not cover the nonconsecutive gaps required by the pigeonhole argument.

### 3c. A nonzero invariant in every relevant characteristic and a complex theorem

Set `L=-F'/F`, `M=G'/G`,

\[
 Q=M/L-1,\qquad \mathcal D(t)=-\frac{Q'}{Q M}.          \tag{16}
\]

This rational function is nonconstant in characteristic zero and in every characteristic `p>h+r`. Indeed, at a root `a` of `F`, write `k=ord_a(G')`, so `0<=k<=r-1`. Since the roots of `F,G` are disjoint and simple,

\[
 \mathcal D(a)=-(k+1).
\]

At a root `b` of `G`, with `ell=ord_b(F')` and `0<=ell<=h-1`,

\[
 \mathcal D(b)=\ell+1.
\]

These values are different when `p>h+r`, including characteristics in which one of the derivatives vanishes at the other polynomial's root. To obtain the first value, write locally `L=-1/(t-a)+O(1)`, `M=c(t-a)^k+...`; the second is analogous. Thus the argument does not silently exclude exceptional primes.

Over `C`, let `V` be the irreducible surface parameterized by `(x,y,z)=(y/F(t),y,yG(t))`. It has degree at most `h+r`: eliminate `t` from `xF(t)-y=0` and `yG(t)-z=0`. Any two coordinate functions are algebraically independent, so none of the partial derivatives of its irreducible equation is identically zero. The surface cannot have the local exceptional form `phi_1(x)+phi_2(y)+phi_3(z)=0` with all derivatives nonzero. If it did, put `a(x)=x phi_1'(x)`, `b(y)=y phi_2'(y)`, `c(z)=z phi_3'(z)`. Differentiation in `y,t` would give `b(y)=Q(t)c(yG(t))` and hence

\[
 \frac{z c'(z)}{c(z)}=\mathcal D(t),\qquad z=yG(t).
\]

The independent local variables `z,t` force `mathcal D` to be constant, contradiction. The same calculation rules out such a presentation by **separable rational** coordinate functions in every characteristic `p>h+r`; it does not assert a full positive-characteristic Elekes--Szabo classification.

The balanced complex theorem of Raz--Sharir--de Zeeuw (`/corpus/src/1504.05012/esz1002.tex`, Theorem `main1`) now gives, for arbitrary finite `B subset C^*` of size `K`,

\[
 U^{\mathbb C}_{h,r}(B)\ll (h+r)^{15/2}K^{11/6}.       \tag{17}
\]

Indeed the surface has degree at most `h+r`, each triple `(x,y,z)` has at most `h` preimages `t`, and the theorem's degree factor is `O(d^(13/2))`. This result is over `C` only. The corpus's Tao finite-field expanding-polynomial theorem works in a much denser bounded-degree regime, while the nonlinear finite-field incidence results checked there concern more specific families such as Mobius hyperbolae; neither supplies (13).

## 4. A uniform subgroup triple estimate

We prove (4). Work over an algebraic closure `k` of `F_p`, assume `h+r<p`, set `a=hr`, `F=P_h`, `G=P_r(t+h)`, and consider the rational plane curve

\[
 (X,Y)=\left(F(t)^{-r},G(t)^{-h}\right).                  \tag{18}
\]

Its function field is `k(t)`. Indeed,

\[
 \frac{F(t)^r}{G(t)^h}
 =1-\frac{hr(h+r)}{2t}+O(t^{-2}),                       \tag{19}
\]

whose `t^(-1)` coefficient is nonzero. By Luroth, the subfield `k(F^r,G^h)` is `k(u)` for a rational `u`. Since `F^r` has only the pole at infinity, the rational function `F^r` of `u` has a unique pole, whose full inverse image under `u` is `{infinity}`. A fractional-linear change therefore makes `u` a polynomial. Every nonzero function in `k(u)` then has order at infinity divisible by `deg(u)`. Equation (19), applied to `F^r/G^h-1`, forces `deg(u)=1`.

The projective parametrization is `t -> [G(t)^h:F(t)^r:F(t)^rG(t)^h]`, homogenized to degree `2a`. Since `F,G` have disjoint roots, it has no base point. It is generically one-to-one by the previous paragraph, so its irreducible equation `P(X,Y)` has total degree `2a`. Both coordinate maps have degree `a`, so `deg_X P=deg_Y P=a`; both are separable because `p>h+r`. The only parameter over the affine point `(0,0)` is infinity, where `X,Y` both vanish to order `a` and `X-Y` has greater order. Thus

\[
 P^{\sharp}(X,Y)=c(X-Y)^a\quad(c\ne0).                    \tag{20}
\]

Here `P^sharp` is the lowest nonzero homogeneous part. It has at least two monomials because `p` divides neither `h` nor `r`; `P` is nonhomogeneous; and the gcd `g` of all differences of total degrees occurring in `P` satisfies `1<=g<=a` because the extreme degrees are `a` and `2a`.

We use the auxiliary-polynomial nondivisibility and derivative-count lemmas of Konyagin--Shparlinski--Vyugin, *Polynomial Equations in Subgroups and Applications*, `/corpus/src/2005.05315/2005.05315.tex`, Sections 2 and 4. To make the degree dependence explicit, here is the specialization. If `K>=10^6 a^6`, write `T=K^(1/3)` and choose

\[
 A=\left\lfloor T^2/g\right\rfloor-1,\quad
 B=C=\lfloor T\rfloor,\quad
 D_0=\left\lfloor T^2/(4ga^2)\right\rfloor.
\]

The `ABC` coefficients of the auxiliary polynomial
`Psi(X,Y)=Y^K Phi(X/Y,X^K,Y^K)` are independent. The cited derivative lemma imposes at most

\[
 2a^2(AD_0+2aD_0^2)\le\frac{3T^4}{4g^2}
\]

linear conditions to force multiplicity `D_0` on the nonsingular `G^2` points of `P=0`. Since `T>=100a^2`, one has `ABC>0.96T^4/g`, so a nonzero auxiliary polynomial exists. Also `gAB<K`, `A<K`, and

\[
 \deg\Psi\le(2B-1)K<2K^{4/3}<p
\]

under `K<=p^(3/4)/2`. For completeness, the nondivisibility mechanism is as follows. If `P` divided `Psi`, then every `P(rho X,rho Y)` with `rho in G` would also divide it, since `Psi(rho X,rho Y)=Psi(X,Y)`. At least `floor(K/g)` such polynomials are nonassociate, so their lowest homogeneous parts force `(X-Y)^(a floor(K/g))` to divide `Psi^sharp`. On the other hand, `Psi^sharp(X,1)` has at most `AB<=floor(K/g)` monomials and degree less than `p`. A nonzero polynomial of degree less than `p` with at most `AB` monomials cannot have a nonzero root of multiplicity `AB` (the derivative Vandermonde determinant is nonzero). This contradiction gives `P` not dividing `Psi`.

Since `K>=10^6a^6` also implies `p>2a`, one has `deg_Y P=a<p` and hence `partial_Y P` is nonzero. The chosen `D_0` is less than `K<p`, so vanishing of the first `D_0` ordinary derivatives really gives multiplicity `D_0` in characteristic `p`. Bezout and the at most `(2a)^2` singular or vertical exceptions give

\[
 \#\{(X,Y)\in G^2:P(X,Y)=0\}
 \le4a^2+\frac{(2a)(2B-1)K}{D_0}
 \le36a^4K^{2/3}.                                       \tag{21}
\]

Here `D_0>=T^2/(8ga^2)` was used. Any `t` counted in (4) maps to a point of `G^2` in (18), and each point has at most `a` preimages, since `F(t)^r=X^(-1)` has degree `a`. Thus the large-`K` contribution is at most `36a^5K^(2/3)`. If `K<10^6a^6`, the elementary `hK` bound is at most `100 h a^2 K^(2/3)<=100a^5K^(2/3)`. This proves (4), with a uniform explicit constant. □

The proof does not extend from a subgroup to an arbitrary set `B`: the equations `x^K=y^K=1` and the subgroup-specific nondivisibility lemma are essential.

## 5. Verification and sources

`python3 Submission/check_marked_root_sum_478.py` checks the exact same-start identity, the incidence-energy inequality and diagonal contribution, and the block pigeonhole calculation, in addition to the main note's earlier tests. `sage Submission/check_marked_incidence_478.sage` checks 1,136 characteristic-dependent invariant examples, 11 exact small curve-component families, the inverse-power curve degrees/tangent cones including cases with `hr>p`, and 1,425 subgroup instances. `python3 Submission/check_marked_subgroup_large_478.py` checks one example in the **large** auxiliary-polynomial regime: `p=270532609`, `K=2^20`, `h=r=1`, with 3,894 solutions. `sage Submission/check_marked_root_geometry_478.sage` checks the large-prime resultant example as well as the original root and discriminant identities. The computations are consistency checks, not a proof of the asymptotic or missing incidence estimates.

The local corpus consulted includes `/corpus/src/1609.06284/1609.06284.tex` (Stevens--de Zeeuw), `/corpus/src/1504.05012/esz1002.tex` (Raz--Sharir--de Zeeuw over `C`), `/corpus/src/2104.10534/main.tex` (Mobius/hyperbola incidences), `/corpus/src/1211.2894/1211.2894.tex` (Tao, finite-field expansion in a denser bounded-degree regime), and `/corpus/src/2005.05315/2005.05315.tex` (subgroup auxiliary-polynomial lemmas). `Submission/Spec.lean` was not edited.
