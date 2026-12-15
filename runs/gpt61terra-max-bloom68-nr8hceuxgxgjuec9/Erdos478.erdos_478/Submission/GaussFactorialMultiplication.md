# Finite factorial multiplication, joint moments, and Erdős 478

## Outcome and scope

Let `p` be an odd prime, `q=p-1`, and `f(n)=n! mod p` for `0<=n<=q`. The Erdős 478 quantity is the cardinality of `A={f(n):1<=n<=q}`, divided by `p`. **No unconditional fixed-epsilon deviation for this cardinality, or proof of its conjectured limit `1-1/e`, is obtained here.** In particular, the strong nonrandomness of a *derived* ratio word below is not a deviation theorem for `A`.

The calculations below give: an exact k-fold identity for every `2<=k<p`, including primes not congruent to 1 mod k; exact higher collision moments of the associated ratio word; full k-wise mixing, not just a fixed-character correlation, on slowly growing multiplicative quotients; exact singleton joint-collision identities and an `O(p^(2/3))` bound for the three aligned factorial equalities in the duplication formula. A synthetic model then shows that even the growing-quotient tensor information, Wilson reflection, and any slowly growing number of the exact multiplication identities do not alone determine the factorial image. The model explicitly fails other factorial arithmetic. A precise missing microscopic-moment estimate is given at the end.

The shift-and-Weil estimate is an adaptation of standard factorial character-sum arguments; no literature-novelty claim is made.

## 1. Exact k-fold finite multiplication

Fix `2<=k<p` and put

\[
 t_a=\lfloor ap/k\rfloor\quad(0\le a<k),\quad
 N=\lfloor p/k\rfloor,\quad C_k=\prod_{a=0}^{k-1}f(t_a).
\]

Then, in `F_p`, for every `0<=n<=N`,

\[
 \boxed{\quad
 \prod_{a=0}^{k-1} f(t_a+n)
 =C_k\, k^{-kn}\, f(kn).\quad}                              \tag{1}
\]

All indices are at most `q`: since `p` is not divisible by `k`, `t_(k-1)+N=p-1` and `kN<=p-1`. To prove (1), put `r_a=ap-kt_a`. The `r_a` are a permutation of `0,...,k-1`, and `t_a=-r_a/k` in the field. For each `j>=1`,

\[
 \prod_{a=0}^{k-1}(t_a+j)
 =k^{-k}\prod_{r=0}^{k-1}(kj-r)
 =k^{-k}\frac{f(kj)}{f(k(j-1))}.
\]

Multiplication over `j=1,...,n` proves (1), including `n=0`.

If `k|q`, writing `M=q/k` gives `t_a=aM` and `N=M`. For `k=2`, `m=q/2` and `C_2=f(m)`, so (1) is exactly

\[
 f(m+n)f(n)=f(m)4^{-n}f(2n)\qquad(0\le n\le m).              \tag{2}
\]

## 2. Exact growing higher-moment anomaly

For `k|q`, define the **ratio word**

\[
 R_k(n)=\frac{\prod_a f(aM+n)}{C_k f(kn)}=k^{-kn},
 \qquad 1\le n\le M,
 \quad \omega_k=\operatorname{ord}_p(k^k).
\]

Because `(k^k)^M=k^q=1`, `omega_k|M`. Thus each element of the subgroup `<k^k>` occurs **exactly** `M/omega_k` times in this word. For every `j>=1`, its factorial collision moment and its ordered equality moment are exactly

\[
 \sum_x {\#\{n:R_k(n)=x\}\choose j}
   =\omega_k{M/\omega_k\choose j},\qquad
 \sum_x\#\{n:R_k(n)=x\}^j
   =\frac{M^j}{\omega_k^{j-1}}.                            \tag{3}
\]

In particular, `omega=ord_p(4)` divides `m`, and

\[
 \#\{1\le n,s\le m:
   f(n)f(m+n)f(2s)=f(s)f(m+s)f(2n)\}
 =\frac{m^2}{\omega}.                                      \tag{4}
\]

The equality condition is precisely `n=s mod omega`. Along any prime sequence with `ord_p(2)/p -> 0`, also `omega/p -> 0`, so the count in (4), and its off-diagonal part `m^2/omega-m`, divided by `p` tend to infinity. All fixed `j>=2` moments in (3), divided by `p`, tend to infinity. This is a high-dimensional, all-moment fact about a specific derived word, not just one character correlation.

For comparison, take independent uniform `U_i` in `F_p^*`, one for each index, and replace the factorials in (4) by `U_i`. Its expected count is `O(p)`: the diagonal contributes `m`, and for `n!=s`, the variable `U_n` appears only on the left, with exponent 1 or 2; conditioning on the other variables gives probability at most `2/q`. Thus the exact factorial count is much larger than the iid count along the low-order sequence. This does **not** contradict a Poisson marginal occupancy or the Erdős support constant.

Such infinite low-order prime sequences exist unconditionally. For each fixed `d`, primes splitting in `Q(zeta_d,2^(1/d))` satisfy `d|q` and `ord_p(2)|q/d`; Chebotarev supplies arbitrarily large such primes. Choose `d->infinity` diagonally. The construction supplies no effective or polynomial upper bound on the selected primes, and does not prove `ord_p(2)<=p^(1-delta)` for any fixed `delta>0`.

## 3. Full k-wise mixing on a growing quotient

The following estimate is uniform in the characters. For each fixed `k>=2`, all primes `p>k`, and any multiplicative characters `chi_0,...,chi_(k-1)` not all principal,

\[
 \left|\sum_{n=1}^{N}\prod_{a=0}^{k-1}\chi_a(f(t_a+n))\right|
 \ll_k p^{7/8}(\log p)^{1/4}.                               \tag{5}
\]

**Proof of (5).** Average shifts `0<=s<W`, with `W` of order `p^(1/4)/(log p)^(1/2)`, dropping `O(W)` boundary terms. Cauchy gives a diagonal term `O(NW)` and off-diagonal sums of

\[
 \prod_a\chi_a\!\left(\prod_{j=u+1}^s(t_a+n+j)\right)
 \quad(0\le u<s<W).
\]

For large `p`, the field roots `-t_a-j=-j+r_a/k`, over all `a,j`, are distinct: if two coincide, `k(j-j')` is congruent to `r_a-r_b`, and its absolute size is less than `p`, forcing `j=j'` and `r_a=r_b`. Hence, if some `chi_a` is nonprincipal, the combined Kummer function is not a power of the generator-character order. The Weil bound for complete multiplicative/additive sums and interval completion give `O(kW sqrt(p) log p)` per off-diagonal pair. Consequently

\[
 |S|\ll W+N/\sqrt W+\sqrt{kNW\sqrt p\log p},
\]

which yields (5). The root argument is needed when the character orders vary; the conductor depends on the number of distinct roots, not on the large exponents chosen to represent the characters. □

Let `H<=F_p^*` have index `d` and contain `k^k`, and let bars denote projection to `Q=F_p^*/H`. Define

\[
 X_a(n)=\overline{f(t_a+n)},\quad Z(n)=\overline{f(kn)},
 \quad c=\overline{C_k}.
\]

The *entire* `(k+1)`-tuple lies on the product surface

\[
 \prod_a X_a(n)=cZ(n).                                     \tag{6}
\]

By character orthogonality and (5), for any `u_0,...,u_(k-1) in Q`,

\[
 \#\{n:(X_0(n),...,X_{k-1}(n))=(u_0,...,u_{k-1})\}
 =\frac{N}{d^k}+O_k\!\left(p^{7/8}(\log p)^{1/4}\right).    \tag{7}
\]

Thus, whenever `d^k p^(7/8)(log p)^(1/4)=o(N)`, the joint law is asymptotically uniform **at every cell** of the `d^k`-point surface (6). Any choice of `k` of the `k+1` coordinates is asymptotically jointly uniform, because projection from the surface to those coordinates is a bijection. Nevertheless the full tuple has total-variation distance at least `1-1/d` from the iid-uniform law on `Q^(k+1)`.

For duplication, take `k=2`, and on primes with `2` a `d`th power let `H=(F_p^*)^d`. By diagonal Chebotarev one may take `d->infinity` and select `p` so large that `d^2 p^(7/8)(log p)^(1/4)=o(p)`. Then `ord_p(2)/p->0`; the triple `(f(n),f(m+n),f(2n))` is asymptotically **pairwise uniform** in this growing quotient, while its full law is supported exactly on (6) and is asymptotically maximally far from iid. This conclusion concerns the selected diagonal, not necessarily every low-order prime sequence: an arbitrary large quotient index need not have a suitable slowly growing divisor.

More generally, for every fixed `B`, split the field generated by `zeta_d` and all `d`th roots of `2,...,B`, then select primes sufficiently large. Diagonalization can make `B,d->infinity` slowly enough that (7) is relatively uniform simultaneously for every `2<=k<=B`. Chebotarev is used with each field fixed before its primes vary.

## 4. Actual singleton collision information

Put `X_n=f(n)`, `Y_n=f(m+n)`, `Z_n=f(2n)`, and `omega=ord_p(4)`. For phase-matched pairs `n=s (mod omega)`, any two of the equalities `X_n=X_s`, `Y_n=Y_s`, `Z_n=Z_s` force the third by (2). Hence the **actual singleton** joint energies are exactly equal:

\[
\begin{aligned}
 E_{XY}&:=\sum_{n,s\le m}{\bf1}_{n\equiv s\ (\omega)}
                {\bf1}_{X_n=X_s}{\bf1}_{Y_n=Y_s}\\
 &=E_{XZ}=E_{YZ}
 =\sum_{n,s\le m}{\bf1}_{n\equiv s\ (\omega)}
                {\bf1}_{X_n=X_s}{\bf1}_{Y_n=Y_s}{\bf1}_{Z_n=Z_s}.
\end{aligned}                                               \tag{8}
\]

These are not the ordinary one-fiber moments `C_j(A)`. Formula (8) alone gives no lower bound on its off-diagonal part.

There is also a uniform aligned-equality estimate:

\[
 \#\{n\le m:X_n=Y_n\}
 +\#\{n\le m:X_n=Z_n\}
 +\#\{n\le m:Y_n=Z_n\}
 \ll p^{2/3}.                                                \tag{9}
\]

For the first term, let `u_n=4^(-n) binom(2n,n)`, so `Y_n/X_n=f(m)u_n`. For `n+r<=m`,

\[
 \frac{u_{n+r}}{u_n}=\prod_{j=1}^r\frac{2n+2j-1}{2n+2j}.
\]

Thus `u_(n+r)=u_n` is a nonzero polynomial equation of degree `r-1`, with leading coefficient `-r 2^(r-1)`; it has at most `r-1` solutions. More generally, if a sequence on an interval of length `O(p)` has at most `r` equal pairs at each gap `r`, any one of its value fibers has size `O(p^(2/3))`: with cutoff `L`, at most `O(p/L)` fiber points are `L`-isolated and at most `2 sum_(r<=L) r=O(L^2)` are not; choose `L` of order `p^(1/3)`. This proves the first term. For the second use `g_n=f(2n)/f(n)`, whose successive multiplier is `2(2n+1)`; for the third use `v_n=4^n f(n)`, whose successive multiplier is `4(n+1)`. Their gap-equality equations have degree at most `r`, so the same lemma applies. In particular, all but `O(p^(2/3))` of the `m` triples have three distinct actual values. These `O(p)` specified comparisons are only a tiny subset of the `O(p^2)` pairs relevant to support.

## 5. Two complementary obstructions

Both constructions in this section produce synthetic words, **not** factorial counterexamples.

### 5a. Many deformations preserve even the multiplier permutation

Let `K<=F_p^*` contain `-1` and every integer `2,...,B`, and let `D=q/|K|`. For each coset `c` of `K`, choose `lambda_c in K`, setting `lambda_K=1`, and define

\[
 v(a)=a\lambda_{aK}\quad(a\in F_p^*),\qquad
 x_0=1,\quad x_n=\prod_{i=1}^n v(i).
\]

The map `v` is a permutation of `F_p^*`, since it acts on each coset by a multiplication within that coset. It obeys `v(1)=1` and `v(ta)=t v(a)` for every `t in K`. Therefore `x` has no adjacent equalities and has `x_n K=f(n)K` at **every** index. Also `v(-a)=-v(a)` and `prod_(a in F_p^*) v(a)=-1`, so `x_n x_(q-n)=(-1)^(n+1)`. Moreover, for each `2<=k<=B`,

\[
 \prod_a v(t_a+j)=k^{-k}\prod_{r=0}^{k-1}v(kj-r),
\]

so `x` satisfies the exact k-fold formula (1), with its own base constant `prod_a x_(t_a)`.

In fact one can require all those constants to equal the actual factorial constants `C_k`. Each ratio `prod_a x_(t_a)/C_k` is a group homomorphism in the `D-1` independently chosen `lambda_c`. The combined homomorphism has codomain `K^(B-1)`, so its kernel has at least `|K|^(D-B)` elements. Different kernel points give different multiplier permutations and words. Thus even the full multiplication identities **with the actual constants**, Wilson, the multiplier permutation, no adjacent equalities, and the full projected factorial word leave an enormous family of possible words when `D>B`.

Such subgroups exist along a low-order diagonal. For example put `d=2^B lcm(1,...,B)`, split the field generated by `zeta_(2d)` and the `2d`th roots of the primes at most `B`, and set `K=< -1,2,...,B >`. Then `K` is contained in `(F_p^*)^d`: the roots force `2,...,B` into that subgroup, and `2d|q` puts `-1` there as well. Hence `D>=d`, `ord_p(2)/p<=1/d`, and every character of order at most `B` is trivial on `K`. Chebotarev gives arbitrarily large primes for each fixed `B`; take them large enough that (7) is relatively uniform for this index-`d` quotient for all `k<=B`, and diagonalize. All those low-order character values and every quotient-tensor statistic are then identical to the actual word.

This proves non-rigidity of the identities, **not** a fixed-epsilon image deviation: the image densities of these deformations are not controlled in general. As a finite illustration, at `p=73`, `K=<-1,2>` has order 18. Take `lambda_(3K)=2` and all other `lambda_c=1`. The resulting permutation word has the same `f(m)=27`, exact duplication, Wilson reflection, the same `K`-quotient word, and image size 51, versus 43 for the genuine factorial word. It even satisfies the genuine collision upper bounds `c_h<=h` for every gap at this one prime, but it fails full Costas: `v(8)/v(7)=v(23)/v(22)=22`. The example gives no infinite-family density conclusion.

There is a useful **rigidity theorem** explaining that failure. Suppose, in the construction above, that

\[
 p-3>D^3(2\sqrt p+3),                                        \tag{15}
\]

and that just the lag-one Costas property holds: the ratios `v(i+1)/v(i)`, `1<=i<=p-2`, are all distinct. Then `lambda: F_p^*/K -> K` is a group homomorphism. Consequently `v(a)=a^s` for some `gcd(s,q)=1`, `x_n=f(n)^s`, and the synthetic word has the **same multiset of fiber multiplicities and the same image size** as the factorial word.

To prove this, write `[a]` for a coset, and let `u,w` range over `F_p^*/K`. If `t in K` is not 1, character orthogonality and the Weil bound for the three distinct linear factors `z`, `z-1`, `tz-1` imply, uniformly in all three prescribed cosets `u,a,b`,

\[
 \#\{z:[z]=u,\ [z-1]=a,\ [tz-1]=b\}
 =\frac{p-3}{D^3}+O(2\sqrt p+3).                           \tag{16}
\]

The absolute error is at most `2 sqrt(p)+3`: each nonprincipal character product has a nonzero exponent at one of the three distinct roots, and the three exceptional zero arguments cost at most 3. Under (15) this count is positive.

Set `alpha(u,w)=lambda_(uw)/lambda_w`. If `alpha(u,w_1)!=alpha(u,w_2)`, choose `t=alpha(u,w_1)/alpha(u,w_2)` and apply (16) with `a=w_1^(-1)`, `b=w_2^(-1)`. It gives `z` for which `x=(z-1)^(-1)` and `y=(tz-1)^(-1)` are distinct valid lag-one starts, and

\[
 \frac{v(x+1)}{v(x)}=z\alpha(u,w_1)
 =tz\alpha(u,w_2)=\frac{v(y+1)}{v(y)},
\]

contradicting lag-one Costas. Thus `alpha(u,w)` is independent of `w`; setting `w=K` and using `lambda_K=1` gives `lambda_(uw)=lambda_u lambda_w`. The resulting `v` is a multiplicative permutation of the cyclic group `F_p^*`, hence a power automorphism, proving the claim.

For the low-order diagonal one may take `K=(F_p^*)^d` itself, not merely the smaller generated subgroup, and choose `p` large enough for (15). Thus any attempt to change image density within these equivariant, coset-preserving deformations necessarily breaks an actual lag-one Costas property. This rigidity is specific to the deformation ansatz; it does not prove that every word satisfying the multiplication identities has this form, or determine the image of factorials. Indeed, at `p=13` the multiplier permutation `(1,2,3,9,8,6,7,5,4,10,11,12)` has exact Wilson and duplication with the true constant `f(6)=5`, lag-one Costas, and all `c_h<=h`, but its prefix image has size 8 instead of the factorial image's 9. It fails lag-two Costas. This is again only a finite example.

### 5b. Zero-density model retaining the exact quotient tensors

**Proposition.** There are primes `p_B` and words `x_0,...,x_(p_B-1) in F_(p_B)^*`, with `B->infinity`, having all the following properties:

1. `ord_(p_B)(2)/p_B->0`, `x_0=x_1=1`, `x_m=f(m)`, and `x_n x_(q-n)=(-1)^(n+1)` for every `0<=n<=q`.
2. For every `2<=k<=B`, `x` satisfies exactly (1), with `C_k` replaced by `prod_a x_(t_a)`.
3. Put `d=2^B` and `H=(F_p^*)^d`. Every `k<=B` lies in `H`, and `x_n H=f(n)H` for **every** `n`. Consequently all the growing-quotient k-wise distribution and product-surface facts in section 3 hold for `x` just as for the real factorial word. Every character of order at most `B` also has exactly the same value on `x_n` as on `f(n)`, at every index.
4. `|{x_1,...,x_q}|/p->0`.

In particular, the duplication identity, the exact ratio moments (3)--(4), and the equality-event identities (8) hold for this word as well. It need not satisfy the true factorial increment ordering or its singleton gap bounds.

**Construction.** Let `S` be the rational primes at most `B`, set `d=2^B`, and choose an odd prime `L>B`. Let

\[
 F_0=\mathbb Q(\zeta_d,\{r^{1/d}:r\in S\}),\quad
 F=\mathbb Q(\zeta_L),\quad
 E=F(\{r^{1/L}:r\in S\}).
\]

`F_0/Q` is a finite Galois 2-extension, unramified at `L`. The classes of the `r` are independent in `F^*/F^{*L}`, by valuations at primes above the distinct `r`; hence `Gal(E/F)=(Z/LZ)^|S|`. At a prime of `F` above `r in S`, the extension generated by `r^(1/L)` is totally ramified, while the extensions generated by the other roots are unramified (their defining polynomial discriminants are units). Therefore inertia at the primes over `S` generates `Gal(E/F)`.

Since `F/Q` is totally ramified at `L`, `F intersect F_0=Q`. The degrees of `E/F` and `FF_0/F` are coprime, so their Galois groups form a direct product. Any cyclic degree-`L` subextension of `EF_0/F` factors through `E`, because the other direct factor is a 2-group; every nontrivial such subextension ramifies at some prime over `S`. In contrast, `F(zeta_(L^2))/F` is unramified outside `L`; consequently its intersection with `EF_0` is `F`. Glue the identity on `EF_0` with the automorphism `zeta_(L^2) -> zeta_(L^2)^(1+L)`. Chebotarev supplies infinitely many unramified rational primes with this Frobenius class. For such `p`,

\[
 p\equiv1+L\pmod{L^2},\quad
 r\in(F_p^*)^L\cap(F_p^*)^d\ (r\in S).
\]

Thus `v_L(q)=1`, and for `2<=k<=B`, `ord_p(k)|q/L`, so none of these orders is divisible by `L`. Put

\[
 M=\operatorname{lcm}\bigl(d,\operatorname{lcm}(1,...,B),
            \operatorname{ord}_p(2),...,\operatorname{ord}_p(B)\bigr).
\]

`L` does not divide `M`; choose `s=0 (mod L)` and `s=1 (mod M)` by CRT, and set `x_n=f(n)^s`. Since `s` is odd, Wilson reflection and the endpoints are preserved. Also `s=1 mod 4` and `f(m)^4=1` by Wilson, so `x_m=f(m)`: duplication has the identical base constant. Since `k^(s-1)=1`, raising (1) to the `s`th power gives exactly the same factor `k^(-kn)` for every `k<=B`. Since `s=1 mod d` and modulo every integer at most `B`, property 3 follows. Since `L|s`, all values `x_n` lie in the subgroup `(F_p^*)^L`, of size `q/L`.

For each fixed `B` the Chebotarev set has positive density; choose `p_B` arbitrarily large so that the relative error in (7) is at most `1/B` simultaneously for `2<=k<=B`, and choose the `p_B` increasing. Also choose `L=L_B->infinity`. This proves the proposition. □

The precise failure of this model is important: `x_n/x_(n-1)=n^s` is not a permutation of `F_p^*`. Its kernel has at least `L` elements, so among indices `1,...,q` it has at least `L-1` adjacent equalities, whereas genuine factorials have none. A character of order `L` is identically 1 on the entire synthetic word and violates known uniform factorial character cancellation. Thus the construction shows insufficiency of the displayed multiplication/quotient data, **not** insufficiency after adding every true factorial estimate.

If `C_2(x)` is the usual number of equal index pairs, Cauchy also gives `C_2(x)>=(L-1)q/2`. Hence the real-word quotient tensor and exact ratio moments can coexist in this model with a wildly non-Poisson singleton second moment.

## 6. A concrete, explicitly conditional route to the support limit

Let `r(a)=#{1<=n<=q:f(n)=a}` and `C_j=sum_a binom(r(a),j)`. If for every fixed `j>=2` one could prove

\[
 C_j=q/j!+o(p),                                               \tag{10}
\]

then Bonferroni's even/odd truncations yield `|A|/p->1-1/e`. No uniform control of the moment tail is needed for this implication: first take `p->infinity` for each fixed truncation, then increase the truncation. The moment assertions (10) are **unproved** and stronger than the support conjecture; they are not consequences of (1)--(9).

Here is a quotient-sensitive version spelling out the missing microscopic scale. Choose an index-`d` subgroup `H` with `b=|H|=q/d->infinity` and quotient counts `N_c=#{n:f(n)H=c}` satisfying `N_c=b(1+o(1))` uniformly. This balance follows from (5) on the selected slowly growing quotient, and also holds for the fixed square/nonsquare quotient for all odd primes. A sufficient, unproved estimate for each fixed `j>=2` is

\[
 \sum_{c}\ \sum_{\substack{n_1<\cdots<n_j\\ f(n_i)H=c}}
 \left({\bf1}_{f(n_1)=\cdots=f(n_j)}-b^{1-j}\right)=o(p). \tag{11}
\]

Indeed, the sum is `C_j-b^(1-j) sum_c binom(N_c,j)`, and uniform balance makes the second term `q/j!+o(p)`. This is a rearranged factorial-moment target, not a theorem or an automatic consequence of quotient mixing. A proof only along a selected Chebotarev subsequence would not prove the all-prime limit in the Spec.

The missing `j=2` input can be written as a genuinely collective high-frequency estimate. Let `S_chi=sum_(n=1)^q chi(f(n))` and `H^perp` be the `d` characters trivial on `H`. Fourier orthogonality gives the **exact** identity

\[
 C_2-\frac1b\sum_c{N_c\choose2}
 =\frac{1}{2q}\sum_{\chi\notin H^\perp}|S_\chi|^2
   -\frac{q-d}{2}.                                           \tag{12}
\]

Thus the desired second-moment discrepancy is exactly

\[
 \sum_{\chi\notin H^\perp}|S_\chi|^2
 =q(q-d)+o(p^2).                                              \tag{13}
\]

This asks for a sharp aggregate over nearly all characters, not cancellation for each fixed character. The standard global bound `C_2=O(p^(3/2))` is far too weak. For `j>=3`, one needs genuinely higher joint character moments; for example

\[
 \sum_a r(a)^3=q^{-2}\sum_{\chi,\psi}
       S_\chi S_\psi S_{\overline{\chi\psi}}
 =q+6C_2+6C_3.                                                \tag{14}
\]

The perfect aligned correlations in (3)--(8) do not estimate the unrestricted sums in (12)--(14). The synthetic model has the same quotient word but large order-`L` Fourier modes, illustrating this gap.

For an actual fixed-epsilon disproof one would need, for example, `C_2 <= (1/e-epsilon)p` along infinitely many primes, or `C_2-C_3 >= (1/e+epsilon)p` along infinitely many primes: pointwise `C_2-C_3 <= q-|A| <= C_2`. Neither estimate is proved here.

## 7. Numerical checks and references

`Submission/check_gauss_factorial.py` independently checks the formulas, ratio multiplicities, singleton energies, aligned gap bounds, the finite synthetic examples, and the rigidity lemma at `p=401`. At `p=65537`, `ord_p(2)=32`, `omega=16`, and the ratio word has just 16 values, each repeated 2048 times; (4) is 67,108,864. Nevertheless the actual factorial image has 41,547 values, ratio `0.633947...`, close to `1-1/e=0.632120...`; `C_2/p=0.497871...`. This is only one numerical example, not asymptotic evidence or a proof.

For standard character-sum machinery and related factorial/binomial problems see Garaev--Luca--Shparlinski, *Character sums and congruences with n!*, arXiv:math/0403422; for the status of the support problem see Grebennikov--Sagdeev--Semchankau--Vasilevskii, *On the sequence n! mod p*, arXiv:2204.01153. Chebotarev, Kummer theory, and the Weil bound are used as standard theorems. `Submission/Spec.lean` was not modified.
