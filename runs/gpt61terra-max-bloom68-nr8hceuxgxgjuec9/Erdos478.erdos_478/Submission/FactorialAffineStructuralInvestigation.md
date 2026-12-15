# Actual factorial recurrences, affine alignments, and Wilson symmetry

## Outcome

No identity was found that proves a positive-proportion deficit for the actual factorials, and no contradiction with `1-1/e` was found. The first theorem below does give an elementary, uniform **actual-factorial** obstruction to any explanation based on one affine index map, including maps whose coefficients vary with `p`. It does not control the aggregation over many maps. The exact Wilson, gap, and duplication identities give further structure but do not alone determine image density. No novelty claim about the literature is made for the affine bound.

Throughout, `p` is an odd prime, `q=p-1`, `f(n)=n! mod p` for the least representatives `0<=n<=q`, and

\[
 A=\{f(n):1\le n\le q\},\qquad D=q-|A|.
\]

Inserting index 0 does not change `A`, since `f(0)=f(1)=1`. The number `D` is both the number of omitted nonzero residues and the number of nonfinal indices in factorial fibers. All actual-factorial computations below use the numeric order `1,2,...,q` for the multipliers, not a random permutation.

## 1. Uniform affine index theorem

**Theorem.** Let `f(x)` for `x in F_p` mean `f(n)` at the unique least representative `n` of `x`. For all `a,b in F_p`, except the identity `(a,b)=(1,0)`,

\[
 \#\{n\in\mathbb F_p:f(n)=f(an+b)\}\ll p^{5/6},          \tag{1}
\]

with an absolute implied constant. If the slope `a` is the reduction of a fixed rational `u/v`, with fixed integers `u,v`, `v!=0`, then the stronger bound

\[
 \#\{n:f(n)=f(an+b)\}\ll_{u,v}p^{2/3}                   \tag{2}
\]

holds uniformly in the intercept `b=b(p)`, again apart from the identity. The theorem includes constant maps `a=0`. In particular, no single nonidentity affine map can align a positive proportion of actual factorial values. This does not say that a union of many different affine maps cannot account for a positive proportion of collisions.

**Proof.** Choose integers `u`, `v>0` with `u=av (mod p)`, `v<p`, and set `M=v+|u|`. For a prescribed fixed rational slope use its fixed numerator and denominator, after changing both signs if needed. For arbitrary nonzero `a`, the `L+1` residues `0,a,...,La` with `L=ceil(sqrt(p))` have two least representatives within distance at most `(p-1)/L`. Their difference gives `1<=v<=L` and `|u|<=sqrt(p)`; hence `M<=2 sqrt(p)+O(1)`. For `a=0` use `(u,v)=(0,1)`.

Parametrize `n=vt mod p` and `an+b=ut+b mod p` by `0<=t<p`. Partition this interval into at most `M+1` subintervals on which the two least representatives have integer slopes `v` and `u`, without wraparound. Put

\[
 P_k(z)=\prod_{j=1}^k(z+j),\qquad Q_k(z)=\prod_{j=0}^{k-1}(z-j).
\]

If `t` and `t+d` are both matching solutions in the same subinterval, the actual factorial recurrence gives, respectively for `u>0`, `u=0`, or `u<0`,

\[
\begin{aligned}
 P_{vd}(vt)-P_{ud}(ut+b)&=0,\\
 P_{vd}(vt)-1&=0,\\
 P_{vd}(vt)Q_{|u|d}(ut+b)-1&=0.                          \tag{3}
\end{aligned}
\]

Each is a nonzero polynomial in `t` of degree at most `Md`, provided `Md<p`. In the first case, different `u,v` give different degrees; if `u=v`, nonidentity means `b!=0`, and the leading surviving coefficient is `-vd*b*v^(vd-1)`, nonzero when `vd<p`. The other cases have nonzero leading terms. The same polynomial works in every partition interval, because wrap numbers disappear modulo `p`.

Take `D0=floor((p/M)^(1/3))`; for the stated choices of `M` and large `p`, `M D0<p`. List the matching `t` values in each interval. Their consecutive gaps greater than `D0` are disjoint and number at most `p/(D0+1)`. For a gap `d<=D0`, (3) bounds its possible starts by `Md`. There is at most one first match per partition interval. Consequently

\[
 \#\text{matches}\le M+1+\frac p{D_0+1}
    +M\sum_{d=1}^{D_0}d
 \ll M+M^{1/3}p^{2/3}.                                    \tag{4}
\]

Substitution of the two choices of `M` gives (1)--(2). Small primes are absorbed in the constants. □

This proof uses the actual increasing factorial order on both nonwrapping intervals. It does not extend as written to a genuine Möbius map with a variable denominator: a short change of its input can change its least-representative output by order `p`.

## 2. Exact Wilson and gap identities

Wilson gives, for every `0<=n<=q`,

\[
 f(n)f(q-n)=(-1)^{n+1}.                                   \tag{5}
\]

Let `e(x)` and `o(x)` count `f(n)=x` over even and odd `n`, respectively, in the **inclusive** range `0,...,q`. Reflection preserves parity, so

\[
 e(x)=e(-x^{-1}),\qquad o(x)=o(x^{-1}).                    \tag{6}
\]

Thus for `E={x:e(x)>0}` and `O={x:o(x)>0}`,

\[
 |E\cap O|=|E\cap(-O)|,\qquad
 \sum_x e(x)o(x)=\sum_x e(x)o(-x).                         \tag{7}
\]

More strongly, the multisets `(e(x),o(x))` and `(e(x),o(-x))` are identical under `x -> -1/x`. With `r(x)=#{1<=n<=q:f(n)=x}`, the following exact signature remains valid after removing index 0:

\[
 r(x)+r(-x)=r(x^{-1})+r(-x^{-1}).                          \tag{8}
\]

These are correlations between multiplicities, not independence of four value counts. They are compatible with Wilson-paired Poisson marginal occupancy.

For every positive gap `d< p`, define

\[
 H_\pm(d)=\#\{0\le n\le q-d:f(n+d)=\pm f(n)\}.
\]

The reflection `n -> q-d-n` sends the gap product to `(-1)^d` times itself. Hence **for each odd `d`**, `H_+(d)=H_-(d)`. The range must include `n=0` for this equality without boundary corrections.

The actual equality at gap `d` is exactly

\[
 \prod_{j=1}^d(n+j)-1=0.                                  \tag{9}
\]

This is a nonzero polynomial of degree `d`; it has at most `d` roots. Thus gaps at most `K` supply at most `K(K+1)/2` collision pairs, which is `o(p)` for `K=o(sqrt(p))`. A gap-spacing argument also gives `max_x #{n:f(n)=x} = O(p^(2/3))`. Direct reflection equality in (5) requires `f(n)^2=(-1)^(n+1)`, so it involves at most four fixed values and is itself only `O(p^(2/3))`.

For `p>5`, the gap-two polynomial `X^2+3X+1` has exactly `1+(5/p)` roots. If `(5/p)=1`, those two distinct starting indices are both different from 1, while `1!=(p-2)!=1`; hence `|A|<=p-4`. If also `p=3 mod 4`, then `((p-1)/2)!=+/-1` supplies another distinct nonfinal index, and `|A|<=p-5`. These are genuine but only constant-size deficits.

## 3. Multiplicative/binomial structure and its limits

Writing `m=(p-1)/2`, the actual factorials obey the exact duplication identity

\[
 f(n)f(m+n)=f(m)4^{-n}f(2n)\qquad(0\le n\le m).           \tag{10}
\]

Indeed `(m+j)=(2j-1)/2` in the field. Let `w=ord_p(4)`, which divides `m`. The derived ratio `f(n)f(m+n)/f(2n)` assumes each of `w` values exactly `m/w` times for `1<=n<=m`; this produces exactly `m^2/w` ordered six-factor identities. But equality of these derived ratios does not imply an equality of any two factorial values. For example, in the **actual numeric factorial order** at `p=73`, `m!=27`, `ord_73(4)=9`, and

\[
 (f(1),f(37),f(2))=(1,50,2),\quad
 (f(10),f(46),f(20))=(43,67,51).
\]

The six values are distinct, yet both ratios are 25. Thus even many exact multiplication-formula coincidences do not automatically give image repetitions.

For a complementary Pascal identity, put `d=q-L`. For `0<=n<=L`,

\[
 \frac{f(n+d)}{f(n)}=
 \frac{(-1)^{L-n+1}}{f(L)}\binom Ln.                       \tag{11}
\]

A long-gap collision therefore asks for a signed binomial coefficient to equal the **specific target** `L!`; binomial symmetry alone does not force this target.

The adjacency ratios `f(n)/f(n-1)=n` give `A/A=F_p^*`, but this is automatically true for *any* subset of `F_p^*` of size greater than `(p-1)/2`, by intersecting `A` with `tA`. Product-set coverage has the same threshold. Such set coverage cannot distinguish `1-1/e` from a density near one.

The directed adjacent pairs `(f(n-1),f(n))` are distinct because their ratios recover `n`. Thus, for a uniform index `N in {1,...,q}`, their joint entropy is exactly `log q`, yielding only `|A|>=sqrt(q)`. Similarly, `q-1` nonloop edges imply `|A|(|A|-1)>=q-1`. These graph/entropy implications are lower support bounds, not upper bounds. The actual-order incidence bound `|A| >> p^(8/15)` is stronger but still sublinear.

The actual numerical ordering carries stronger information. If `r_i=i`, then for each nonzero lag `d` the quantities

\[
 r_{i+d}/r_i=1+d/i
\]

are distinct for valid `i` (the full-lag Costas property). Also

\[
 f(n+1)f(n-1)=f(n)^2+f(n)f(n-1).                         \tag{12}
\]

With `f(0)=f(1)=1` and nonzero terms, (12) is equivalent to the full ordered recurrence, since consecutive ratios increase by one. The synthetic model below deliberately fails this stronger arithmetic.

## 4. Exact near-injective model for the weaker constraints

This construction is already recorded in `Submission/ModularCostasInvestigation.md`; it is included here to make the failure mechanism explicit. It is **not** the factorial sequence.

Take any odd integer `h>=3`, put `m=4h`, and let `c(k)` be the representative of `k mod h` in `[-(h-1)/2,(h-1)/2]`. In `Z/mZ` set `S_0=0`, and for `0<=k<h` put

\[
 S_{2k+1}=[c(k)]_{2h},\qquad
 S_{2k+2}=h-c(k+1)+2h\,\mathbf1_{c(k+1)<0},              \tag{13}
\]

where `[ ]_{2h}` is the representative in `0,...,2h-1`. Set `S_m=2h` and `S_{m-i}=(i+1)2h-S_i` for `1<=i<2h`. The midpoint is `S_{2h}=h`. With `v_i=S_i-S_{i-1}`, the first half increments modulo `2h` form a transversal: the even-index increments give the nonzero even residues and `h`, while the odd-index increments give 0 and the remaining odd residues. Reflection supplies `v_{m+1-i}=v_i+2h`, so all `m` increments are distinct.

An orbit count in (13) shows that the only repeated prefix among `S_1,...,S_m` is `S_1=S_{m-1}=0`, and the only missing group value is `3h`. Therefore

\[
 |\{S_1,...,S_m\}|=m-1,\quad C_2=1,
 \quad c_d\le1\le d\quad(d\ge1).                          \tag{14}
\]

For every prime `p=4h+1=5 mod 8`, let `g` be primitive and define `x_i=g^{S_i}`. Then `x_0=x_1=1`, the ratios `x_i/x_(i-1)` are a permutation of `F_p^*`, and the **exact** Wilson pairing `x_i x_(p-1-i)=(-1)^(i+1)` holds. All actual zero-target fixed-gap degree bounds hold too, but the support is `p-2`, with normalized density tending to 1. In addition, the inclusive even- and odd-index images intersect only in `1`. Dirichlet gives infinitely many such primes.

This does not satisfy the actual numerical multiplier order or full-lag Costas: `v_h=-1`, `v_(h+1)=-h`, `v_(h+2)=2h+1`, so consecutive lag-one differences coincide. Consequently it refutes a deduction from Wilson + permutation + zero-target gap bounds, not a deduction that genuinely uses all of (12).

A related moment warning: even `C_2~p/2` and (8) would not alone imply a positive support deficit. On `F_p^*`, take one generic four-element orbit under sign and inversion, assign all four multiplicity `t=floor(sqrt(q)/2)`, assign multiplicity zero on `t-1` other complete generic orbits, and multiplicity one elsewhere. This artificial count vector has total mass `q`, obeys (8), has maximum multiplicity `O(sqrt(p))`, pair count `C_2~q/2`, and support `q-O(sqrt(q))`. It is not claimed to arise from a factorial path.

## 5. Targeted parity and index-map experiment

The targeted support-level conjecture is `|E intersect O|/p -> (1-exp(-1/2))^2 = 0.15481812...`. It would give a positive repetition deficit, because `D>=|E intersect O|-1`; it would **not** contradict `1-1/e`. It remains unproved. A Wilson model makes the conjecture plausible: keep the actual deterministic endpoints and midpoint, independently sample uniform representatives at indices `2,...,m-1`, and set each mirror using (5). For generic target values, the even and odd hits are independent, with probabilities tending to `1-exp(-1/2)` each. Bounded differences give `O(p)` variance. The same model has expected image `q(1-e^-1)+O(1)` and concentration at `1-1/e`; it does not satisfy the true recurrence.

The table computes true factorials in increasing numeric order. The four maximum columns count **off-diagonal** matches `n!=phi(n)` among inclusive indices `0,...,p-1`, maximizing over all intercepts `b`. The reciprocal family excludes its pole `n=0`. The first three families are `phi(n)=n+b`, `-n+b`, and `(2/3)n+b`; the last is `n^(-1)+b`. Thus the experiment tests a specified parity-overlap mechanism and specified affine/non-affine alignments, rather than a blind search.

| p | `|A|/p` | `|E cap O|/p` | max shift | max reflection | max slope 2/3 | max reciprocal+shift |
|---:|---:|---:|---:|---:|---:|---:|
| 101 | 0.633663 | 0.188119 | 4 | 4 | 4 | 3 |
| 1009 | 0.609514 | 0.142716 | 7 | 8 | 5 | 6 |
| 10007 | 0.634356 | 0.152094 | 12 | 10 | 7 | 7 |
| 100003 | 0.632411 | 0.154735 | 10 | 16 | 8 | 7 |
| 1000003 | 0.632281 | 0.154665 | 14 | 12 | 9 | 8 |

These finite data prove no limiting behavior. The reciprocal-family column has **no** claimed analogue of theorem (1).

## 6. A qualitative density-one actual deficit

The following previously recorded result is sublinear, and uses Chebotarev; see `Submission/DensityOneDeficit.md` for stronger quantitative variants and references. For every fixed `M`, the primes with `D<=M` have density zero. In particular `D -> infinity` in prime density, not necessarily for every prime and not at any proved positive fraction of `p`.

A short proof: `F_d(X)=prod_(j=1)^d(X+j)-1` is irreducible over `Q`. Otherwise monic integer factors `G,H` satisfy `G(-j)H(-j)=-1`, so `G+H` vanishes at `d` points despite degree `<d`, impossible. Different degrees have nonzero resultants. For any finite collection of distinct prime degrees `ell`, outside finitely many primes all roots of these polynomials are distinct valid nonfinal starts, hence `D>=sum rho_ell`, where `rho_ell` is the number of roots modulo `p`.

Chebotarev and orbit counting give `avg rho_ell=1`. For distinct prime degrees `ell,r`, the joint Galois action on the `ell*r` root pairs is transitive: every orbit has size divisible by both coprime degrees, so `avg rho_ell rho_r=1` without any assumption that splitting fields are independent. Consequently `T_H=sum_(ell<=H) rho_ell/ell` has mean `mu_H=sum_(ell<=H)1/ell` and variance at most `mu_H`, since `rho_ell<=ell`. For fixed `M` and `mu_H>M`, Chebyshev bounds the upper prime density of `D<=M` by `mu_H/(mu_H-M)^2`, which tends to zero as `H->infinity`.

## Verification and scope

`Submission/check_factorial_affine_structures.cpp` reproduces the table and verifies the Wilson and multiplicity identities for each displayed prime. `Submission/check_affine_spacing_proof.py` independently checks 41,544 nonidentity affine maps at small primes and 3,069 short-gap polynomial implications used in the proof. The `p=73` duplication example, the near-injective model, the parity identities, and the gap-two consequences were checked separately. These finite checks do not replace the proofs. `Submission/Spec.lean` was not modified.
