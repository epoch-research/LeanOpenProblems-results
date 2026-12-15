# Erdős 478: an incidence bound, exact joint-collision constraints, and limitations

## Scope

The Erdős density limit is **not proved or disproved** here. The first result below gives an unconditional power improvement over the square-root lower bound stated in the cited 2024 factorial paper, assuming the standard Stevens--de Zeeuw incidence theorem. I have not verified whether this consequence already appears elsewhere. It is still only a sublinear lower bound. Separately, `Submission/DensityOneDeficit.md` proves an unconditional growing collision deficit for a density-one set of primes, and a stronger density-one result under GRH; neither is pointwise in all primes or linear. The resultant and character results below do not establish the needed collision-moment asymptotics or the block discrepancy.

No change was made to `Submission/Spec.lean`.

Write `q=p-1`, `f_n=n! mod p`,

\[
 A_p=\{f_n:1\le n\le q\},\quad r(a)=\#\{n: f_n=a\},\quad
 C_j=\sum_{a\in\mathbb F_p^*}\binom{r(a)}j,\quad D_p=q-|A_p|.
\]

## 1. Power-growth bound from three consecutive factorials

**Proposition.** There is an absolute constant `c>0` such that, for every prime `p` and every interval of `N` consecutive indices contained in `[0,p-1]`,

\[
 \#\{n!\pmod p:n\text{ in the interval}\}\ge cN^{8/15}.
 \tag{1}
\]

In particular `|A_p| ≫ p^(8/15)` for every prime. This uses the actual arithmetic ordering, not just that the multipliers form a permutation.

**Incidence lemma and proof.** Let `B⊂F_p^*`, `k=|B|`, `S=B^{-1}`, and `α≠0`. If `k^3≤c_0 p^2` for a sufficiently small absolute `c_0`, then

\[
 T_\alpha(B):=\#\{(b,x)\in B\times S:b^2x+\alpha b\in B\}
 \ll k^{15/8}.                                             \tag{2}
\]

Indeed, let `R(z)` count the representations `z=b²x+αb`. Cauchy gives

\[
 T_\alpha(B)^2\le k\sum_z R(z)^2.                           \tag{3}
\]

For fixed `b,c∈B`, the equation `b²x+αb=c²y+αc` is the line

\[
 y=(b/c)^2x+\alpha(b-c)/c^2,\qquad (x,y)\in S\times S.
\]

The diagonal `b=c` gives exactly `k²` solutions. Each other line is produced by **at most two** ordered pairs: its intercept is nonzero; after choosing one of the at most two roots `t=b/c` of its slope, `c=α(t-1)/intercept` is determined. Thus the set `L` of non-diagonal lines has

\[
 k(k-1)/2\le |L|\le k(k-1),\qquad
 \sum_zR(z)^2\le k^2+2I(S\times S,L).                        \tag{4}
\]

The Cartesian-product incidence theorem of Stevens--de Zeeuw (`/corpus/src/1609.06284/1609.06284.tex`, theorem labelled `thm:cartszemtrot`) says that, for `|U|=|V|=k`, `|L|=M`, with `k³≤M³` and `kM≪p²`,

\[
 I(U\times V,L)\ll k^{3/4}k^{1/2}M^{3/4}+M.
\]

For `k≥3`, (4) has `M≈k²` and meets both hypotheses under `k³≤c_0p²`. Consequently `I≪k^(11/4)`, `∑R(z)²≪k^(11/4)`, and (3) yields (2). The finitely small `k` cases are absorbed in the constant.

For (1), take `B` to be the image of the interval. For every interior index `n`, define

\[
 b=n!,\quad x=1/(n-1)!;\qquad bx=n,\quad b^2x+b=(n+1)!.
\]

Both `b` and `(n+1)!` lie in `B` and `x∈S`. The pairs `(b,x)` for distinct interior `n` are distinct because their product is `n`. Thus `N-2≤T_1(B)`. If `k³≤c_0p²`, (2) proves (1); otherwise `k≫p^(2/3)≥N^(8/15)` since `N≤p`. The small-`N` cases are trivial. □

The lemma extends to product sequences whose consecutive multipliers form any nonconstant arithmetic progression: replace `α=1` by the common difference. This distinction matters: the argument is not valid for an arbitrary permutation of multipliers.

**What this does not prove.** `p^(8/15)=o(p)`. A lower bound for support alone gives no upper bound on `C_2` and does not give positive density, let alone `1-1/e`.

## 2. Exact joint collisions and resultants

Put

\[
 P_h(X)=\prod_{i=1}^{h}(X+i),\qquad F_h(X)=P_h(X)-1.
\]

If `0≤n<n+h<p`, then `f_n=f_{n+h}` iff `F_h(n)=0`. Conversely, for `h<p`, every field root of `F_h` has its least representative in `[0,p-h-1]`: outside this range one of the factors in `P_h` is zero. Thus this is an exact natural-order equality, not an additive-equidistribution proxy.

### 2a. Coprimality and a uniform all-prime no-triple range

Each `F_d` is irreducible over `Q`: if `F_d=GH` with monic nonconstant `G,H∈Z[X]`, then `G(-i)H(-i)=-1` for every `1≤i≤d`. Hence `G(-i)+H(-i)=0` at `d` distinct points, forcing `G+H=0` despite both factors being monic. Different degrees therefore have nonzero integral resultants

\[
 R_{d,e}:=\operatorname{Res}(F_d,F_e)\ne0\qquad(d<e).
\]

For `1≤d<e≤H`,

\[
 |R_{d,e}|\le 2^d(2H+1)^{d(e-d)}
 \le 2^H(2H+1)^{H^2/4}.                                  \tag{5}
\]

To see this, every complex root `α` of `F_d` obeys `|α|≤d+1`: otherwise all `|α+i|>1`. Since `P_d(α)=1`,

\[
 F_e(α)=P_{e-d}(α+d)-1,
\]

whose modulus is at most `2(2H+1)^(e-d)`. Multiply over the `d` roots.

Consequently, if `p>2^H(2H+1)^(H²/4)`, all the `F_d`, `1≤d≤H`, have pairwise disjoint root sets modulo `p`. In particular there are **no three** equal factorial residues at indices `n_1<n_2<n_3` with `n_3-n_1≤H`. Taking

\[
 H=\left\lfloor\sqrt{\log p/\log\log p}\right\rfloor
\]

works for all sufficiently large primes. This statement is pointwise in `p` and includes the exact singleton congruence.

If in addition `p>(H+1)!+1`, every root of `F_d`, `2≤d≤H`, is a valid start at least `2`. Distinct roots give distinct nonfinal indices; index `1` is also nonfinal because `1!=(p-2)!`. Hence

\[
 D_p\ge 1+\sum_{d=2}^H\rho_d(p),\quad
 \rho_d(p):=\#\{x\in\mathbb F_p:F_d(x)=0\}.               \tag{6}
\]

The hypotheses in (6) are important. In general roots from different gaps can coincide: `R_(3,5)=-101` and `18!≡21!≡23!≡26 (mod 101)`. Moreover, at `p=23`, the total root count for odd gaps `3,5,...,21` is 8 while `p-|A_p|=7`. Thus simply summing root counts as distinct missed values is false without a disjointness or overlap correction.

### 2b. Almost all primes: power-size no-triple range

For `2≤H<X`, the number of primes `X<p≤2X` for which a triple of equal factorials has span at most `H` is

\[
 \ll \frac{H^4\log(2H)}{\log X}.                           \tag{7}
\]

Indeed, such a prime divides some `R_(d,e)`, and (5) bounds the sum of the logarithms of the `O(H²)` nonzero resultants by `O(H⁴ log(2H))`. Each prime in the interval contributes at least `log X` to that sum.

Thus, for each fixed `0<ε<1/4`, all but `O_ε(X^(1-4ε))` primes `p≤X` have **no triple of equal factorials with span at most `p^(1/4-ε)`**. More sharply, for any fixed `A>1/4`, the same conclusion holds for span `p^(1/4)/(log p)^A` for a density-one set of primes. These are unconditional, but not pointwise in every prime.

Even the stronger result has limited relevance to the desired moments: the number of pair collisions with gap at most `H` is at most `H(H+1)/2`, so for `H=o(sqrt(p))` these gaps contribute only `o(p)` to `C_2` regardless of any triple statement. The long gaps remain uncontrolled.

### 2c. Prime averaging and a safe overlap correction

For each fixed `d`, irreducibility and the prime ideal theorem give `average_{p≤X} ρ_d(p)→1`. This does not control `d` growing with `p`, and a prime average is not a theorem for each prime.

For a growing `H<p`, an exact safe lower bound is

\[
 D_p\ge \sum_{d=2}^{H}\rho_d(p)
 -\sum_{d=2}^{H}{\bf1}_{p\mid(d!-1)}
 -\sum_{2\le d<e\le H}\nu_{d,e}(p),                       \tag{8}
\]

where `ν_(d,e)` is the number of common roots of `F_d,F_e`. The boundary term removes start `0`; the last term follows from `1_{t≥1}≥t-binomial(t,2)` at each start. Modulo `F_d`, `F_e=F_(e-d)(X+d)`, so

\[
 \nu_{d,e}(p)\le\min(d,e-d),\qquad \nu_{d,e}(p)>0\Rightarrow p\mid R_{d,e}.
\]

Thus over `X<p≤2X` the two losses in (8) are at most

\[
 O\!\left(\frac{H^2\log(2H)}{\log X}\right),\qquad
 O\!\left(\frac{H^5\log(2H)}{\log X}\right),              \tag{9}
\]

respectively.

There is also an **unconditional dyadic average**, on the same iterated-log scale as Klurman--Munsch's prior average theorem, with overlaps and the boundary handled explicitly:

\[
 \liminf_{X\to\infty}
 \frac{\log\log\log X}{\log\log X}\,
 \frac{1}{\pi(2X)-\pi(X)}\sum_{X<p\le2X}D_p\ge1.          \tag{9a}
\]

To prove (9a), fix `0<c<1` and take `H=⌊c log log X/log log log X⌋`. The resultant and factorial bounds in §2a are `exp(o(log X))`, so (6) holds for every `p∈(X,2X]` when `X` is large. For `K_d=Q(α_d)`, the root bound `|α|≤d+1` gives the explicit discriminant estimate

\[
 \log|\operatorname{disc}K_d|
 \le d(d-1)\log(2d+2).
\]

Consequently both `d^d` and `|disc K_d|^(1/d)` are at most `(log X)^(c+o(1))` uniformly for `d≤H`. The effective prime-ideal theorem and Stark's exceptional-zero bound stated in §5 of `Submission/DensityOneDeficit.md` therefore give, uniformly in `d≤H`,

\[
 \frac{1}{\pi(2X)-\pi(X)}\sum_{X<p\le2X}\rho_d(p)
 =1+O_A((\log X)^{-A})
\]

for every fixed `A`. Here all polynomial discriminants are `<X` and higher-degree prime ideals are negligible. Summing (6) proves the lower bound with `c` in place of `1`; let `c→1`. This is an average over primes, not an all-prime or linear estimate. No novelty beyond the checked sources is claimed.

As a consistency check on the published conditional averaging route, assume GRH for the Dedekind zeta functions of `K_d=Q(α_d)` with `F_d(α_d)=0`, and for `ζ_Q`. The following estimate uses `log|disc K_d|≪d²log(2d)` and accounts for the bad primes using the polynomial discriminant. For uniformity in this range one may apply the all-`x` GRH prime-ideal bound in Grenié--Molteni (`/corpus/src/1709.07609/1709.07609.tex`, Corollary 1.2 with the trivial extension; it follows by partial summation from their Theorem 1.1). A prime-counting theorem stated only for a restricted discriminant range is not sufficient here:

\[
 \sum_{d=2}^H\sum_{X<p\le2X}\rho_d(p)
 =(H-1)(\pi(2X)-\pi(X))
 +O\!\left(\sqrt X\{H^3\log(2H)+H^2\log X\}
          +\frac{H^4\log(2H)}{\log X}\right).             \tag{10}
\]

Combining (8)--(10) and taking `H=c X^(1/4)/log X` for a sufficiently small absolute `c` recovers the conditional dyadic-average lower bound `average D_p≫X^(1/4)/log X`, with overlap explicitly handled. This reproduces the scale in Klurman--Munsch, not a new density result; it assumes GRH and gives neither a bound for arbitrary primes nor a linear deficit.

**Monodromy warning.** For even `d`, `P_d(-d-1-X)=P_d(X)`. Hence, apart from primes dividing a fixed nonzero integer depending on `d`, `ρ_d(p)` is even. It cannot have a Poisson(1) distribution over primes, even though its mean is 1. Generic-parameter or prime-averaged root statistics cannot simply be asserted for the special target `1`.

### 2d. A density-one consequence of genuinely joint root statistics

A separate argument in `Submission/DensityOneDeficit.md` goes beyond the first-moment average. For distinct prime degrees `d,e`, the joint Galois action on the two root sets is transitive because its orbit sizes are divisible by both coprime degrees. Consequently `average_p ρ_d(p)ρ_e(p)=1` by Chebotarev and orbit counting. For half of all prime degrees, a factorization modulo 2 and Burnside's prime-degree theorem give double transitivity, and thus `average_p ρ_d(p)(ρ_d(p)-1)=1` as well.

Combining these correlations with (5), and using a uniform effective prime-ideal theorem, proves that for every `ε>0`, all but `O_ε(π(X)/G(X))` primes `p≤X` satisfy

\[
 D_p\ge(1-\varepsilon)G(p),\qquad
 G(p)=\frac{\sqrt{\log\log p}}{(\log\log\log p)^{3/2}}.
\]

This is unconditional but only in prime density. Under GRH for the specified root and two-root compositum fields, the same method yields `D_p ≫ p^(1/6)/((log p)^(5/3) log log p)` for a density-one set of primes. Neither bound is pointwise in every prime or linear, and no novelty claim is made beyond the checked sources.

### 2e. Wilson converts joint collisions to factorial products and Pascal rows

Wilson's theorem gives `f_(q-v) f_v = (-1)^(v+1)`. Define

\[
 s_p(v)=\#\{1\le u<q-v:u!\,v!\equiv(-1)^{v+1}\pmod p\},
 \qquad 0\le v<q.
\]

Taking the **last** index in each equal-factorial tuple yields the exact joint identity

\[
 C_j=\sum_{v=0}^{q-1}\binom{s_p(v)}{j-1}\qquad(j\ge2).   \tag{W1}
\]

This is a triangular count of representations of the actual singleton targets `±1`, not merely an average over targets. There is also a long-gap Pascal transform. If `h=q-L`, `1≤L<q`, and `0≤n≤L`, Wilson gives

\[
 \frac{(n+h)!}{n!}
 =\frac{(-1)^{L-n+1}}{L!}\binom Ln\pmod p.                 \tag{W2}
\]

Thus exact collisions at that gap are signed binomial coefficients in row `L` equal to the specific target `L!`; the `n=0` boundary must be removed for the original index set. These identities are potential trace/sieve starting points, but by themselves they provide no `o(p)` collision discrepancy.

## 3. An unconditional singleton bound for each gap

For any `1≤h<p` and `a∈F_p^*`, let `ρ_h(a)=#{x∈F_p:P_h(x)=a}`. Then, uniformly in all primes, gaps, and nonzero targets,

\[
 \rho_h(a)\ll\min\{h,(p-h)^{2/3}\}.                      \tag{11}
\]

The first bound is the degree bound. For the second, the roots have representatives in an interval of length `N=p-h`. If roots `x,x+k` both occur, then

\[
 P_h(X+k)P_k(X)=P_h(X)P_k(X+h)
\]

implies `P_k(x+h)=P_k(x)`. The latter polynomial difference has degree `k-1` with nonzero leading coefficient `kh`, for `1≤k<p`. Therefore at most `k-1` root pairs have separation `k`. For any `1≤K<p`, isolated roots (no other root within `K`) number at most `ceil(N/(K+1))`, and non-isolated roots at most `K(K-1)`. Choose `K≈N^(1/3)`.

This controls the actual equality target `a=1`, not just almost every target. However summing the uniform bound over all gaps gives at best `O(p^(5/3))`, worse than the existing global `O(p^(3/2))` pair-collision bound.

## 4. Character-sum route, and the exact scale missing

### 4a. Fixed-gap quotient collisions

Let `K|q` and let `H_K≤F_p^*` have index `K`. For distinct positive gaps `h_2<...<h_j=D<q` and `N=q-D`, character orthogonality plus the Weil bound gives

\[
 \#\{1≤n≤N:f_{n+h_i}/f_n\in H_K\ (2≤i≤j)\}
 =\frac{N}{K^{j-1}}+O(D\sqrt p\log p).                   \tag{12}
\]

Indeed, for a nonzero exponent vector, take its largest nonzero gap `h_i`; the factor `X+h_i` in `∏P_{h_i}(X)^{e_i}` has exponent not divisible by `K`. Thus the Kummer function is not a `K`th power. Completion to `[1,N]` gives the stated error. This is uniform over primes and all existing divisors `K` of `p-1`.

It is a true joint-collision statement only **in the quotient**. For `K=q`, the quotient classes are singletons, but even when `D` is fixed the error in (12) is much larger than the predicted count, which is `O(1)` for `j=2` and tends to zero for `j≥3`.

### 4b. Uniform mixing of widely separated translates

For fixed `j`, distinct `0≤d_1<...<d_j<q`, any interval `I` of starts with `1≤n` and `n+d_j≤q`, and any multiplicative characters `χ_i` not all principal,

\[
 \sum_{n\in I}\prod_{i=1}^{j}\chi_i((n+d_i)!)
 \ll_j p^{7/8}(\log p)^{1/4}.                            \tag{13}
\]

The bound is uniform in the gaps and characters. Proof sketch, including the essential non-degeneracy: put `U(n)=∏_i χ_i((n+d_i)!)` on `1≤n≤q-d_j` and extend `U` by zero. Averaging shifts `0≤s<W` changes its sum over `I` by `O(W)`. Discard at most `W` starts within `W` of `q-d_j`, after which all shifted factorials stay below `p`. Cauchy gives off-diagonal sums of characters of

\[
 R_{s,u}(X)=\prod_i\prod_{v=u+1}^{s}(X+d_i+v)^{e_i},
\]

Here `χ_i=θ^{e_i}` for a generator `θ` of the character group. Let `E` be the exponent function on `F_p` supported on the distinct `d_i`, with coefficients modulo `q`. The root multiplicities of `R_(s,u)` are the convolution of `E` with an interval of length `s-u`. If they were all `0 mod q`, taking a discrete difference would give `E=T^(s-u)E`. Since `0<s-u<p`, translation is transitive on `F_p`, and since the support has fewer than `p` points, this forces `E=0`, contrary to the choice of characters. Thus `R_(s,u)` is not a `q`th power. Weil plus completion bounds each off-diagonal sum by `O_j(W sqrt(p) log p+W)`. The shift-averaging Cauchy inequality then yields

\[
 |S|\ll_j p/\sqrt W+p^{3/4}\sqrt{W\log p}+W;
\]

choose `W≈p^(1/4)/sqrt(log p)`. This is a joint extension of the shift-and-Weil argument of Garaev--Luca--Shparlinski.

By character orthogonality, the same estimate gives **individual quotient patterns**: for any `a_i∈F_p^*`,

\[
 \#\{n\in I:f_{n+d_i}\in a_iH_K\ (1\le i\le j)\}
 =\frac{|I|}{K^j}+O_j\bigl(p^{7/8}(\log p)^{1/4}\bigr).
\]

As a consequence, for the quotient collision count in (12), the error can alternatively be taken as `O_j(p^(7/8)(log p)^(1/4))`, even when `D` is large. A relative asymptotic requires `N≫K^(j-1)p^(7/8)(log p)^(1/4)`. In particular `K=q` is far outside the useful range. The exact-singleton estimate obtained by formally inserting `K=q` is valid but much weaker than (11); it is not the moment asymptotic.

### 4c. A necessary cancellation across gaps

Let

\[
 c_h=\#\{1≤n≤q-h:f_n=f_{n+h}\},\quad
 \mu_h=(q-h)/q,\quad 1≤h<q.
\]

The principal multiplicative character contributes exactly `μ_h`, so

\[
 C_2=\frac{q-1}{2}+\sum_{h=1}^{q-1}(c_h-\mu_h).            \tag{14}
\]

Thus `C_2∼q/2` is equivalent to **signed** aggregate discrepancy `o(p)`. Since `c_h` is an integer and `0<μ_h<1`, for odd `p` (`q` is even),

\[
 \sum_{h=1}^{q-1}|c_h-\mu_h|
 \ge \sum_{h=1}^{q-1}\min\{h,q-h\}/q=q/4.                 \tag{15}
\]

Therefore summing per-gap absolute errors can never prove the desired `o(p)` in (14). Cancellation between positive and negative centered gap counts is essential.

Equivalently, exact character orthogonality gives

\[
 C_2=\frac1{2q}\sum_{\chi\ne\chi_0}
       \left|\sum_{n=1}^{q}\chi(n!)\right|^2.              \tag{16}
\]

The stronger Poisson second-moment condition is the assertion that the nonprincipal sum in (16) is `q²(1+o(1))`. Existing individual `o(p)` character bounds do not supply this mean-square constant; nor does `C_2∼p/2` alone imply the original density limit.

### 4d. Additive equidistribution is not singleton control

The explicit non-factorial multiset with multiplicity `r(a)=1+(a/p)` on `F_p^*` has exactly `q` entries, image size `q/2`, `C_2=q/2`, and `C_3=0`. For every nonzero additive frequency its Fourier coefficient is `-1+(t/p)τ`, with `|τ|=sqrt(p)`. Thus excellent additive equidistribution, even combined with the predicted `C_2`, does not force the occupancy constant. This is a countermodel to a proposed inference, **not** a counterexample to the factorial conjecture.

## 5. Verification and sources

`python3 Submission/check_independent_478.py` checks the incidence energy identity and line multiplicities for thousands of sets, short factorial intervals, the singleton-fibre spacing claim, resultant divisibility including the `p=101` triple and `p=23` overcount, finite-field convolution non-degeneracy, shifted character cocycles, the mod-2 Galois factors and discriminant identity, Wilson's simplex/Pascal transforms, and quotient versus singleton equality. These are finite checks, not proofs of the asymptotic claims or of the external incidence, Burnside, prime-ideal, or GRH theorems.

Principal source files:

* Stevens--de Zeeuw, *An Improved Point-Line Incidence Bound Over Arbitrary Fields*, arXiv:1609.06284, `/corpus/src/1609.06284/1609.06284.tex`.
* Garaev--Luca--Shparlinski, *Character Sums and Congruences with n!*, arXiv:math/0403422, `/corpus/src/math_0403422/math0403422.tex`.
* Klurman--Munsch, *Distribution of factorials modulo p*, arXiv:1505.01198, `/corpus/src/1505.01198/factorialsfinal.tex`.
* Grebennikov--Sagdeev--Semchankau--Vasilevskii, *On the sequence n! mod p*, arXiv:2204.01153, `/corpus/src/2204.01153/2204.01153.tex`.
