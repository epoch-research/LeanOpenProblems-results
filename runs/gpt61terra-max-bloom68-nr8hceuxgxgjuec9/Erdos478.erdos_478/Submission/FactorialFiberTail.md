# Factorial fibers: uniform tails, structured concentration, and what remains

## Scope and results

Let `p` be an odd prime, `q=p-1`, `f_n=n! (mod p)` for `0<=n<=q`, and
let `I` be any interval of `N>=1` consecutive indices in `[1,q]`. Put

\[
 r_I(a)=\#\{n\in I:f_n=a\},\qquad
 K_I(T)=\#\{a\in\mathbb F_p^*:r_I(a)\ge T\},\quad T\ge2.
\]

Write `r(a)=r_[1,q](a)` and `C_j=sum_a binom(r(a),j)`. All the upper
bounds below are uniform in the prime, the interval, the nonzero targets,
and their possible dependence on the factorial sequence. The derived
estimates are presented with proofs; I have not checked whether every one
already appears somewhere in the literature.

* An exact consecutive-gap inequality gives
  \[
  K_I(T)\ll\min\!\left(\frac NT,\frac{N^{3/2}}{T^2},
                                \frac{N^2}{T^3}\right), \tag{1}
  \]
  and also
  \[
  \sum_{r_I(a)\ge T}r_I(a)\ll\frac{N^2}{T^2},\qquad
  \sum_{r_I(a)\ge T}\binom{r_I(a)}2\ll\frac{N^2}{T}.       \tag{2}
  \]
  The last term in (1) is a power improvement over the usual second-moment
  tail for `T>>sqrt(N)`. In particular
  \[
  \sum_a r_I(a)^3\ll N^2\log(2N),\qquad
  \sum_a r_I(a)^j\ll_j N^{2j/3}\quad(j>3\text{ fixed}).    \tag{3}
  \]
  The cubic estimate improves the `N^(13/6)` obtained directly by combining
  the known maximum-fiber and second-moment bounds. It is still much larger
  than the Poisson prediction `O(N)` when `N` is comparable to `p`.

* The same method gives explicit `N^(2/3)` constants. In particular, with
  `n=N-1`,
  \[
   r_I(a)\le(9/8)^{1/3}n^{2/3}+O(1)                       \tag{4}
  \]
  for all `a`, and
  \[
   r_I(a)\le 3\,2^{-5/3}n^{2/3}+O(1)                     \tag{5}
  \]
  for all but the at most four targets satisfying `a^4=1`. The second
  constant is `0.9449407874...`. These are constant improvements, **not**
  a new exponent for a single fiber.

* Using actual arithmetic ordering and the Stevens--de Zeeuw incidence
  theorem, for every `B subset F_p^*` with `|B|=K`,
  \[
   M(B):=\#\{1\le n\le q:f_n\in B\}
       \le \tfrac23 q+O(K^{15/8}+1).                       \tag{6}
  \]
  This is valid for an arbitrarily chosen or factorial-correlated set `B`.
  In particular the total mass in `T`-rich fibers is at most
  `2q/3+O((q/T)^(15/8)+1)`. Thus it is at most `(2/3+o(1))q` if
  `T/p^(7/15) -> infinity`. As a companion, every factorial interval has
  at least `c N^(8/15)` distinct values; see section 3.

* If `D=|B/B|`, then
  \[
   M_I(B):=\#\{n\in I:f_n\in B\}\ll N^{2/3}D^{1/3}.     \tag{7}
  \]
  For a coset of a multiplicative subgroup `G` of size `K`, a Weil-sum
  refinement yields, in the full interval,
  \[
  M(bG)\ll
  \begin{cases}
  p^{2/3}K^{1/3},&K\le p^{1/2},\\
  p^{5/6},&p^{1/2}\le K\le p^{2/3},\\
  (pK)^{1/2},&K\ge p^{2/3}.
  \end{cases}                                               \tag{8}
  \]
  For example `K=p^(3/5)` gives `p^(5/6)`, compared with the degree-only
  `p^(13/15)` and the GLS character-sum error `p^(7/8)(log p)^(1/4)`.

* A separate local algebraic-geometry derivation, recalled in section 5,
  gives the genuine ordered-factor bound
  \[
   \sum_{d=p-L}^{p-1}c_d\ll L^{8/5}\qquad(1\le L\le q),     \tag{9}
  \]
  where `c_d` counts factorial collisions at gap `d` and `c_q=0`. This
  improves the `L^(5/3)` obtained by summing individual gap-root bounds,
  but it does not improve the exponent of **full** `C_2`.

**Bottom line.** No uniform bound `r(a)<<p^(2/3-epsilon)`, no bound
`C_2<<p^(3/2-epsilon)`, no `r(a)=p^o(1)`, and no Poisson density theorem
were established or found in the local sources. The estimates above give
stronger exceptional-fiber and structured-set information, but their
second and third moments remain far from Poisson scale. This is not a proof
that any of those stronger statements is impossible.

## 1. The exact gap inequality and fiber bounds

For `1<=d<p`, set
\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 c_d=\#\{1\le x<x+d\le q:f_x=f_{x+d}\}.
\]
Each collision has `P_d(x)=1`, and `P_d-1` is a monic polynomial of degree
`d`; hence `c_d<=d`. Set `c_d=0` for `d>=p`. More generally, for any
`z!=0` the number of starts with `P_d(x)=z` is at most `d`. A nonzero root
has its representative in `[0,q-d]`: all other representatives cause one of
the `d` factors to vanish. The index `0` is allowed in this root count,
although the fibers in the problem use indices `1,...,q`.

For each nonempty fiber in `I`, sort its indices, and let `g_d(a)` count
its consecutive same-fiber gaps of length `d`. For any selected collection
of fibers let `g_d` be the sum of their `g_d(a)`. Then `g_d<=c_d<=d`.
For an individual fiber the sum of its consecutive gaps is its span, at
most `n=N-1`. Thus for every integer `H>=1`,
\[
 H(r_I(a)-1)-n
 \le \sum_{1\le d<H}(H-d)g_d(a)
 \le \sum_{1\le d<H}(H-d)d=\frac{H^3-H}{6}.              \tag{10}
\]
The first inequality also holds trivially for an empty fiber. Choosing
`H` nearest `(3n)^(1/3)` proves (4).

For (5), Wilson gives
\[
 f_x f_{q-x}=(-1)^{x+1}.                                  \tag{11}
\]
If `f_x=f_{x+d}=a` and `d` is even, put `x'=q-d-x`. Then
`f_{x'}=f_{x'+d}=(-1)^(x+1)/a`, and `x -> x'` is injective. When
`a^4!=1`, both possible reflected targets differ from `a`. Consequently,
counting roots of `P_d-1` on the inclusive range `[0,q-d]`,
`2 c_d(a)<=d` for even `d`, where `c_d(a)` counts the original collisions
in the fiber `a`. For odd `d` use `c_d(a)<=d`. The sum on the right of
(10) is then at most `H^3/8` (exactly `H^3/8` for even `H` and
`(H^3-H)/8` for odd `H`). Choosing `H` nearest `(4n)^(1/3)` proves (5).
The reflected start need not lie in `I`; it belongs to the full root set,
which is all that is needed.

Summing (10) over the `K_I(T)` fibers with multiplicity at least `T`,
while using the **global**, not per-fiber, capacity `g_d<=d`, gives the
finite inequalities
\[
 H\!\sum_{r_I(a)\ge T}(r_I(a)-1)-nK_I(T)
 \le\frac{H^3-H}{6},                                     \tag{12}
\]
\[
 K_I(T)\big(H(T-1)-n\big)\le\frac{H^3-H}{6}.             \tag{13}
\]
For `2<=T<=N`, take `H=ceil(3n/(2(T-1)))`; the bracket is positive and
(13) gives `K_I(T)<<N^2/T^3`. When `N/T -> infinity`, the optimized
leading coefficient is `9/8` with denominator `(T-1)^3`. The `N/T` bound
is immediate from total mass, and the `N^(3/2)/T^2` bound follows from
`sum_a r_I(a)^2 << N^(3/2)`, Theorem `AverValues` with `ell=1` of Garaev,
Luca and Shparlinski. This proves (1). Summing the `T^-3` tail proves (2)
and (3). For example, if `N` is comparable to `p` and `T=p^(3/5)`,
\[
 K_I(T)\ll p^{1/5},\qquad
 \sum_{r_I(a)\ge T}r_I(a)\ll p^{4/5},\qquad
 \sum_{r_I(a)\ge T}\binom{r_I(a)}2\ll p^{7/5}.
\]

A direct proof of the cubic estimate is also informative; take `N>=2`
(the case `N=1` is trivial). If the consecutive gaps in one fiber are
`d_1,...,d_s` with `s>=1`, Jensen gives
`sum_i d_i^(-2)>=s^3/(sum_i d_i)^2>=s^3/n^2`. Across all fibers,
`sum_d g_d<=N-1` and `g_d<=d`, so filling the smallest allowed gaps first
shows
\[
 \sum_a (r_I(a)-1)_+^3
 \le n^2\sum_d\frac{g_d}{d^2}
 \le n^2\big(\tfrac12\log N+O(1)\big).                  \tag{14}
\]
Expanding `r^3` and applying the known second moment recovers the first
part of (3). For any `B` with `K=|B|`, applying (10) to all fibers in `B`
and choosing `H` optimally also gives
\[
 \sum_{a\in B}(r_I(a)-1)_+\ll (NK)^{2/3},\qquad
 M_I(B)\le K+O((NK)^{2/3}).                               \tag{15}
\]

## 2. Multiplicative structure of the target set

Assume `B` is nonempty and `D=|B/B|`. Sort all indices in `I` hitting `B`.
For a consecutive pair at distance `d`, the ratio of its factorial values
is `P_d(x) in B/B`. For each ratio value the polynomial has at most `d`
roots, hence there are at most `Dd` such gaps of length `d`. The argument
of (10), now applied to this single list of hit indices, gives the
finite bound
\[
 M_I(B)\le1+\frac{N-1}{H}+\frac{D(H^2-1)}6.              \tag{16}
\]
Optimization gives (7); if `D>=N` the trivial `M_I(B)<=N` covers the
endpoint. No statistical independence of `B` from factorials is used.

For a subgroup `G` of size `K` and index `t=q/K`, let
`rho_d(G)=#{x in F_p:P_d(x) in G}`. For `1<=d<=q`, `P_d` has `d` distinct
simple roots. Character orthogonality and the complete multiplicative
Weil bound give
\[
 \rho_d(G)
 =\frac1t\left(p-d+\sum_{\substack{\chi^t=1\\\chi\ne1}}
                      \sum_x\chi(P_d(x))\right)
 \le K+(d-1)\sqrt p.                                      \tag{17}
\]
(The inequality bounds the absolute values of the nonprincipal summands;
characters are extended by zero at zero.) Since ratios of members of
`bG` lie in `G`, the weighted-gap argument gives, for every `H>=1`,
\[
 M_I(bG)\le1+\frac{N-1}{H}+\frac{K(H-1)}2
                 +\frac{\sqrt p\,(H-1)(H-2)}6.             \tag{18}
\]
Combine (18) with the degree-only bound `M_I(bG)<<N^(2/3)K^(1/3)`. For
`N=q`, choose respectively `H` of order `(p/K)^(1/3)`, `p^(1/6)`, and
`(p/K)^(1/2)` in the three ranges in (8). This proves (8). Garaev--Luca--
Shparlinski's individual character sum, by orthogonality, independently
gives `M(bG)=K+O(p^(7/8)(log p)^(1/4))`; neither this nor (8) is a
uniform `p^(2/3-epsilon)` bound for a singleton.

## 3. Incidence bound for arbitrary correlated target sets

For `B subset F_p^*`, `K=|B|`, define
\[
 L(B)=\#\{2\le n\le q-1:f_{n-1},f_n,f_{n+1}\in B\}.
\]
The following argument applies even when `B` is chosen *after* seeing all
factorials. Let
\[
 R(z)=\#\{(b,x)\in B\times B^{-1}:b^2x+b=z\},\qquad
 U(B)=\sum_{z\in B}R(z).
\]
By Cauchy, `U(B)^2<=K sum_z R(z)^2`. The diagonal pairs in the energy
contribute `K^2`. For `b!=c`, the equality of two representations is the
line
\[
 y=(b/c)^2x+(b-c)/c^2,\qquad (x,y)\in B^{-1}\times B^{-1}.
\]
Every such line arises from at most two ordered pairs `(b,c)`: its slope
fixes `b/c` up to two choices, and its nonzero intercept then fixes `c`.
For `K>=3` there are `M asymp K^2` lines and `M>=K`. If also
`K^3<=c_0p^2`, the Cartesian point-line theorem of Stevens--de Zeeuw
applies and gives `I<<K^(5/4) M^(3/4)+M<<K^(11/4)`. The cases `K<=2`
are absorbed trivially. Hence
\[
 U(B)\ll K^{15/8}\qquad(K^3\le c_0p^2).                 \tag{19}
\]
For each triple counted by `L(B)`, take `b=f_n` and `x=f_{n-1}^{-1}`;
then `bx=n` and `b^2x+b=f_{n+1}`. Distinct `n` give distinct pairs, so
`L(B)<=U(B)`. If the small-`K` hypothesis fails, use `L(B)<=q` instead;
this too is `O(K^(15/8))` in that range. Thus `L(B)<<K^(15/8)` for
all `B`. There are `q-2` possible triples, and every missing index can
spoil at most three, yielding
\[
 3M(B)-2q-2\le L(B)\ll K^{15/8},                          \tag{20}
\]
which proves (6). For `B={a:r(a)>=T}`, use `K<=q/T` to get the rich-mass
consequence. Taking `B` to be the image of an interval of length `N`
gives `N-2<=L(B)` for its interior indices and therefore
\[
 |\{f_n:n\in I\}|\gg N^{8/15}.                             \tag{21}
\]
When the incidence-size hypothesis fails, `K>>p^(2/3)>=N^(8/15)`, so the
same conclusion holds. This is an arithmetic-order lower bound for
support; it does not by itself bound `C_2` or imply positive density.
See also `Submission/IndependentIncidenceResultants.md` for the detailed
local derivation.

## 4. Baseline full collision energy and its limitation

The elementary degree bound and a weighted sliding-window argument give
\[
 C_2\le\frac{\pi}{4\sqrt2}q^{3/2}+O(q).                   \tag{22}
\]
A finite version, for any `H>=1`, is
\[
 q+2C_2\le(q+H-1)\frac{H+1}{4}
 \left(1+(2q-1)\tan^2\frac{\pi}{2(H+1)}\right).            \tag{23}
\]
Use nonnegative weights `sin(pi(j+1)/(H+1))` on all length-`H` windows,
apply Cauchy to the weighted counts, and replace each `c_d` by `d`.
Choosing `H` nearest `pi sqrt(q/2)` gives (22). The exponent `3/2` was
already proved on every interval by Garaev--Luca--Shparlinski; (22) is a
leading-constant calculation, not a claimed exponent improvement. See
`Submission/DiscreteLogFourier478.md` for the trigonometric sums.

The rich-tail bounds are stronger only on the rich part. At `T=p^(3/5)`,
for instance, the `p^(7/5)` tail energy is smaller than the whole-energy
`p^(3/2)` bound, but the energy of the other fibers is not controlled at
the same scale. Thus (2) does not imply `C_2=o(p^(3/2))`.

## 5. Actual ordering, restricted gaps, and Costas

A stronger fact about *selected gaps* uses more arithmetic than separate
degree counts. For nonzero `a` put `R_d(a)={x in F_p:P_d(x)=a}` and
`rho_d(a)=|R_d(a)|`. For every `D subset {1,...,q}` and arbitrary choices
`a_d!=0`, the earlier local
argument in `Submission/GlobalCollisionInvestigation478.md` proves
\[
 \sum_{d\in D}\rho_d(a_d)
 \ll |D|+\left(\sum_{d\in D}(p-d)\right)^{4/5}.             \tag{24}
\]
The key input is a global triple-overlap count: for `h+r<p`, the total
number of triples `x,x+h,x+h+r` lying in a common `R_d(a)` with both `d`
and `a!=0` summed over is at most
\[
 \tfrac12\big((h-1)(r-1)-(\gcd(h,r)-1)\big).
\]
Indeed, equal `P_d` values imply the two ordered-product equations
`P_h(x)=P_h(x+d)` and `P_r(x+h)=P_r(x+d+h)`. Their divided-difference
curves have degrees `h-1,r-1`, no common component, and transverse common
points at infinity; Bezout supplies the bound. Partition the `p-d`
possible starts into length-`W` boxes, sum triple counts in the boxes,
apply Holder, and take `W` of order `(sum_d(p-d))^(1/5)` to obtain (24).
For gaps `p-L,...,p-1` it gives (9), even if targets vary with the gap.
The distinguished target 1 has an even stronger exact statement in a
logarithmic tail: if `(L-1)!<p-1`, then
\[
 \sum_{d=p-L}^{p-1}c_d=\begin{cases}0,&L<3,\\1,&L\ge3.\end{cases} \tag{24a}
\]
Indeed, with `d=p-ell`, every root has `0<=x<=ell-1`, and Wilson gives
`P_d(x)=(-1)^(x+ell)/(x!(ell-1-x)!)`. For `ell<=L`, the positive integer
product in the denominator is below `p-1`; to equal the required sign
modulo `p` it must be 1. This is impossible for `ell>=4`; the only
original-range collision for `ell<=3` is the forced pair `(1,p-2)` at
`ell=3` (the root at `ell=2` is `x=0` and is excluded). This applies,
for example, to `L=floor((1-epsilon)log p/log log p)` for fixed
`0<epsilon<1` and all large `p`; it does not reach a polynomial-size tail.

For example `sum_(d<=p^(3/4)) c_d<<p^(7/5)`, improving the degree-only
`p^(3/2)` and the individual-spacing `p^(17/12)` bounds in this restricted
range. Another consequence is
\[
 \sum_d\binom{c_d}{2}\ll p^{17/8},                         \tag{25}
\]
which improves the elementary `p^(13/6)` for the **equal-gap overlap
energy**. It is not the fiber collision energy `C_2=sum_d c_d`.

For full `C_2`, the standard window inequality shows what would suffice.
If `S_H=sum_(1<=d<H)c_d`, then for `H<=q`
\[
 C_2\ll p^2/H+(p/H)S_H.                                   \tag{26}
\]
For `0<delta<=1`, a bound `S_H<<H^(2-delta)` at `H` of order
`p^(1/(2-delta))` would give
`C_2<<p^(2-1/(2-delta))`. But (24) gives only
`S_H<<H+(pH)^(4/5)`; near the critical `H` of order `sqrt p` this is weaker
than the degree bound `H^2`. It therefore gives no improvement of the full
energy exponent.

There is an actual-factorial reason one cannot assert such an aggregate
saving for *all* `H` without relating `H` to `p`: for any fixed `H`,
Chebotarev provides arbitrarily large primes at which all polynomials
`P_d-1`, `2<=d<=H`, split completely with distinct roots. For completeness,
`P_d-1` is irreducible over `Q`: if it were a product of two nonconstant
monic integer polynomials `G_1,G_2`, then at the `d` integers `-1,...,-d`
one would have `G_1 G_2=-1`, and hence `G_1+G_2=0`. But `G_1+G_2` is
nonzero of degree less than `d`. Therefore `P_d-1` is separable and the
splitting-field argument applies. Exclude finitely many primes and take
`p>H!+1`; none of those roots
is the excluded start 0, and every one is an actual collision. Hence
\[
 \sum_{d\le H}c_d=\sum_{d=2}^H d=H(H+1)/2-1.              \tag{27}
\]
This does **not** exclude a saving in the polynomial-size range in (26),
because the splitting primes may be huge relative to `H`.

For full Costas, choose a primitive root `g`, put `v_i=log_g i` in
`Z/qZ`, and note
\[
 g^{v_{i+h}-v_i}=1+h/i.
\]
For every fixed nonzero `h` the differences are injective. Reflection is
`v_{q+1-i}=v_i+q/2`; together with full Costas it is equivalent to the
family of two-term-sum rigidities
\[
 v_i+v_{i+d}=v_j+v_{j+d}
 \iff j=i\ \text{or}\ i+j+d=q+1.                           \tag{28}
\]
This is exact two-point information, but it does not by itself control
equalities of arbitrary long prefix sums `sum_(i<=n)v_i`. The available
local deductions did not convert all these constraints into an improved
individual-fiber or full-`C_2` exponent. See
`Submission/CostasObstructions.md` and
`Submission/CostasMultilagRangeBounds.md` for the equivalence and further
checks.

## 6. A sharpness model for the degree-plus-Wilson relaxation

The next construction is a synthetic prefix word, **not** a factorial word
and **not** full Costas. It shows that (1)--(3), in their power exponents
on the rich range, cannot be improved using only the fixed-gap bound and
Wilson reflection.

Let `m` be divisible by 8, `t=m/2`, let `K>=5` be an odd prime, and let
`K<=L<=K^2/4` and `m>=64KL`. Put
\[
 C=\lfloor K^2/(2L)\rfloor,\qquad b=2\lfloor m/32\rfloor,
\]
and for `0<=a<C`, `0<=i<L` select the distinct even indices
\[
 n_{a,i}=b+2\big(4Ki+((i^2+a)\bmod K)\big)<t/2.
\]
In `Z/mZ` define `S_0=S_1=0`; for `2<=n<t`, put
`S_(n_(a,i))=t+2(a+1)` and `S_n=n` elsewhere. Put `S_t=3t/2`, `S_m=t`,
and for `1<=n<t` define `S_(m-n)=(n+1)t-S_n`. Therefore
\[
 S_n+S_{m-n}=(n+1)t\pmod m                                \tag{29}
\]
at every index, exactly matching the Wilson prefix symmetry. Each selected
color and its distinct reflected color occurs exactly `L` times, so there
are exactly `2C` fibers of size at least `L`.

For a short selected-color collision, if `h=i'-i`, its gap is
`8Kh+2(((i'^2+a) mod K)-((i^2+a) mod K))`. Different `h` have disjoint
possible gap ranges, and every such gap is at least `6K+2`. If `K` does not
divide `h`, the gap fixes `i mod K`; across all `a`, there are at most
`C ceil(L/K)<=K` such pairs on the left and at most the same number after
reflection. If `K|h`, the gap is at least `8K^2` and there are at most
`2CL<=K^2` selected pairs including mirrors. Nonselected repeated colors
have gap `t`, where their total is at most `t`; the remaining repeated
zero pair has gap `m-2`. Hence every `c_d<=d`. The bound also holds on the
inclusive index set `0,...,m`: the extra index `0` adds only the isolated
zero pairs at gaps `1` and `m-1`.

When `m asymp KL`,
\[
 K(L)\asymp m^2/L^3,\quad
 \sum_{r\ge L}r\asymp m^2/L^2,\quad
 \sum_{r\ge L}\binom r2\asymp m^2/L.                     \tag{30}
\]
Taking `L` between `K` and a constant multiple of `K^2` covers thresholds
of order `m^(1/2)` through `m^(2/3)`. In particular `L=K` gives
`C_2>>m^(3/2)`, and `sum r^3>>m^2`. More explicitly, for every sufficiently
large prime `p=1 (mod 8)` and each integer
`sqrt(p-1)<=L<=(p-1)^(2/3)/50`, Bertrand's postulate supplies an odd prime
`K` in `((p-1)/(128L),(p-1)/(64L)]`, so this model exists on the actual
cyclic group `Z/(p-1)Z` with `m asymp KL` and satisfies (30). It fails
multiplier permutation and even lag-one Costas: `v_3=v_4=v_5=1`, where
`v_i=S_i-S_(i-1)`. Thus it is **not** an obstruction to a method that
uses those additional actual-factorial properties.

## 7. Why these results fall short of Poisson density

For the full interval, independent Poisson(1) occupancy would give
\[
 |\{f_n:1\le n\le q\}|\sim(1-e^{-1})q,\qquad
 C_j\sim q/j!\quad\text{for every fixed }j\ge1.            \tag{31}
\]
The fixed binomial-moment assertions for all `j` would be sufficient for
(31)'s support conclusion by Bonferroni. Our upper bounds are instead
`C_2=O(p^(3/2))` and `C_3=O(p^2 log p)`, and (21) is sublinear. The
bounds control unusually rich fibers quantitatively but do not establish
even the Poisson second moment. Even knowing the first three factorial
moments would not alone determine the density: the artificial occupancy
distribution `(Pr(r=0),Pr(r=1),Pr(r=3))=(1/3,1/2,1/6)` has mean 1,
`C_2/q=1/2`, `C_3/q=1/6`, but occupied density `2/3`.

Wilson also forces the exact relation
\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1})                           \tag{32}
\]
for every nonzero `a`. To see this, reduce the logarithms of `f_n` modulo
`q/2`. Wilson makes the multiset for `0<=n<q` invariant under negation;
replacing `f_0=1` with `f_q=-1` leaves that multiset unchanged modulo
`q/2`. The residue class of `log_g a` modulo `q/2` represents `{a,-a}`,
and its negative represents `{a^(-1),-a^(-1)}`. Thus the four target
occupancies are not generally independent; their individual limiting
marginals could still be Poisson.
A random modular function or a random permutation model, or an estimate
averaged over targets or shifts, cannot simply be transferred to the
special target `1` or to a support defined using these factorials.

## 8. Local literature and verification

* Garaev, Luca and Shparlinski, *Character Sums and Congruences with n!*,
  arXiv:math/0403422: interval `max r_I(a)<<N^(2/3)`, interval second
  moment `<<N^(3/2)`, and the individual character-sum bound.
* Grebennikov, Sagdeev, Semchankau and Vasilevskii, *On the sequence
  n! mod p*, arXiv:2204.01153: for the factorial image `A`,
  `|AA|>=p-O(p^(13/14)(log p)^(4/7))`. This is not an occupancy bound.
* Stevens and de Zeeuw, *An Improved Point-Line Incidence Bound Over
  Arbitrary Fields*, arXiv:1609.06284: the Cartesian incidence input (19).
* Bourgain, Garaev, Konyagin and Shparlinski, *Multiplicative Congruences
  with Variables from Short Intervals*, arXiv:1210.6429: results about
  freely varying interval factors, often with fixed factor count or
  almost-all primes/shifts. They do not justify equidistribution for the
  special correlated product `P_d(x)=1` with growing `d`.
* Klurman and Munsch, *Distribution of factorials modulo p*,
  arXiv:1505.01198: interval support and prime-averaged omitted-value
  results. Cobeli and Zaharescu, *Factorials mod p and the average of
  modular mappings*, arXiv:2011.07582: the Poisson law is proved for
  random mappings and conjectured for factorials, not proved for the latter.

`python3 Submission/check_factorial_fiber_tail.py` checked factorial gap,
Wilson, rich-tail, correlated-set and incidence-injection identities for
all 238 odd primes through 1500 and selected primes through 1,000,003; it
also checked 956 selected intervals, all subgroups/cosets for 36 small
primes through 401, and 16 instances of the synthetic model.
`python3 Submission/check_global_collision_478.py` passed the separate
ordered-gap and curve checks. For `p=1,000,003` the exact output was
`support=632283`, `max_r=9`, and `C_2=500145`. These are finite numerical
checks, not asymptotic proofs. `Submission/Spec.lean` was not edited; its
SHA-256 is `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
