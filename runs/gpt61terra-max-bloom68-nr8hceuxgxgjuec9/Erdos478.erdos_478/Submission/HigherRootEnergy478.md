# Four and five close roots in global factorial-gap energy

## Outcome

This investigation does **not** prove a power saving over the known
`C2 = O(p^(3/2))`, let alone `C2 = O(p)`, and does not settle Erdős 478.
It identifies a precise fourth-root estimate that would do so, and gives
unconditional local counts and obstructions to getting that estimate merely
by repeating the known triple argument. No literature-wide novelty claim is
made. `Submission/Spec.lean` was not modified.

The main points are:

* For a fixed nonzero target, all reflection-stable quadruples have gaps
  `(h,r,h)` with even `r`. Summed over **all** gaps and nonzero targets,
  their number with span at most `W<p` is at most
  \[
  F(W)=\sum_{2h+r\le W,\ 2\mid r}\left\lfloor\frac{h-1}{2}\right\rfloor
       =\frac{W^3}{96}+O(W^2).
  \]
  For every fixed `W` this is attained simultaneously by a positive-density
  set of primes. Thus an all-target fourth-moment bound of order
  `W^(3-epsilon)` is impossible without removing reflection or restricting
  the `p,W` range.
* All-target local quadruples and quintuples, including the non-reflected
  ones, satisfy unconditionally
  \[
  T_4(W)\ll\min(W^4,\sqrt p\,W^3),\qquad
  T_5(W)\ll W^4\log(2W).
  \]
  For each fixed `j>=6` the same method gives
  `T_j(W) <<_j W^((2j+2)/3)`. The `W^4` and `W^4 log W` bounds use the
  triple theorem at **all scales**, not just a maximum-fiber estimate. The
  explicit bounds proved below are `T4(W)<=144 W^4` and
  `T5(W)<=108 W^4(1+log(2W))`; a sharper finite fifth-moment bound also
  incorporates an exact gap-packing occupancy cap.
* A fully reflection-stable quintuple has gaps `(h,r,r,h)`. Its count is
  bounded by a sum of degrees of two explicit univariate polynomials.
  The relevant resultants can vanish modulo primes **larger than the span**:
  at `p=59`, `P_28-1` has the five roots `1,4,15,26,29`.
  There are also non-reflected quadruples at `p=59` with span only 9.
* Let `Q_1^ns(W)` be the target-1 local quadruple count after removing
  reflection-stable quadruples. If, as an **open hypothesis**,
  `Q_1^ns(W) << W^(3-delta)` uniformly for some `0<delta<=1`, then
  \[
  C_2\ll_\delta p^{3/2-5\delta/(6(4+\delta))}.
  \]
  In particular, the unproved bound `Q_1^ns(W)<<W^2` would imply
  `C2 << p^(4/3)`. Only one suitable growing scale is actually needed;
  see the finite inequality in Section 5. The target-1 constraint is used
  essentially to discard the central reflection boxes cheaply. More
  generally, at a scale `W asy p^(2/3)`, the open quintuple bound
  `Q_(1,5)^ns(W) << p^(13/6-eta)` would imply
  `C2 << p^(4/3)+p^(3/2-eta/5)`; there are analogous criteria for all
  fixed higher moments.
* A separately constructed family of **functions, not factorial
  polynomials**, satisfies the exact nonwrapping domains, reflection,
  every per-target degree count, the fixed-gap pair bound, the global
  triple bound for every pair of gaps, the target-1 center estimate, and
  the actual values `F_d(0)=d!`. Nevertheless its singleton mass is
  `asymp p^(3/2)` and its non-reflected target-1 quadruple count is
  `asymp W^3` throughout `6 floor(sqrt(p))<=W<p`, for large `p`. Its
  higher moments also saturate the saving thresholds below. It fails the
  cross-gap product identities and is not a factorial counterexample.
  It demonstrates that the stated weaker inputs alone cannot establish the
  needed higher-root estimates or a `p^(3/2-epsilon)` collision bound.

A conditional linear criterion is `sum_d binom(c_d,4)=O(p)`; it is not
proved here and is stronger than merely bounding `C2`. Even `C2=O(p)`
would give only a positive-proportion image by Cauchy, not the conjectured
`1-1/e` density.

## 1. Exact nonwrapping conversion and the triple input

Let `p` be an odd prime, `q=p-1`, `f_n=n! (mod p)` for `0<=n<=q`, and
\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 R_d(a)=\{x\in\mathbb F_p:P_d(x)=a\},\quad a\ne0,
 \qquad 1\le d\le q.
\]
A nonzero root has its least representative in `[0,q-d]`: all other
representatives are one of `-1,...,-d`. All root positions, spans, boxes,
and inequalities below use these **ordinary integer representatives**.
In particular no cyclic interval is being silently identified with an
integer interval.

Let `x=x_0<x_1<...<x_{j-1}` be in one `R_d(a)`, set `y=x+d`, and put
`t_i=x_i-x`. The product identity gives the equivalence
\[
 P_{t_i-t_{i-1}}(x+t_{i-1})
 =P_{t_i-t_{i-1}}(y+t_{i-1}) \quad(1\le i<j),               \tag{1}
\]
provided `y+t_(j-1)<=q`. Conversely, (1) in this range gives the same
nonzero value of `P_d` at all the stated roots. Here `(x,y)` determines
`d=y-x` and `a=P_d(x)`, so this conversion is injective.

For positive `h,r` with `h+r<p`, the established theorem in
`Submission/GlobalCollisionInvestigation478.md` says that the **total over
all `d` and all nonzero `a`** of triples with consecutive gaps `h,r` is at
most
\[
 L(h,r)=\frac{(h-1)(r-1)-(\gcd(h,r)-1)}2.                \tag{2}
\]
The numerator is a nonnegative even integer. For completeness, the two
curves obtained by dividing the two differences in (1) by `x-y` have
respective degrees `h-1,r-1`. They have simple branches at infinity, and
their common infinity branches are transverse because their centers differ
by `(h+r)/2`, nonzero in characteristic `p`. Bézout and the swap
`x<->y` give (2). If `h=1` or `r=1`, one curve is the constant 1.
Thus there is no unmentioned exceptional characteristic in (2) under
`h+r<p`.

Let `T_j(W)` count all tuples of `j` distinct roots in one `R_d(a)`,
summed over `1<=d<=q` and `a!=0`, whose last-minus-first span is at most
`W`. Then (2) implies
\[
 T_3(W)\le\tfrac12{W\choose4}\le W^4/48,\qquad 1\le W<p. \tag{3}
\]
We also use the following pair fact. For fixed `d,h<p`, the equation
`P_h(X+d)=P_h(X)` has degree `h-1` and leading coefficient `hd!=0`.
Consequently the total, **even over all targets**, of `h`-separated
same-fiber root pairs at this `d` is at most `h-1`. In particular no
nonzero fiber has adjacent roots.

The original collision count is
\[
 c_d=\#\{1\le x<x+d\le q:f_x=f_{x+d}\},\qquad
 C_2=\sum_{1\le d<q}c_d.                                 \tag{4}
\]
Thus `C2 <= sum_d |R_d(1)|`; the only additional starts in the latter
sum are `x=0`. We retain them in the geometric bounds and do not pretend
that they are original collisions.

## 2. Reflection and its complete stable patterns

For a root representative define
\[
 \iota_d(x)=q-d-x,\qquad P_d(\iota_d(x))=(-1)^dP_d(x).  \tag{5}
\]
This is an involution of the *entire* admissible integer interval. If `d`
is odd it sends `R_d(a)` to the disjoint fiber `R_d(-a)`. If `d` is even,
put `n=(q-d)/2`; it preserves every nonzero fiber and has the single
fixed point `n`.

Call a selected root set **stable** if it equals its image under `iota_d`.
This terminology is stronger than merely saying that its gap sequence is
palindromic. For even `d`, the orbits on a selected set consist of pairs,
possibly the one fixed center, and singletons whose reflected partners lie
outside the selected set. In particular:

* A stable `2m`-set has `m` reflected pairs. Its gaps are
  `(g_1,...,g_(m-1),2b,g_(m-1),...,g_1)` with `b>=1`.
* A stable `(2m+1)`-set contains `n` and has gaps
  `(g_1,...,g_m,g_m,...,g_1)`.
* There are no stable nonzero-target sets for odd `d`.

All displayed gaps are at least 2 in a nonzero fiber, by the pair fact.
These statements classify the configurations forced by the actual
reflection, not all algebraic solutions of (1). A non-stable quadruple can
still contain one reflected pair, or the fixed center; its other reflected
roots may lie outside the selected window. No reflected partner is
silently assumed to stay close.

For spacing 2 the pair equation is particularly rigid:
`2x+d+3=p`. Hence `d` is even, the pair is `n-1,n+1`, and there is
at most one such pair across **all** targets at a fixed gap. Every even
`d<=p-3` has exactly this one pair, for its own determined nonzero target.
Thus a root set cannot contain two distinct distance-2 pairs. In
particular any triple containing a distance-2 pair is completed by
reflection to a stable quadruple, though the added root can fall outside
the originally chosen window.

### 2.1 A univariate formula

For integers `m>=1,v>=0`, define `H_(m,v)(Z)` by
\[
 \frac{\prod_{j=1}^m(T-(2v+2j-1))-
       \prod_{j=1}^m(-T-(2v+2j-1))}{2T}
       =H_{m,v}(T^2).                                     \tag{6}
\]
It has integer coefficients. If `m` is odd it is monic of degree
`(m-1)/2`; if `m` is even its leading coefficient and degree are
`-m(2v+m)` and `(m-2)/2`. These leading coefficients remain nonzero in
all uses below, since the relevant lengths and their indicated sums are
strictly less than `p`.

A stable quadruple has gaps `(h,r,h)`, `r` even, and span `2h+r`.
Its corresponding pair `(x,y)` satisfies
\[
 x+y=-(2h+r+1),\qquad H_{h,r/2}((x-y)^2)=0.               \tag{7}
\]
Conversely these equations, with distinct field coordinates satisfying the
nonwrapping and nonzero conditions, give that stable quadruple. Equation
(7) follows by restricting the first divided difference to the reflection
line; the middle equation is automatic there and the last is the reflected
first equation. For each root of `H`, the sum and squared difference
determine at most one unordered field pair. Hence
\[
 T_4^{\rm sym}(W)\le F(W):=
 \sum_{\substack{2h+r\le W\\ r\ge2\ {\rm even}}}
        \left\lfloor\frac{h-1}{2}\right\rfloor.          \tag{8}
\]
Writing `M=floor(W/2)` and `n=floor(M/2)`, the exact sum is
\[
 F(W)=\sum_{h=1}^{M-1}\left\lfloor\frac{h-1}{2}\right\rfloor(M-h)
 =\begin{cases}
 n(n-1)(4n-5)/6,&M=2n,\\
 n(n-1)(4n+1)/6,&M=2n+1,
 \end{cases}                                             \tag{9}
\]
where an empty sum is zero. In particular `F(W)=W^3/96+O(W^2)`.

**Simultaneous sharpness for fixed W.** Put `a_j=2v+2j-1>0`. On
`T=i t`, `t>0`, (6) vanishes precisely when
\[
 \sum_{j=1}^m\arctan(t/a_j)=k\pi.
\]
The left side is strictly increasing from 0 to `m*pi/2`, so it has exactly
`floor((m-1)/2)` such values. Consequently every root of `H_(m,v)` is
negative, simple and nonzero over `C`. The corresponding `x,y` are
nonreal conjugates, in particular neither is `-1,...,-W`.

For a fixed `W`, take a finite Galois extension containing all these
coordinates for every `(h,r)` in (8). By Chebotarev, a positive-density
set of primes splits completely in it. Excluding finitely many primes
preserves distinctness, the nonzero differences, and avoidance of
`-1,...,-W`. For every remaining prime, orient each field pair by least
representatives: both representatives are at most `p-W-1`, so the full
pattern is nonwrapping. The reflection-line congruence then has the
ordinary integer form `x+y+2h+r+1=p`, and the reconstructed `d=y-x` is
even. Each bound in (8) is attained. For example `(p,W)=(19,8)` and
`(103,10)` attain `F(W)=1` and `3` respectively.

This rules out a uniform all-prime/all-scale `O(W^(3-epsilon))` bound
for **total** all-target quadruples. The splitting primes can be taken
arbitrarily large for each fixed `W`; their size relative to growing `W`
is uncontrolled. In particular this is not a lower bound in the critical
range `W=p^alpha`, and it says nothing by itself about target 1.

### 2.2 Stable quintuples and their resultant

A stable quintuple has gaps `(h,r,r,h)` and span `2(h+r)`. Restriction to
its reflection line gives the two independent conditions
\[
 H_{h,r}(Z)=H_{r,0}(Z)=0,\qquad
 Z=(x-y)^2\ne0,\quad x+y=-(2(h+r)+1).                    \tag{10}
\]
Therefore, uniformly over all primes with `W<p`,
\[
 T_5^{\rm sym}(W)\le
 \sum_{h+r\le\lfloor W/2\rfloor}
 \min\!\left(\left\lfloor\frac{h-1}{2}\right\rfloor,
             \left\lfloor\frac{r-1}{2}\right\rfloor\right)
 =\frac{W^3}{192}+O(W^2).                                \tag{11}
\]
If `h<=2` or `r<=2` this contribution is zero. This is only an upper
bound; no matching lower bound for stable quintuples is claimed.

For a fixed `(h,r)`, any such quintuple requires
`p | Res_Z(H_(h,r),H_(r,0))`. This is a useful finite test only when the
integer resultant is nonzero; nonvanishing for every `(h,r)` is **not**
proved here. Even a nonzero resultant can have large prime divisors. For
example, direct expansion of (6) gives
\[
 \begin{aligned}
 H_{3,11}(Z)&=Z+1871,\\
 H_{11,0}(Z)&=Z^5+6435Z^4+3889578Z^3+453714470Z^2
                    +10431670821Z+29985521895,\\
 H_{11,0}(-1871)&=2^{22}3^5 5^2\,7\,17\,59\,179.
 \end{aligned}                                           \tag{12}
\]
For this pattern the span is 28. Among primes `p>28`, only 59 and 179
can work. At 179, `Z=-1871=98=2*7^2` is a nonsquare because
`179=3 (mod 8)`. At 59, `Z=17=28^2`, the sum is `x+y=30`, and the
unique admissible pair is `(x,y)=(1,29)`. The induced gap is 28 and
**the target is 1**:
\[
 R_{28}(1)=\{1,4,15,26,29\}\quad(p=59).                  \tag{13}
\]
For instance the corresponding factorial pairs have values
`1,24,58,27,1`, respectively. Thus (13) is an actual nonwrapping,
target-1 stable quintuple. The four-subset `1,4,15,26` is non-stable.

## 3. Three curves and a concrete bad characteristic

Use the symmetric coordinates `U=x+y`, `Z=(x-y)^2`. Define the integer
polynomial `D_(m,b)(U,Z)` by
\[
 \frac{\prod_{j=1}^m(U+2b+2j+T)-
       \prod_{j=1}^m(U+2b+2j-T)}{2T}
       =D_{m,b}(U,T^2).                                   \tag{14}
\]
For odd `p` and `x!=y`, `P_m(x+b)=P_m(y+b)` is equivalent to
`D_(m,b)(U,Z)=0`. A quadruple with gaps `(h,r,s)` therefore imposes
\[
 D_{h,0}=D_{r,h}=D_{s,h+r}=0,\qquad Z\ne0.              \tag{15}
\]
The first two curves have no common component when `h+r<p`, including
in bad characteristic; adding the third is overdetermined but does not
make a uniform small number of points automatic. For stable `(h,r,h)`
patterns, the middle polynomial vanishes on the line `U=-(2h+r+1)` and
the other two restrictions agree up to sign. The common zero set is still
finite; it is **not** a common curve component.

For a fixed gap profile, a rigorous exceptional-prime certificate can be
obtained as follows. Let `J` be the ideal over `Q[U,Z,V]` generated by the
three polynomials in (15) and `1-VH`, where `H=Z`, except that for
`h=s` and even `r` take `H=Z(U+2h+r+1)` to remove the stable line. If
`J=(1)`, clearing denominators in a Bezout identity gives a nonzero
integer `N_(h,r,s)` such that every non-stable field solution has
`p | N_(h,r,s)`. This is a conditional algebraic certificate, not an
assertion that `J=(1)` for all profiles. Nor does it control how many
such integers can be divisible by one prime when the gaps grow with `p`.
An empty characteristic-zero locus does not imply an empty locus modulo
all primes greater than the degrees. As a **finite experimental guide**,
`check_higher_root_elimination_478.sage` finds over `Q` that, among all
4,960 profiles with gaps at least 2 and span at most 35, 4,855 have empty
common locus and 105 have only the stable locus after excluding `Z=0`.
It also finds no common factor of `H_(h,r)` and `H_(r,0)` for
`1<=h,r<=100`. No corresponding general characteristic-zero assertion is
proved. Even such an assertion would leave the growth and divisibility of
the certificates `N_(h,r,s)` unresolved in the range `W=p^alpha`.

For an explicit example take `(h,r,s)=(2,4,3)`, span 9. The first
equation gives `U=-3`; the other two become
\[
 D_{4,2}(-3,Z)=24(Z+31),\qquad D_{3,6}(-3,Z)=Z+503.
\]
For `p>9`, a solution requires `p | 472=8*59`. At `p=59`, `Z=28=38^2`
and the admissible pair is `(x,y)=(9,47)`. It gives `d=38`, target 29,
and the non-stable quadruple
\[
 9,11,15,18\in R_{38}(29),\qquad
 R_{38}(29)=\{2,5,9,11,15,18\}.                         \tag{16}
\]
The reflected quadruple is `2,5,9,11`. Thus the extra equation really
can survive at `p>h+r+s`, even at a very small span.

In fact the profiles through span 9 can be classified directly. No gap
is 1 and no root set has two distance-2 pairs. For `p>9`, apart from the
stable `(3,2,3)` profile, the remaining possible profiles and their
necessary characteristic are:

| profile and its reverse | remaining equations after the linear one | consequence for `p>9` |
|---|---|---|
| `(2,3,3)` | `U=-3`; `Z+71=Z+359=0` | `p` divides 288: impossible |
| `(2,3,4)` | `U=-3`; `Z+71=48(Z+139)=0` | `p=17`, but `Z=14` is a nonsquare |
| `(2,4,3)` | `U=-3`; `24(Z+31)=Z+503=0` | `p=59`; the two examples in (16) |
| `(3,2,4)` | `U=-9`; `Z+71=24(Z+31)=0` | `p` divides 40: impossible |
| `(3,3,3)` | successive differences `36(U+7),36(U+13)` vanish | `p` divides 216: impossible |

These rows follow by expanding (14); the coefficients 24, 36, and 48
are nonzero for `p>9`. A profile containing gap 2 has even `d`, so
reflection justifies the reversal. The stable `(3,2,3)` profile has
`U=-9,Z=-71`, giving at most one quadruple; it occurs at `p=19`, with
gap 10, target 9, and roots `0,3,5,8`. This proves, in particular, that
for `p>9` all non-stable quadruples of span at most 9 are exactly the two
in (16) when `p=59`, and none otherwise.

## 4. Multiscale bounds for four and more roots

First record a finite occupancy cap from the fixed-gap pair theorem. For
`k>=1` put
\[
 A_k=\frac{k(k-1)}2,\qquad B_k=\frac{k(k-1)(k+1)}3.
\]
For an integer `W>=1`, let `k` be the unique integer with
`B_k<=W-1<B_(k+1)`, and define
\[
 U(W)=1+A_k+\left\lfloor\frac{W-1-B_k}{k+1}\right\rfloor
      =\frac{3^{2/3}}2W^{2/3}+O(W^{1/3}+1).             \tag{16a}
\]
Here `U(W)<=ceil(W/2)<=W`. **Any** interval of `W` integer positions
contains at most `U(W)` roots of a fixed nonzero fiber `R_d(a)`. Indeed,
write the consecutive root gaps
in the interval as `g_i`. For each `h`, there are at most `h-1` gaps with
`g_i=h`, even if we count pairs in all targets at that `d`. Their sum is
at most `W-1`. Among multisets of a given number of gaps subject only to
these multiplicity bounds, the cheapest is obtained by filling lengths
`2,3,...` in order. The numbers `A_k,B_k` are respectively the number and
total length after filling through `k`, proving (16a). This is the exact
optimum for that **gap-multiplicity relaxation**, not a claim that every
such extremal multiset occurs for actual factorial roots.

Let `F` be any collection of pairs `(d,a)` with `a!=0`, and put
\[
 S_F=\sum_{(d,a)\in F}|R_d(a)|.
\]
Let `T_j(W;F)` be the corresponding local `j`-root count. We prove
\[
 \begin{aligned}
 T_4(W;F)&\ll\min\{W^4,W^3 S_F^{1/4}\},\\
 T_5(W;F)&\le108 W^4(1+\log(2W)),\\
 T_j(W;F)&\ll_j W^{(2j+2)/3}\qquad(j\ge6\text{ fixed}).
 \end{aligned}                                           \tag{17}
\]
The first count is zero when `S_F=0`. In particular, since the all-target
mass is `sum_d(p-d)=p(p-1)/2`, (17) implies the bounds in the outcome.
For the target-1 family, the known `C2=O(p^(3/2))` also gives
`S_F=O(p^(3/2))` after allowing starts 0, so
`T_4(W;F)<<min(W^4,p^(3/8)W^3)`; this use of the known bound is not a
new improvement of `C2`.

**Proof, including finite constants.** Use the two grids of length-`2W`
integer boxes starting at multiples of `2W` and at `W` modulo `2W`,
intersected with each actual start interval. Every tuple of span at most
`W` lies in a box of at least one grid. For one grid, let `N(t)` count
triples `(d,a,box)` with occupancy at least `t`. Plain mass gives
`N(t)<=S_F/t`.

For `4<=t<=2W`, split every occupied box being counted into
`K=floor(t/3)` consecutive subboxes, each of length at most
`ell=ceil(2W/K)`. If their occupancies are `v_i`, then
\[
 \sum_i{v_i\choose3}\ge\sum_i(v_i-2)_+
 \ge t-2K\ge t/3.
\]
The counted subbox triples are distinct in the all-target triple total.
Since `K>=t/5` and `t<=2W`, `ell<=12W/t`. Applying (3), with the span
capped at `p-1` if necessary, yields
\[
 \boxed{\quad N(t)\le\min\!\left(\frac{S_F}{t},
                 \frac{1296W^4}{t^5}\right).\quad}       \tag{18}
\]
This applies separately to either grid.

For any occupancy `u`,
`binom(u,j)=sum_(t=j)^u binom(t-1,j-1)`. The occupancy cap (16a) makes
`N(t)=0` for `t>U(2W)`. Summing over both grids and using (18) gives the
finite bound, for every integer `j>=4`,
\[
 T_j(W;F)\le2\sum_{t=j}^{U(2W)}{t-1\choose j-1}
            \min\!\left(\frac{S_F}{t},\frac{1296W^4}{t^5}\right).
                                                              \tag{19}
\]
An empty sum is zero. For `j=4`, the second term alone and
`sum_(t>=4)t^(-2)<=1/3` give `T4<=144W^4`. Splitting at
`t` of order `W/S_F^(1/4)` gives the other fourth-moment term in (17).
For `j=5` we obtain the sharper finite version
\[
 T_5(W;F)\le108W^4\sum_{t=5}^{U(2W)}\frac1t
            \le108W^4(1+\log(2W)).                       \tag{19a}
\]
For each fixed `j>=6`, using `binom(t-1,j-1)<<_j t^(j-1)` in (19)
gives `T_j <<_j W^4 U(2W)^(j-5)`, hence the last bound in (17). □

A separate easy consequence of (2) concerns especially short adjacent
gaps. Let `T_j^(<=G)(W)` count only patterns with at least one consecutive
root gap at most `G`. Fix such a gap and one of its neighbors; the
corresponding triple has at most `L(g,h)<=gh/2` realizations. Summing the
remaining gap parameters gives, uniformly for `1<=G<=W<p`,
\[
 T_4^{(\le G)}(W)\ll G^2W^3,\qquad
 T_5^{(\le G)}(W)\ll G^2W^4.                             \tag{20}
\]
Thus any fixed small-gap subfamily is cheaper, but (20) does not control
the bulk where all adjacent gaps grow with `W`.

## 5. Sharp integer windows and the non-reflected condition

For `j>=4`, let `Q_(1,j)^ns(W)` count target-1 `j`-tuples of span at
most `W` that are not stable under (5), including admissible start 0. The
all-target analogues `Q_(all,j)^ns(W)` are defined similarly. Abbreviate
`Q_1^ns=Q_(1,4)^ns` and `Q_all^ns=Q_(all,4)^ns`. Plain fourth moments cannot beat
`p^(3/2)` even if the *total* all-target bound `T4(W)<<W^3` were proved:
there are about `p^2/W` boxes, and the fourth-moment term is then
`(p^6 W^3/W^3)^(1/4)=p^(3/2)`. The stable contribution in (8) explains
why a uniform total bound better than `W^3` is unavailable. But stable
quadruples must straddle their reflection center, and can be removed as
follows.

For each `d`, partition `[0,q-d]` into intervals of `W` integer positions
starting at 0. If `d` is even, remove the unique box containing
`n=(q-d)/2`; remove no box for odd `d`. A stable quadruple in an even
fiber has its center between its extreme roots, hence cannot be contained
in any remaining box. Let
\[
 B_p(W)=\sum_{d=1}^q\left\lceil\frac{p-d}{W}\right\rceil
       \le\frac{p(p-1)}{2W}+p,\qquad
 B_{\rm off}(W)=B_p(W)-q/2.                              \tag{21}
\]
The second expression is exact: precisely one box is removed for each
even `d`. Also, if `q=AW+R` with `0<=R<W`, then
`B_p(W)=WA(A+1)/2+(A+1)R`.

### 5.1 The target-1 center is small

For any **fixed** nonzero target `a`, uniformly in the integer offset `k`,
the number of even `d` and admissible roots `x=n+k` in `R_d(a)` is at
most, for every integer `K>=1`,
\[
 M_p(K):=1+\frac{q}{2(K+1)}+K(K+1)\ll p^{2/3}             \tag{22}
\]
when `K` is chosen of order `p^(1/3)`. Indeed `d=q-2n`, and Wilson gives
\[
 P_d(n+k)=\frac{(-1)^{n-k+1}}{f_{n-k}f_{n+k}}.
\]
If two solutions `n,n+t` have the same fixed target `a`, division gives
\[
 P_t(n-k)P_t(n+k)=(-1)^t.                                \tag{23}
\]
This is a monic degree-`2t` equation in `n`, with at most `2t` roots.
Count consecutive solution gaps at most `K` using (23), and larger ones
using the interval `0<=n<=q/2`; this proves (22). All factorial arguments
are in `[0,q]`. The fixed target cancels in (23): the same proof does
**not** apply if the target is allowed to vary with `d`.

Each removed box has `|x-n|<W`, so the total removed target-1 mass is at
most `(2W-1)M_p(K)`.

### 5.2 Exact finite moment inequality

For integers `B>=1,E>=0`, set
\[
 \mathfrak M_4(B,E)=Bt+
 \left\lfloor\frac{E-B{t\choose4}}{{t\choose3}}\right\rfloor,
 \quad t=\max\left\{u\ge3:B{u\choose4}\le E\right\}.   \tag{24}
\]
This is exactly the maximum of `sum u_i` over `B` nonnegative integer
occupancies with `sum binom(u_i,4)<=E`: by discrete convexity of
`binom(u,4)`, a balanced occupancy vector minimizes that sum for fixed
total occupancy. In particular,
\[
 \mathfrak M_4(B,E)\le3B+
 \min\{E,(24B^3E)^{1/4}\}.                              \tag{25}
\]
The first term in the minimum uses `binom(u,4)>=(u-3)_+`; the second
uses `binom(u,4)>=(u-3)_+^4/24` and Hölder.

The same argument gives the exact **capped** extremizer for every
integer `j>=2`: if `B>=1`, `E,U>=0` are integers and
\[
 t_j=\max\left\{u\ge j-1:B{u\choose j}\le E\right\},
 \quad
 \mathfrak M_j(B,E;U)=\min\!\left\{BU,\ Bt_j+
       \left\lfloor\frac{E-B{t_j\choose j}}{{t_j\choose j-1}}\right\rfloor
 \right\},                                                \tag{25a}
\]
then `M_j(B,E;U)` is exactly the maximum total occupancy of `B` boxes
with `0<=u_i<=U` and `sum binom(u_i,j)<=E`. If the uncapped optimum is
less than `BU`, a balanced optimizer respects the cap; otherwise the
all-`U` occupancy is feasible. In particular
\[
 \mathfrak M_j(B,E;U)\le(j-1)B+
 \min\!\left\{E,(j!B^{j-1}E)^{1/j}\right\}.              \tag{25b}
\]

Let `E_(j,off)(W)` be the sum of `binom(u,j)` over the remaining
target-1 boxes, and put `E_off=E_(4,off)`. For every `j>=4`, these boxes
contain only non-stable selected `j`-tuples, whose spans are at most
`W-1`; hence `E_(j,off)(W)<=Q_(1,j)^ns(W-1)`. Using (16a) as the cap and
also for the removed boxes gives the fully finite inequalities
\[
 \boxed{\quad
 \begin{aligned}
 C_2&\le\sum_d|R_d(1)|\\
 &\le\min\!\left\{(2W-1)M_p(K),\ \tfrac q2 U(W)\right\}
       +\mathfrak M_j\big(B_{\rm off}(W),E_{j,\rm off}(W);U(W)\big)\\
 &\le(2W-1)M_p(K)+
       \mathfrak M_j\big(B_{\rm off}(W),Q_{1,j}^{\rm ns}(W-1);U(W)\big)
 \qquad(j\ge4).
 \end{aligned}\quad}                                      \tag{26}
\]
If `W=1`, interpret `Q_(1,j)^ns(0)=0`. The off-center box count still
includes empty boxes; this only weakens the bound. Unlike a nonintegral
Jensen estimate, (24) and (25a) are exact extremal statements for their
stated occupancy information alone.

### 5.3 Consequences and the open input

Suppose, at one scale `W=asymp p^(2/3)`, that
\[
 Q_1^{\rm ns}(W)\ll p^{2-\eta}\quad\text{for some fixed }\eta>0.
                                                                    \tag{27}
\]
Then (22), (25), and (26) give
\[
 C_2\ll p^{4/3}+p^{3/2-\eta/4}.                           \tag{28}
\]
This is a genuine power saving, but (27) is **open** here. It is enough
to prove the same estimate for the smaller, box-dependent `E_off(W)`;
the stronger all-target statement can replace (27), but is not needed.

More generally, assume for all relevant `p,W` that
`Q_1^ns(W)<<W^(3-delta)`, `0<delta<=1`. Then
\[
 C_2\ll p^{2/3}W+p^2/W+p^{3/2}W^{-\delta/4}.             \tag{29}
\]
Taking `W=asymp p^(10/[3(4+delta)])` balances the first and last terms;
the middle is no larger. This proves the conditional exponent in the
outcome. For `delta>=1`, taking `W=asymp p^(2/3)` gives `O(p^(4/3))`.
Neither this nor the `p^(2/3)` center estimate gives `O(p)`.

There is an analogous criterion for **every fixed moment** `j>=4`. At
one scale `W=asymp p^(2/3)`, the open input
\[
 Q_{1,j}^{\rm ns}(W)\ll p^{(j+8)/6-\eta}
 \qquad(\eta>0)                                           \tag{29a}
\]
would imply `C2 <<_(j,eta) p^(4/3)+p^(3/2-eta/j)`; the same bound for the
smaller box-dependent moment `E_(j,off)(W)` is enough. For example, the
quintuple threshold is `p^(13/6-eta)`. More generally, if uniformly in
the relevant range
\[
 Q_{1,j}^{\rm ns}(W)\ll W^{(2j+7)/5-\delta},\qquad
 0<\delta\le(2j-3)/5,                                    \tag{29b}
\]
then
\[
 C_2\ll_{j,\delta}
 p^{3/2-25\delta/[6(8j-12+5\delta)]}.                    \tag{29c}
\]
To see this, write `alpha=(2j+7)/5-delta`. Equation (26) gives
\[
 C_2\ll_{j,\delta} p^{2/3}W+p^2/W+
                 p^{2-2/j}W^{(\alpha-j+1)/j}.
\]
The first and last terms balance at
`W=asymp p^[10(2j-3)/(3(8j-12+5delta))]`; here `W>=p^(2/3)`, so the
middle term is no larger. For `j=4`, (29c) gives the exponent from (29).
For `j=5`, the unproved target-1 bound `Q_(1,5)^ns(W)<<W^3` would give
`C2<<p^(13/9)`. If the exponent in (29b) is at most 2, taking
`W=asymp p^(2/3)` gives `O(p^(4/3))`.

There is also an all-target quintuple criterion needing only the full-span
scale. Since (11) gives `T_5^sym(p-1)<<p^3`, the open estimate
\[
 Q_{{\rm all},5}^{\rm ns}(p-1)\ll p^{7/2-\delta},\quad\delta>0
                                                              \tag{29d}
\]
would imply
\[
 \sum_{d=1}^q\max_{a\ne0}|R_d(a)|
 \ll p^{7/5}+p^{3/2-\delta/5}.                            \tag{29e}
\]
Indeed use one length-`p-1` box per gap and (25b) with `j=5`; the sum
of the selected fifth moments is at most the all-target `T5`. In
particular, `Q_(all,5)^ns(p-1)<<p^3` would yield `O(p^(7/5))` even for
varying targets. Neither (29a), (29b), nor (29d) is proved here.

For comparison, inserting only the unconditional `T4(W)<<W^4` into an
unremoved-box fourth moment gives at best `O(p^(8/5))`, at
`W=asymp p^(2/5)`; the fifth moment gives the same power with a logarithm.
For each fixed `j>=6`, the unremoved-window estimate from (17) is
\[
 \sum_d|R_d(1)|\ll_j p^2/W+
   p^{2-2/j}W^{(5-j)/(3j)},
\]
whose displayed right side is optimized at `W=asymp p` and gives only
`O_j(p^(5/3-1/(3j)))`. Even inserting the refinement from the
already-known `C2=O(p^(3/2))` gives a fourth-moment bound
`O(p^(51/32))`, still worse than `p^(3/2)`. Thus no unconditional
full-count exponent saving is being hidden in the higher moments.

If the chosen targets are allowed to vary with `d`, remove each central
box using the individual spacing estimate
`1+(W-1)/(K+1)+K(K-1)/2 << W^(2/3)` rather than (22). Consequently an
open all-target hypothesis `Q_all^ns(W)<<W^(3-delta)` would imply
\[
 \sum_{d=1}^q\max_{a\ne0}|R_d(a)|
 \ll pW^{2/3}+p^2/W+p^{3/2}W^{-\delta/4}.                 \tag{30}
\]
For `0<delta<=2/3`, choose `W=asymp p^(6/(8+3delta))` to obtain the
conditional exponent `3/2-3delta/[2(8+3delta)]`; for `delta>=2/3` this
argument gives `O(p^(7/5))`. These statements allow a different maximizing
target at each gap, unlike (22).

A different, explicitly stronger linear target is
\[
 V_4(p):=\sum_{1\le d<q}{c_d\choose4}=O(p).
\]
Indeed `u<=3+binom(u,4)` for every nonnegative integer `u`, so
`C2<=3(q-1)+V4(p)=O(p)`. This is a sufficient moment criterion, not a
bound established here. No uniform average-target-to-target-1 transfer is
assumed.

## 6. A relaxation that saturates the `p^(3/2)` scale

The following construction shows exactly what is **not** enough. It is a
family of functions on `F_p`, not the products `P_d` and not a consistent
factorial-ratio word.

Let `H=floor(sqrt(p))` and `m=floor(H/20)`, for sufficiently large odd
primes. Let `D` consist of odd `d` with `H<=d<=floor(q/2)` and
`d! != +/-1 (mod p)`. Then `|D|=asymp p`. To see this, for either fixed
sign the number of `d` with `d!` equal to that sign is `O(p^(2/3))`:
if two such factorial indices are `h` apart, the first is a root of the
monic degree-`h` polynomial `P_h-1`; count consecutive gaps below and
above `p^(1/3)`.

For `d in D`, put `t_d=H+(d mod H)` and in the domain `[0,q-d]` assign
value 1 to the `m` positions
\[
 1,\ 1+t_d,\ldots,\ 1+(m-1)t_d.
\]
Assign value `-1` to their reflected positions. These two sets are
disjoint and do not contain 0 or `q-d`: their maximum left endpoint is
`<1+p/10`, whereas `q-d>=q/2`. Assign `d!` and `-d!` to the orbit
`{0,q-d}`. Assign the remaining reflection orbits distinct unused
opposite nonzero label pairs. This is possible because `d! != +/-1` and
there are enough sign-pairs in `F_p^*`.

For other odd `d>=3`, use distinct opposite labels on every reflection
orbit, choosing the orbit of 0 to have value `d!` and avoiding `+/-1`
on all other orbits. There are enough sign-pairs: after reserving the
boundary pair and, if distinct, the pair `+/-1`, at least `(p-5)/2`
remain, while there are at most `(p-d)/2-1 <= (p-5)/2` remaining orbits.
For `d=1`, use `F_1(x)=x+1`. For even
`d`, give each reflection orbit a distinct nonzero label, use `d!` on the
orbit of 0, and avoid label 1 on the other orbits. Put every function
identically zero outside its indicated domain. The available label count
is at least the orbit count in each case. In particular these functions
have the exact zero set `-1,...,-d`, the actual boundary value `d!`, and
`F_d(q-d-x)=(-1)^d F_d(x)`.

Every nonzero fiber has size at most `d`. For fixed `d,h`, the total
number of same-fiber pairs at distance `h` is at most `h-1`: for selected
odd `d` it is at most `2m` and is nonzero only when `h` is a multiple of
`t_d>=H`; even `d` has at most one reflected pair at each even distance;
the other fibers are singletons. The target-1 mass with starts `x>=1` is
\[
 \widetilde S_1=m|D|+O(p^{2/3})\asymp p^{3/2}.          \tag{31}
\]
The error comes only from the boundary orbits with `d! = +/-1`. In fact,
for even `d` the only possible target-1 roots are the two boundary points
`0,q-d`, and for each signed offset from the center at most one `d` can
contribute. Thus this model also satisfies the target-1 center estimate
(22), even with the right side replaced by 1.

Remarkably, the **full per-profile global triple bound (2)** also holds
for this artificial family. Each nontrivial triple is in one of the two
progressions at a selected `d`; if its gaps are `h=j t_d,r=k t_d`, it
contributes `m-j-k` per progression. Each value of `t_d` is used by at
most `H` selected gaps. Writing `g=gcd(h,r)`, the number of possible
`t_d` is at most `g/H`, since each divides `g`. If any occurs then
`h,r,g>=H`, so
\[
 \widetilde T_3(h,r)\le2mH\frac{g}{H}
 \le\frac{Hg}{10}\le\frac{g^2}{10}
 \le\frac{hr}{4}\le L(h,r).                             \tag{32}
\]
The last inequality follows from
`h+r+g<=3hr/H` for `H>=6`.

For every fixed `j>=4`, every target-1 `j`-tuple in this model lies in one
of the selected progressions, hence is non-stable because its `d` is odd.
For sufficiently large `p` depending on `j`, and every integer
`2(j-1)H<=W<=p-1`, put
\[
 L=\min\!\left\{\left\lfloor\frac{W}{2H}\right\rfloor,
                  \left\lfloor\frac m2\right\rfloor\right\}.
\]
Each selected progression has at least `(m-L) binom(L,j-1)` and at most
`m binom(floor(W/H),j-1)` such `j`-tuples. The first count chooses a first
index and `j-1` among its next `L` progression positions; the second
allows all positions at distance at most `W/H` steps. Since `L asy W/H`
throughout the stated range, `|D| asy p`, and `H asy p^(1/2)`,
\[
 \boxed{\quad
 \widetilde Q_{1,j}^{\rm ns}(W)
   \asymp_j p^{(4-j)/2}W^{j-1}.
 \quad}                                                   \tag{33}
\]
In particular, for **all** `6H<=W<p`, the model has
`Q_tilde_1^ns(W) asy W^3`. At `W asy p^(2/3)`, (33) is of order
`p^((j+8)/6)`, exactly the threshold in (29a); at `W asy p^(5/6)` it is
of order `W^((2j+7)/5)`, exactly the exponent in (29b). For `j=5` and
`W=p-1`, it is of order `p^(7/2)`, saturating (29d) as well.

The construction uses the actual boundary factorials but does **not**
satisfy the cross-gap identities that make all `P_d` products of the same
ordered factors. For example, if those identities and `F_1(x)=x+1` held,
then all selected `F_d(1)=1` would force `f_(d+1)=1` for `gg p` indices,
contradicting the elementary `O(p^(2/3))` factorial-fiber bound. Thus
(31)--(33) do not refute any claim about the genuine factorial sequence;
they show why a proof must exploit further arithmetic, not just (2),
reflection, and the listed capacity constraints.

## 7. Finite checks and status

`python3 Submission/check_higher_root_energy_478.py` checks the all-target
triple and symmetric degree bounds for 24 primes through 101; verifies
the span-9 classification through 199, the two finite saturation
examples, the integer identities in (12), and the exact `p=59` fibers;
checks the gap-packing cap by finite knapsack and the capped moments (25a)
by exhaustive box occupancies for `j=4,...,7`; and checks (26) and (22)
against actual fixed-target roots for `j=4,5,6`. It also tests finite
instances and several scales of the explicitly nonfactorial construction
in Section 6, and verifies the displayed exponent identities with rational
arithmetic. The optional command
`sage Submission/check_higher_root_elimination_478.sage` produces the
finite characteristic-zero experiment described in Section 3. Computation
is used for guidance and error detection only; the general assertions above
have independent derivations.

For illustration, the following use actual factorials, with
`W=round(p^(2/3))`. `V4` excludes the artificial start 0; the local
quadruple columns include it, as in the geometric definition.

| p | W | C2 | V4 | stable local 4 | non-stable local 4 | local 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 101 | 22 | 47 | 0 | 0 | 0 | 0 |
| 1,009 | 101 | 534 | 34 | 0 | 0 | 0 |
| 10,007 | 464 | 4,942 | 668 | 1 | 10 | 2 |
| 100,003 | 2,154 | 50,247 | 6,454 | 7 | 0 | 0 |
| 1,000,003 | 10,000 | 500,145 | 62,263 | 6 | 0 | 0 |

These few values do not prove (27), `V4=O(p)`, a Poisson law, or any
new all-prime exponent. The open step is a genuinely uniform arithmetic
estimate for non-reflected solutions of all three divided-difference
conditions, with the target-1/nonwrapping constraint treated honestly.
