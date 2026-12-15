# Global interactions of factorial gap roots

## Status and notation

No proof or disproof of Erdős 478 is obtained, and no bound better than
`C2=O(p^(3/2))` is claimed for the *full* factorial collision count. The
original density assertion would not follow from `C2=O(p)` alone. Nor does
that density assertion by itself give a second-moment asymptotic.

There is, however, a genuine all-prime **global arithmetic estimate** below:
three aligned roots impose two coprime equations with transverse common
points at infinity, yielding an `O(D0+N^(4/5))` total for arbitrary nonzero
targets and `D0` gaps whose total available start-interval length is `N`.
In particular, this gives an `L^(8/5)` long-gap bound, improving the
elementary `L^(5/3)` bound in the parameter `L`. It does **not** improve
the exponent of full `C2`: for all gaps it gives `p^(8/5)`, weaker than
the known `p^(3/2)` estimate.
No literature-wide novelty claim is made for the new-looking estimates.

Let `p` be an odd prime, `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and

\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 R_d(a)=\{x\in\mathbb F_p:P_d(x)=a\},\quad a\ne0.
\]

For `1<=d<=q` a root has a unique representative
`0<=x<=q-d`: outside this interval one of the factors is zero. Thus all
translations and differences below are **ordinary, nonwrapping integer
translations** of these representatives. Write `rho_d(a)=|R_d(a)|` and

\[
 c_d=\#\{1\le n<n+d\le q:f_n=f_{n+d}\},\qquad
 C_2=\sum_{d=1}^{q-1}c_d.
\]

In particular `c_d=rho_d(1)-1_{d! = 1}` for `d<q`, and `c_1=0`.
`Submission/Spec.lean` was not modified.

## 1. Local interaction of *different* gap roots

Suppose two actual collision edges are `(x,y)` and `(x+h,y+k)`, with all
four indices in `[0,q]`, `x<y`, and `h,k>=0`. The factorial recurrence gives

\[
 P_h(x)=P_k(y),\qquad y=x+d.                              \tag{1}
\]

Equivalently, with `e=d+k-h`, the roots in
`R_d(1) intersect (R_e(1)-h)` that remain in the nonwrapping range satisfy
`P_h(x)=P_k(x+d)`. If `h!=k` this nonzero polynomial has degree
`max(h,k)`; if `h=k>0` it has degree `h-1` and leading coefficient
`-h*d`, nonzero modulo `p`. Hence the intersection has at most

\[
 \begin{cases}\max(h,k),&h\ne k,\\ h-1,&h=k>0.\end{cases} \tag{2}
\]

This uses the **ordered factors** `x+1,x+2,...`; it is not a consequence
of unrelated root-count bounds. For example, no `R_d(1)` has two
nonwrapping roots whose starts differ by 1. More generally (2) also holds
for a common arbitrary nonzero target in place of 1.

At a common start, the composition identity gives the exact relation

\[
 P_d(x)=P_{d+h}(x)=1
 \quad\Longleftrightarrow\quad
 f_x=f_{x+d}=f_{x+d+h}.                                  \tag{3}
\]

In the original index range,

\[
 \sum_d|R_d(1)\cap R_{d+h}(1)\cap[1,q]|=
 \sum_{z\in R_h(1)\cap[1,q-h]}
       \#\{1\le x<z:f_x=f_z\}.                            \tag{4}
\]

The sum of (4) over `h` is exactly `C3=sum_a binom(r(a),3)`.
For each fixed `h`, (4) and the elementary maximum-fibre bound below give
`O(h p^(2/3))`. Adjacent root sets are disjoint: `R_d(1) intersect
R_(d+1)(1)=empty`. They are **not** all disjoint: modulo 101,
`18! = 21! = 23! = 26`, giving a common root of `P_3-1` and `P_5-1`.

## 2. A global triple-overlap theorem, even after summing over targets

For positive `h,r` with `h+r<p`, put

\[
 L(h,r)=\left\lfloor
 \frac{(h-1)(r-1)-(\gcd(h,r)-1)}2\right\rfloor.           \tag{5}
\]

**Theorem.** Uniformly in the odd prime `p`,

\[
 \boxed{\quad
 \sum_{d=1}^{p-1}\sum_{a\ne0}
 \#\{x,x+h,x+h+r\in R_d(a)\}\le L(h,r).\quad}           \tag{6}
\]

Here the three root representatives are required to be in increasing
integer order and to lie in `[0,p-d-1]`. The target `a` and the gap `d`
are both summed over. This is a global `l1` bound for triple overlaps,
not merely a bound for one fixed pair of polynomials.

**Proof.** If `x,x+h,x+h+r` are roots with the same nonzero target, put
`y=x+d`; then `0<=x<y`, `y+h+r<p`, and the two product identities

\[
 \begin{aligned}
 P_d(x+h)P_h(x)&=P_d(x)P_h(y),\\
 P_d(x+h+r)P_r(x+h)&=P_d(x+h)P_r(y+h)
 \end{aligned}
\]

imply

\[
 P_h(x)=P_h(y),\qquad P_r(x+h)=P_r(y+h).                 \tag{7}
\]

Conversely, (7) implies equality of the three nonzero `P_d` values in the
stated range. The map `(d,x,a) -> (x,y)` is injective: `d=y-x` and
`a=P_d(x)` are determined. It remains to count unordered off-diagonal
solutions of (7) in the full field.

For `j<p` and `b in F_p` let

\[
 G_{j,b}(X,Y)=\frac{P_j(X+b)-P_j(Y+b)}{X-Y},\qquad
 c_{j,b}=b+\frac{j+1}{2}.
\]

If `h=1` or `r=1`, one of the divided differences is the nonzero
constant 1 and there are no solutions. Otherwise the curves in (7) have
degrees `h-1` and `r-1`. At infinity `G_(j,b)=0` has the distinct points
`[zeta:1:0]`, where `zeta^j=1` and `zeta!=1`. Each is smooth, and its
tangent is

\[
 X-\zeta Y-c_{j,b}(\zeta-1)Z=0.                            \tag{8}
\]

For the curves `G_(h,0)` and `G_(r,h)`, the two centers differ by
`(h+r)/2 != 0` in the field. Thus their tangents differ at every common
point at infinity. They have no common component: such a component would
meet the line at infinity and give the same local branch and tangent for
both smooth curves. The common infinity points number `gcd(h,r)-1`, and
all are transverse. Bézout therefore leaves at most
`(h-1)(r-1)-(gcd(h,r)-1)` affine intersection points, even before removing
the diagonal. Off-diagonal points occur in swapped pairs, proving (5)--(6).
The characteristic hypotheses are essential: `h,r<p` makes the points at
infinity simple, and `h+r<p` makes the centers distinct. □

For example `L(2,2)=0`, and `L(2,3)=1`. There is also a forced-quartet
structure, valid even at the singleton target: if `x,x+2,x+2+r` are in
some `R_d(a)`, then `d` is even, `x>=r`, and `x-r` is a fourth root in the
same `R_d(a)`. Indeed `P_2(x)=P_2(x+d)` forces `2x+d+3=p`; the endpoint
restriction gives `x>=r`, and the exact root reflection

\[
 P_d(p-d-1-z)=(-1)^dP_d(z)
\]

sends `x+2+r` to `x-r`. In fact every even `d<=p-3` has exactly one
pair at spacing 2, namely with start `x=(p-d-3)/2`, for the target
`a=P_d(x)` determined by that gap; no odd `d` has such a pair. The fibre
containing this pair has even size, since reflection pairs all its roots
and its fixed point `x+1` cannot also be a root. Thus target-independent
pairwise repulsion already fails for `(p-3)/2` actual gap/target pairs.
This is genuine interval structure, but by itself it does not control the
total number of target-1 gaps.

The `L(2,3)=1` cap is genuinely sharp for the **all-target** problem: at
`p=19`, `d=10`,

\[
 P_{10}(3)=P_{10}(5)=P_{10}(8)=9.
\]

More generally, the two ratio equations for spacings 2 and 3 reduce to
`x+y=-3` and `x^2+3x+20=0`, with discriminant `-71`. For infinitely many
primes splitting `Q(sqrt(-71))`, they have one admissible unordered pair.
The induced target is whatever `P_(y-x)(x)` happens to be; this does **not**
prove that it equals the singleton target 1.

Summing (6) over `h,r>=1` with `h+r<=W`, and using
`sum (h-1)(r-1)=binom(W,4)`, gives the clean all-target inequality

\[
 \boxed{\quad
 \sum_{d,a\ne0}\#\{x<y<z\in R_d(a):z-x\le W\}
       \le \tfrac12\binom W4,\quad W<p.\quad}             \tag{9}
\]

All positions are nonwrapping. The right side is independent of `p`.

### Sharpness of the all-target overlap mechanism

The estimate (6) is not just sharp for `(h,r)=(2,3)`: for **every fixed**
`W` there is a positive-density set of primes, with arbitrarily large `p`,
for which (6) is equality simultaneously for all `h,r>=1`, `h+r<=W`.
Indeed, writing

\[
 M(W)=\frac12\sum_{h+r\le W}
        \big((h-1)(r-1)-(\gcd(h,r)-1)\big),
\]

the all-target total in (9) is always at most `M(W)` and equals it for
the primes just described. Here

\[
 \boxed{\quad M(W)=\frac12\binom W4-
          \frac12\sum_{h+r\le W}(\gcd(h,r)-1)
          =\frac{W^4}{48}+O(W^3).\quad}                    \tag{9a}
\]

The summands are integers: their numerators are even. The error follows
from `sum_(h,r<=W) gcd(h,r) << W^2 log W`. Thus no uniform
`O(W^(4-epsilon))` bound for the all-target triple sum is possible, even
when `p` is allowed to be arbitrarily large relative to `W`. This does not
rule out additional savings for the single target 1, for only selected
gaps, or when `W` and `p` are required to be comparable powers.

**Proof of sharpness.** Work first over `C`, with

\[
 F(z)=\prod_{a=1}^{h}(z+a),\qquad
 G(z)=\prod_{b=h+1}^{h+r}(z+b).
\]

Assume `h,r>=2`. Every off-diagonal solution of `F(x)=F(y), G(x)=G(y)`
has `y=conj(x)` and `x` nonreal. First, neither common value is zero:
if `F(x)=F(y)=0`, the two points lie among `-1,...,-h`, where `G` is
strictly increasing; if `G(x)=G(y)=0`, they lie among
`-(h+1),..., -(h+r)`, where `F` is strictly monotone.
Now write `x=u+iv`, `y=s+it`. The difference of squared distances to
`-a` is

\[
 |x+a|^2-|y+a|^2=2a(u-s)+u^2+v^2-s^2-t^2.             \tag{9b}
\]

If `u!=s`, the right side is strictly monotone in `a`. Equality of the
nonzero product magnitudes for `F` forces it to take both signs among
`a=1,...,h`, and equality for `G` forces both signs among
`a=h+1,...,h+r`. The two ordered intervals are disjoint, a contradiction.
Thus `u=s`, and either product-magnitude equality gives `v^2=t^2`.
Since `x!=y`, the points are nonreal conjugates.

These affine solutions are all transverse. For nonreal `z=u+iv`,

\[
 \operatorname{Im}\!\left(\frac{F'(z)}{F(z)}
                \overline{\frac{G'(z)}{G(z)}}\right)
 =v\sum_{a=1}^{h}\sum_{b=h+1}^{h+r}
       \frac{a-b}{|z+a|^2|z+b|^2}\ne0.                  \tag{9c}
\]

At a solution `z=x`, both `F(z)` and `G(z)` are nonzero real numbers;
therefore the Jacobian of `F(x)-F(y), G(x)-G(y)` is nonzero. There are
also no diagonal intersections of the divided-difference curves:
`F'` and `G'` have real roots in disjoint intervals, by Rolle's theorem.
Together with the transverse intersections at infinity from the proof of
(6), Bézout gives exactly

\[
 (h-1)(r-1)-(\gcd(h,r)-1)
\]

distinct off-diagonal ordered affine solutions over `C`. This also proves
the evenness asserted above. When `h=1` or `r=1` the count is zero.

For a fixed `W`, all these finitely many solutions have algebraic
coordinates. Let `K` be a finite Galois extension containing them all.
By Chebotarev, a positive-density set of primes splits completely in `K`.
After excluding finitely many primes, every solution reduces to a distinct
off-diagonal field solution, and neither coordinate reduces to any of
`-1,...,-W`: the corresponding algebraic numbers are nonzero because the
complex coordinates are nonreal. For such a prime, orient each pair by its
least representatives `0<=x<y`; then `y+W<p`. Put `d=y-x` and
`a=P_d(x)`. Equation (7) and the product identity give the desired three
nonwrapping roots in `R_d(a)`. The injection in the proof of (6) shows
that every upper bound is attained, simultaneously for all `h+r<=W`. □

The saturation is observable in the actual numeric factor order: for
`(W,p)=(5,19),(6,101),(7,1039)`, the total numbers of triples are
respectively `2,5,15`, exactly `M(W)`. The targets vary; none of this
asserts saturation at target 1. Nor does sharpness of the total *triples*
prove that the arbitrary-target l1 bound (10) is optimal.

## 3. An unconditional restricted-gap and arbitrary-target l1 bound

**Corollary.** Let `D` be any set of gaps in `{1,...,p-1}`, with
`D0=|D|>=1`, and choose *arbitrary* nonzero targets `a_d`, independently
for each gap. Define

\[
 N=\sum_{d\in D}(p-d),\qquad S=\sum_{d\in D}\rho_d(a_d).
\]

Then

\[
 \boxed{\quad S\le(2+2^{1/3})(D_0+N^{4/5}).\quad}        \tag{10}
\]

In particular,

\[
 \sum_{d=1}^{p-1}\max_{a\ne0}\rho_d(a)\ll p^{8/5}.      \tag{11}
\]

The maximum may be taken separately at each `d`. The target-zero case is
excluded: `P_d` has `d` zero roots, most of them outside the nonwrapping
factorial range, and (10) is false for arbitrary zero targets.

**Proof of (10).** Partition the `p-d` available root positions for each
chosen gap into intervals of length at most `W`. There are

\[
 B=\sum_{d\in D}\left\lceil\frac{p-d}{W}\right\rceil
 \le N/W+D_0
\]

boxes. Let `u_i` be the number of selected roots in box `i`.
Every triple in a box has span at most `W-1`, so (9) gives

\[
 \sum_i\binom{u_i}3\le\tfrac12\binom{W-1}4.
\]

For nonnegative integers `u`, `binom(u,3)>=(u-2)_+^3/6`. Hölder gives

\[
 S\le 2B+\left(3B^2\binom{W-1}4\right)^{1/3}.            \tag{12}
\]

Choose `W=ceil(N^(1/5))`; this is at most `p`, and `W<=2N^(1/5)`.
Using `binom(W-1,4)<=W^4/24` in (12) and `B<=D0+N^(4/5)` gives (10). □

**Where the saving is real.** For `H=floor(p^(3/4))`, (10) gives

\[
 \sum_{d\le H}\max_{a\ne0}\rho_d(a)\ll p^{7/5}.         \tag{13}
\]

The degree bound alone gives `p^(3/2)` here. The standard stronger
individual spacing bound `rho_d(a) << (p-d)^(2/3)` gives only
`p^(17/12)`. For singleton target `a_d=1`, the new estimate also improves
the combination of that pointwise bound and the known full `C2=O(p^(3/2))`
bound for gap-set sizes `D0=p^alpha` with `2/3<alpha<7/8`. The full `C2`
baseline is *not* asserted for independently varying targets.

For the tail `p-L<=d<=p-1`, `N=L(L+1)/2`, so, even with a different
nonzero target at every gap,

\[
 \boxed{\quad
 \sum_{d=p-L}^{p-1}\rho_d(a_d)\ll L^{8/5}.\quad}         \tag{14}
\]

The individual-root estimate summed over these gaps gives `O(L^(5/3))`.
For actual collision counts the left side of (14) is an upper bound after
choosing every target as 1. The improvement in the tail exponent is `1/15`;
it is not an improvement of the full `C2` exponent.

There is also a full-gap consequence for *overlap multiplicities*. Let
`K(t)=#{d:c_d>=t}`. Combining (10) with the known `C2=O(p^(3/2))` gives,
for every integer `t>=1`, the explicit estimate

\[
 K(t)\le\min\left(p,\frac{2p^{3/2}}t,
                        \frac{7^5p^4}{t^5}\right).       \tag{14a}
\]

Indeed, take the selected set of `K(t)` gaps in (10), use `N<=pK(t)`,
and absorb the linear `K(t)` term for `t>=7`, since `2(2+2^(1/3))<7`.
For `t<7` the third bound follows from `K(t)<=p`. The middle bound follows
from (15) below with `H=ceil(sqrt(p))`, giving `C2<=2p^(3/2)`.
Since `sum_d c_d^2=sum_(t>=1)(2t-1)K(t)`, splitting the sum at `p^(1/2)`
and `p^(5/8)` gives the unconditional global bound

\[
 \boxed{\quad \sum_d\binom{c_d}{2}\ll p^{17/8}.\quad}     \tag{14b}
\]

For example, `(5/2)+(8/3)7^5` is a valid absolute implied constant in
(14b); it is not optimized.

This counts equal-gap pairs of collisions, or equivalently the aligned
parallelograms in §5. It improves the immediate combination
`(max c_d) C2 << p^(2/3+3/2)=p^(13/6)` by exponent `1/24`. It is still
above `p^2`, the threshold needed for the Cauchy reduction in §5 to save
a power of the full `C2` bound.

For comparison, to prove the individual estimate, if both `x` and `x+k`
are roots of `P_d-a`, then `P_k(x+d)=P_k(x)`. This polynomial difference
has degree `k-1` and nonzero leading coefficient `kd`. Counting consecutive
root gaps at most `K` and larger than `K` yields the explicit bound

\[
 \rho_d(a)\le1+\frac{p-d-1}{K+1}+\frac{K(K-1)}2.
\]

## 4. Why this does not yet improve full C2

For `S_H=sum_(1<=d<=H)c_d`, the exact sliding-window inequality is

\[
 q+2C_2\le\frac{q+H-1}{H^2}
 \left(qH+2\sum_{d<H}(H-d)c_d\right),                    \tag{15}
\]

so, for `H<=q`,

\[
 C_2\ll p^2/H+(p/H)S_{H-1}.                               \tag{16}
\]

A bound `S_H<<H^(2-delta)` in the appropriate growing range, in particular
at `H` of order `p^(1/(2-delta))`, would imply

\[
 C_2\ll p^{2-1/(2-\delta)}\qquad(0<\delta\le1).          \tag{17}
\]

But inserting (10), namely `S_H<<H+(pH)^(4/5)`, into (16) gives at best
`O(p^(8/5))`, not a saving over `p^(3/2)`. The existing nonnegative
weighted-window calculation from `Submission/DiscreteLogFourier478.md`
gives the stronger

\[
 C_2\le\frac{\pi}{4\sqrt2}p^{3/2}+O(p).
\]

The `p^(3/2)` exponent is already in Garaev--Luca--Shparlinski,
*Character Sums and Congruences with n!*, Theorem `AverValues`; the
constant is not claimed new. Inequality (10) is genuinely stronger for
some restricted gap families, not for the full target-1 collision sum.

There is also a rigorous **actual-factorial obstruction** to an
unqualified short-gap estimate. For every fixed `H,K`, there are arbitrarily
large primes for which all `P_d-1`, `2<=d<=H`, split completely, and all
roots for `1<=d<=H` are mutually `K`-separated in `F_p`, including roots
from different degrees. Nonetheless

\[
 \sum_{d\le H}c_d=\sum_{d=2}^H d=H(H+1)/2-1.             \tag{18}
\]

Proof: `F_d=P_d-1` is irreducible over `Q`. In a monic nontrivial integer
factorization `F_d=GH`, `G(-j)H(-j)=-1`, so `G+H` vanishes at `d` points
although it is a nonzero polynomial of degree `<d`. Thus all translated
polynomials `F_d(X+s)` in any finite collection are irreducible and are
pairwise distinct unless both degree and shift agree. Their pairwise
resultants are nonzero; their discriminants are nonzero. By Chebotarev,
infinitely many primes split the compositum of the splitting fields of
`F_1,...,F_H`. Exclude the finitely many resultant/discriminant divisors,
and take `p>H!+1`. All roots are distinct, mutually `K`-separated, and
none for `d>=2` is the excluded start 0. This proves (18).

Taking `H=K` tending to infinity rules out a uniform `O(H^(2-delta))`
estimate without a restriction relating `H` to `p`, even under extreme
root separation and the genuine factorial order. These splitting primes
may be enormous relative to `H`; this **does not** refute an estimate in
(17)'s critical polynomial-size range. A finite example is `p=449`,
where the roots at degrees 2, 3, 4 are respectively
`{164,282}`, `{54,192,197}`, and `{18,68,376,426}`. Together with the
root 0 of degree 1, all are mutually 4-separated.

## 5. A precise non-reflected-parallelogram criterion

For `1<=h<=q-2`, set

\[
 A_h=\sum_d\#\{x,x+h\in R_d(1)\cap[1,q]\}
 =\#\{1\le x<y\le q-h:
      f_x=f_y,\ f_{x+h}=f_{y+h}\}.
\]

Then

\[
 Q:=\sum_d\binom{c_d}2=\sum_h A_h.                        \tag{19}
\]

The equality is a bijection: two roots with the same gap form a
parallelogram of equal-factorial edges. Actual ordered factors give
`A_1=0`, and every term of `A_h` satisfies `P_h(x)=P_h(y)`.

For even `h` let `B_h` be the subset of `A_h` on the forced reflection
line `x+y+h=q`; for odd `h` this line cannot occur because reflection
changes `P_h`'s sign. Put `B=sum_(h even) B_h` and `V=Q-B`. Wilson shows

\[
 B=\frac{C_{\rm even}^{\circ}-C_{\rm cent}}2\le\frac{C_2}{2}. \tag{20}
\]

where `C_even^circ` counts even-gap collisions with `1<=x<y<=q-1`, and
`C_cent` counts those with `x+y=q`. Indeed the involution
`(x,y)->(q-y,q-x)` preserves even-gap collisions, fixes precisely the
central ones, and puts exactly one member of each other orbit in `x+y<q`.
For such a pair `h=q-x-y` is positive and even, and the reflected shifted
edge is automatic. Consequently Cauchy gives the exact sufficient reduction

\[
 \boxed{\quad C_2^2\le(q-1)(2C_2+2V).\quad}               \tag{21}
\]

Thus `V=O(p^(2-delta))` for any `delta>0` would imply
`C2=O(p+p^((3-delta)/2))`, and `V=O(p)` would imply `C2=O(p)`. These are
**conditional criteria**, not estimates established here. They are
sufficient, not claimed necessary.

The first few directions show both the arithmetic and the remaining gap.
At `h=2`, `P_2(x)=P_2(y)` forces `x+y+3=p`; hence `A_2=B_2` and

\[
 A_2=\#\{1\le x<(p-3)/2:f_x=f_{p-3-x}\}\ll p^{2/3}.  \tag{22}
\]

In fact every even `B_h` has this uniform bound. For a reflected solution,
Wilson gives `f_x f_(x+h)=(-1)^(x+1)`. If another solution occurs at
`x+k`, then

\[
 P_k(x)P_k(x+h)=(-1)^k,
\]

whose degree is `2k`. Counting consecutive solution spacings gives, for
any `K>=1`,

\[
 B_h\le 1+\frac{p}{2(K+1)}+K(K+1);                       \tag{23}
\]

choose `K` of order `p^(1/3)`. The `A_2` set need not be empty:
`p=31` has `f_12=f_16=16` and `f_14=f_18=29`.

At `h=3`, putting `u=x+2,v=y+2` gives the conic
`u^2+uv+v^2=1`. For `p>3`, if `chi` is the quadratic character,

\[
 A_3\le\frac{p-\chi(-3)-1-\chi(3)}2.                     \tag{24}
\]

This is only `O(p)`, not a singleton power saving. To prove (24), the
conic has `p-chi(-3)` field points, of which `1+chi(3)` are diagonal;
then divide by two and ignore the factorial and interval restrictions.
Controlling all the higher non-reflection components in (21), at the
singleton target, is the unresolved global step.

The all-target average is much easier but cannot be substituted for it.
If `A_h(a)` counts nonwrapping pairs of roots in each `R_d(a)` at distance
`h`, including start 0, then exactly

\[
 \sum_{a\ne0}A_h(a)=
 \#\{0\le x<y\le q-h:P_h(x)=P_h(y)\}.                   \tag{25}
\]

For odd prime `h<p-2`, the known irreducibility and curve-point estimates
of Grebennikov--Sagdeev--Semchankau--Vasilevskii bound (25) by
`p/2+O(h^2 sqrt(p))`. This is an average over targets; the particular
target 1 cannot be assumed typical. The splitting construction in §4
also exhibits extreme singleton root counts for selected primes.

## 6. Exact computations and scope

`python3 Submission/check_global_collision_478.py` checks 31,332 finite
field-curve signatures, all-target root triples for 24 small primes, and
local cross-gap identities. It verifies the simultaneous saturation in
(9a) at `p=19,101,1039`, the finite `p=449` split-root example, the
`p=101` common root, (20)--(24), and exact factorial counts. It also tests
the finite box inequality for arbitrary-target families and singleton
high-collision level sets. These checks are evidence and error detection,
not substitutes for Bézout or Chebotarev.

The following are actual factorials, with `V=Q-B` from (19)--(21):

| p | C2 | Q | B | V | C3 |
|---:|---:|---:|---:|---:|---:|
| 101 | 47 | 17 | 9 | 8 | 15 |
| 1,009 | 534 | 300 | 147 | 153 | 168 |
| 10,007 | 4,942 | 2,904 | 1,252 | 1,652 | 1,611 |
| 100,003 | 50,247 | 29,463 | 12,529 | 16,934 | 17,148 |
| 1,000,003 | 500,145 | 292,247 | 125,204 | 167,043 | 167,436 |

At the last prime `V/p` is about 0.167, suggestive of `V=O(p)` but in no
sense a proof. The target-dependent issue in (21), and a fortiori the
Erdős support-density limit, remains open.
