# Erdős 478: ordered occupancy, Frobenius, and Wilson-compressed gcds

## Status and overview

The limit in `Submission/Spec.lean` is **not proved or disproved**.  In
particular, none of the identities below establishes either a positive
proportion of missing factorials for every prime, or a fixed deviation from
`1-1/e`.  There is nevertheless an exact reduction to **two explicitly
constructed univariate gcd degrees**, of sizes about `p/4` and `p/2`, which
is not the existing conditional inclusion–exclusion/moment reduction.  An
integer bordered determinant and its Smith normal form give a second exact
ordered formula.  A quantitative short-lag obstruction and a countermodel
show exactly what the particularly tempting even/Wilson part fails to see.

All asymptotics in this note concern odd primes.  Set

\[
 q=p-1,\quad m=q/2,\quad f_0=1,\quad f_n=n!\pmod p,\quad
 Q(T)=\prod_{n=1}^q(T-f_n),\quad A=\{f_1,\ldots,f_q\}.
\]

All `r(a)` below are **ordinary integer** multiplicities in the `q`-element
list `f_1,...,f_q`; they lie in `[0,q]`, hence are distinguishable modulo
`p`.  Set `r(0)=0` when convenient.  Put

\[
 r(a)=\#\{1\le n\le q:f_n=a\},\qquad
 \epsilon=(-1)^{m+1},\qquad \iota=\mathbf1_{p\equiv1\ (4)}.
\]

Thus `epsilon=-1` when `iota=1` and `epsilon=1` when `iota=0`;
in constants such as `1/e`, `e` is Euler's number.
No external-web novelty claim is made: DNS was unavailable.  The cited local
sources are in the References.  `Submission/Spec.lean` was not changed.

## 1. An ordered one-pass projector and an integer Smith invariant

Work in the split algebra `R=F_p[T]/(T^q-1)`.  Its elements are functions on
`F_p^*`.  Define

\[
 \delta(T)=-\sum_{j=0}^{q-1}T^j,\qquad M_0(T)=1,\qquad
 M_n(T)=(1-\delta(T))M_{n-1}(nT)\quad(1\le n\le q).     \tag{1}
\]

The coefficient `-1` is correct: `q=-1` in `F_p`, so `delta(a)` is 1
at `a=1` and 0 at every other nonzero field element.  The substitution is
well-defined because `n^q=1`.  By induction, for `x in F_p^*`,

\[
 M_n(x)=\mathbf1_{\{f_k\ne f_nx\;\text{for all }1\le k\le n\}}.
                                                                  \tag{2}
\]

Indeed `f_n=n f_(n-1)`, and the new deletion is at `x=1`.  Consequently
`M_n^2=M_n` in `R`, and at the final step `f_q=-1` gives

\[
 M_q(T)=Q(-T)^{p-1}\quad\text{in }R.                       \tag{3}
\]

This is an order-sensitive, rank-one deletion recurrence: the successive
operators are the specified dilations by `1,2,...,p-1`, not an arbitrary
permutation of them.

Write `M_n=sum_(j=0)^(q-1) a_(n,j)T^j`, and define `e_n=M_(n-1)(n)`.
Multiplication by `sum_j T^j` sends a polynomial to its value at 1 times
that geometric sum.  Hence

\[
 a_{0,j}=\mathbf1_{j=0},\qquad
 e_n=\sum_{j=0}^{q-1}n^j a_{n-1,j}\in\{0,1\},\qquad
 a_{n,j}=n^j a_{n-1,j}+e_n.                                \tag{4}
\]

The `e_n` are **exactly the first-appearance indicators**, in ordinary
integer sense after identifying 0 and 1 in the field.  Thus

\[
 |A|=\sum_{n=1}^q e_n,\qquad a_{q,0}\equiv1+|A|\pmod p.   \tag{5}
\]

The second congruence determines `|A|` uniquely because `1<=|A|<=q<p`.
The recurrence is exact, but has `q` field coefficients and `q` steps; no
asymptotic estimate follows just from writing it down.

### 1a. The triangular collision matrix

Define the **integer** unit lower-triangular matrix `L` by

\[
 L_{n,k}=\begin{cases}
 1,&k\le n\ \text{and}\ \prod_{j=k+1}^{n}j\equiv1\pmod p,\\
 0,&\text{otherwise},
 \end{cases}\qquad 1\le n,k\le q.                           \tag{6}
\]

The empty product is 1.  Since `f_n/f_k` is the displayed ordered interval
product, `L_(n,k)=1` precisely when `k<=n` and `f_n=f_k`.  The first-hit
vector is the unique integer solution

\[
 Le=\mathbf1,\qquad |A|=\mathbf1^TL^{-1}\mathbf1.          \tag{7}
\]

Indeed, each row sums the first-hit indicators from one fibre, exactly one
of which is 1.  In particular

\[
 \boxed{\ \det\!\begin{pmatrix}L&\mathbf1\\\mathbf1^T&0\end{pmatrix}
 =-|A|,\qquad
 \operatorname{SNF}\!\begin{pmatrix}L&\mathbf1\\\mathbf1^T&0\end{pmatrix}
 =\operatorname{diag}(1,\ldots,1,|A|).\ }                  \tag{8}
\]

There are `q` ones.  This follows by unimodular elimination using
`det L=1`; it is an **integer** equality, not an equality only modulo `p`.
Equivalently `det(L+11^T)=1+|A|`.  This provides the requested combinatorial
ordered determinant/Smith formula, but its off-diagonal entries still ask
about all interval products.

There is another exact sparse spectral factorization.  Group the indices by
factorial value, retaining their original order inside each group.  A fibre
of size `r` contributes the `r` by `r` lower-triangular all-ones matrix
`L_r`.  Row subtraction yields

\[
 \det(L_r+tL_r^T)=1+t+\cdots+t^r.
\]

Therefore, as an integer polynomial,

\[
 \boxed{\ \Delta_p(t):=\det(L+tL^T)
       =\prod_{a\in A}(1+t+\cdots+t^{r(a)}),\qquad
       [t]\Delta_p(t)=|A|.\ }                               \tag{9}
\]

Its roots are roots of unity.  For real `0<t<1`, all factors are positive and

\[
 \frac{\log\Delta_p(t)}{-\log(1-t)}\le |A|
 \le\frac{\log\Delta_p(t)}{\log(1+t)}.                    \tag{10}
\]

For `0<t<=1/2`, uniformly in `p`,
`log Delta_p(t)=t|A|+O(qt^2)`.  Hence for **any** positive `t_p -> 0`, the
Erdős assertion is equivalent to
`log Delta_p(t_p)=(1-1/e+o(1))q t_p`.  This is an exact one-determinant
target, not an estimate of it.  Expanding the inverse of `L` would recover
collision chains; the determinant representation is not by itself a new
moment bound.

### 1b. A short-lag barrier and an unconditional degree bound

For `0<=H<=q-1`, let `L_H` retain only the entries of `L` with `n-k<=H`.
Let `e^(H)=L_H^(-1)1` and `A_H=1^T e^(H)`.  The recurrence is

\[
 e_n^{(H)}=1-\sum_{\max(1,n-H)\le k<n}
                  \mathbf1_{f_k=f_n}e_k^{(H)}.              \tag{11}
\]

These values are again 0 or 1: within any fibre they select greedily a
subsequence whose indices are more than `H` apart, so at most one selected
index can occur in the preceding `H` positions.  Every nonempty fibre is
selected at least once.  If `c_d` is the number of equal pairs at gap `d`,
then each suppressed endpoint accounts for a short collision, and

\[
 |A|\le A_H,\qquad
 q-\sum_{d=1}^Hc_d\le A_H\le q,\qquad
 c_d\le\min(d,q-d),\qquad
 A_H\ge q-\frac{H(H+1)}2.                                  \tag{12}
\]

Here `c_d<=d` is the degree bound for
`prod_(j=1)^d(X+j)-1`, with the actual nonwrapping start range.  The same
bordered determinant as (8), with `L_H`, equals `-A_H`.  Thus if
`H=o(sqrt(p))`, this natural banded determinant gives `A_H=p-o(p)`
unconditionally; it cannot by itself resolve a fixed linear deficit.  If
the target limit held and `A_H-|A|=o(p)`, (12) would require

\[
 \liminf H/\sqrt p\ge\sqrt{2/e}=0.8577638849\ldots.        \tag{13}
\]

This is a **conditional necessary scale**, not an assertion that such an
approximation exists.

There is also an information-theoretic form.  Connect indices `i,j` by an
edge if `|i-j|<=H` and `f_i=f_j`, and assign a distinct field value to each
connected component.  Values on the first `H` indices can be kept exactly:
equal values there are connected, and unequal values are in different
components.  The resulting (generally nonfactorial) word has precisely the
same equality pattern at **every** lag up to `H`, the same true prefix, and
at least `q-H(H+1)/2` values.  It need not preserve Wilson reflection or the
remaining numerical multipliers.  This is an obstruction only to methods
using that stated local information.

For an explicit arithmetic check,

\[
 c_2=1+\Bigl(\frac5p\Bigr),\qquad A_2=q-c_2               \tag{14}
\]

for every odd prime, with the Legendre symbol zero at `p=5`.  Indeed
`(n+1)(n+2)=1` has discriminant 5; its roots cannot be invalid endpoints.
Two such edges cannot share an index, since simultaneous roots `n,n+2`
would imply `n=-5/2` and then `n^2+3n+1=-1/4`.  For `p>=7` these edges
are also disjoint from the forced collision `(1,q-1)` (the possible
additional values are `3!=6` and `(p-4)!=1/6`, neither 1).  Therefore

\[
 \boxed{\ |A|\le q-1-c_2=p-3-\Bigl(\frac5p\Bigr)\quad(p\ge7).\ }  \tag{15}
\]

For `(5/p)=1` this is `|A|<=p-4`.  This known-looking arithmetic consequence
is only a constant deficit; it does **not** separate `|A|/p` from `1-1/e`.

## 2. Hypergeometric sums, a differential equation, and a resultant

For `0<=k<q` put `S_k=sum_(n=1)^q f_n^k` in `F_p`; extend by
`S_(k+q)=S_k`.  Thus `S_0=q=-1`.  For `k>=1`, set

\[
 F_{k,p}(t)=\sum_{n=0}^{p-1}(n!)^k t^n,\qquad
 \theta=t\frac d{dt},\qquad B_k=t(\theta+1)^k.
\]

The numerical multiplier `n+1` gives the exact finite-field hypergeometric
equation

\[
 (1-B_k)F_{k,p}=1,\qquad S_k=F_{k,p}(1)-1.               \tag{16}
\]

On `F_p(t)`, `theta^p=theta`, so

\[
 B_k^p=t^p\prod_{j=1}^p(\theta+j)^k
      =t^p(\theta^p-\theta)^k=0,\qquad
 F_{k,p}=(1+B_k+\cdots+B_k^{p-1})1.                         \tag{17}
\]

This also gives the unique rational solution to (16).  It is important that
`k` and the differential order grow with `p`: the nilpotence alone is
universal for arbitrary nonzero words after interpolating their multipliers,
and is not a distribution theorem.  Explicitly, given any nonzero word
`w_0=1,w_1,...,w_q`, choose `h in F_p[X]` with
`h(n)=(w_(n+1)/w_n)^k` for `0<=n<q` and `h(q)=0`.  Then
`B=t h(theta)` has `B^p=t^p product_(j=0)^(p-1) h(theta+j)=0`, because the
product vanishes at every field value of `theta` and `theta^p=theta`.
Its geometric inverse applied to 1 is `sum_(n=0)^q w_n^k t^n`.  Only the
specific multiplier polynomial `(theta+1)^k`, not this nilpotence, retains
the factorial arithmetic.

Now let

\[
 H(T)=\sum_{k=0}^{q-1}S_k T^{q-1-k}.                         \tag{18}
\]

Using `f_n^q=1` and summing geometric quotients gives the ordinary polynomial
identity

\[
 \boxed{\ (T^q-1)Q'(T)=H(T)Q(T).\ }                         \tag{19}
\]

For every nonzero `a`, `H(a)=-a^(-1)r(a)`.  Hence, with monic gcds,

\[
 \boxed{\ \operatorname{rad}Q=\frac{T^q-1}{\gcd(T^q-1,H)},\qquad
 |A|=q-\deg\gcd(T^q-1,H).\ }                               \tag{20}
\]

This also follows by reducing the logarithmic derivative.  The argument
uses `r(a)<p`; without that, a nonempty fibre of size divisible by `p`
would be lost.  Newton's identities are safe here because the degree is
`q<p`: with `Q=sum_(j=0)^q c_j T^(q-j)`, `c_0=1`,

\[
 j c_j=-\sum_{k=1}^j c_{j-k}S_k\quad(1\le j\le q).          \tag{21}
\]

In (21) use `S_q=S_0`.  Equations (16) and (21) reconstruct `Q` without
inclusion–exclusion, though not faster than listing factorials.

Let `G` be the integer equality Gram matrix
`G_(i,j)=1_{f_i=f_j}=L+L^T-I`, and let `z` be an indeterminate.  Then

\[
 \boxed{\ \det(I+zG)=\prod_{a\in A}(1+r(a)z),\quad
 \operatorname{Res}_T(T^q-1,1-zT H(T))
      =\det(I+zG)\pmod p.\ }                               \tag{22}
\]

The first equality is over `Z[z]`, the second over `F_p[z]`.  In either
ring the degree is **exactly** `|A|`: the leading coefficient is
`prod_(a in A) r(a)`, nonzero modulo `p`.  The resultant factors as
`prod_(s=1)^q(1+sz)^(N_s)`, `N_s=#{a:r(a)=s}`; these factors have distinct
roots in `F_p`, and all `N_s<p`.  Thus it determines the entire integer
fibre histogram, not merely a conditional moment expansion.

Intermediate coefficients can vanish: at `p=5`,
`det(I+zG)=1+4z+5z^2+2z^3`, so the `z^2` coefficient vanishes modulo 5
although the degree is 3.  Likewise, the leading `2x2` Hankel minor below
vanishes at `p=7` although `|A|=4`.  One must take the *largest* nonzero
minor or actual resultant degree, not stop at a first zero.

### 2a. Linear complexity obstruction

The Hankel matrix `[S_(i+j)]_(0<=i,j<q)` over `F_p` has rank `|A|`.
Indeed it is `V diag(r(a)) V^T` with a full Vandermonde matrix on
`F_p^*`.  Moreover, the principal `|A|` by `|A|` minor is

\[
 \left(\prod_{a\in A}r(a)\right)\operatorname{disc}(\operatorname{rad}Q)
 \ne0.                                                      \tag{23}
\]

Equivalently, the minimal constant-coefficient recurrence of the infinite
`q`-periodic sequence `(S_k)` has characteristic polynomial `rad Q` and
order exactly `|A|`.  This remains true even if one permits coefficients
polynomial in `k` over `F_p`, provided the recurrence is required for all
sufficiently large integer `k` and not all coefficient functions vanish on
`F_p`.  For each residue of `k mod q`, the Chinese remainder theorem lets
`k mod p` run through the whole field; comparing coefficients of the
reduced polynomials in `k` gives a nontrivial constant-coefficient
recurrence of no larger order.

The actual ordered ratios give `A/A=F_p^*`, hence
`p-2<=|A|(|A|-1)`.  Thus no such globally valid fixed-order recurrence can
exist uniformly in `p`; its order is at least of square-root size.  This
does **not** rule out a recurrence valid only on the finite interval of
modes `0<=k<q`, nor an equation whose coefficients also depend on `k mod q`.

## 3. Wilson's exact product and the even occupancy polynomial

Wilson's identity is

\[
 f_n f_{q-n}=(-1)^{n+1}\quad(0\le n\le q),\qquad f_m^2=\epsilon.
                                                                  \tag{24}
\]

In particular the product over all factorials is

\[
 \boxed{\ Q(0)=\prod_{n=1}^{q}f_n
       =(-1)^{m(m+1)/2} f_m,\qquad Q(0)^2=\epsilon.\ }    \tag{25}
\]

Define `B(X)=prod_(n=1)^q(X-f_n^2)`, so `Q(T)Q(-T)=B(T^2)`.  Pairing
`n` with `q-n`, while removing the duplicate `f_0^2=1`, gives the explicit
half-length factorization

\[
 \boxed{\ B(X)=(X-1)(X-\epsilon)
 \prod_{n=1}^{m-1}\bigl(X^2-(f_n^2+f_n^{-2})X+1\bigr),\quad
 X^qB(1/X)=\epsilon B(X).\ }                               \tag{26}
\]

Equivalently `T^(2q)Q(1/T)Q(-1/T)=epsilon Q(T)Q(-T)`.  In particular the
`squared` multiset is inversion-invariant, so `S_(2j)=S_(q-2j)`.

Let `R(T)=-T H(T) mod (T^q-1)`, so `R(a)=r(a)`, and put
`R_even=(R(T)+R(-T))/2`, `R_odd=(R(T)-R(-T))/2`.  Since both the sign-pair
mass and its inverse have the same count,

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                           \tag{27}
\]

This equality is for the original `q` indices: reflection on `0,...,q`
interchanges endpoints `1,-1`, which belong to the same sign pair.

For explicit polynomials let

\[
 D_0(U)=2,\ D_1(U)=U,\ D_{j+1}=UD_j-D_{j-1},\quad
 P_{-1}(U)=0,\ P_0(U)=1,\ P_1(U)=U,\ P_{j+1}=UP_j-P_{j-1}.
\]

Thus `D_j(x+x^(-1))=x^j+x^(-j)`.  Define

\[
 \begin{aligned}
 F(U)&=1-\sum_{j=1}^{\lfloor(m-1)/2\rfloor}S_{2j}D_j(U)
 -\mathbf1_{2\mid m}\frac{S_m}{2}D_{m/2}(U),\\
 G(X)&=-\sum_{j=0}^{m-1}S_{q-2j-1}X^j.
 \end{aligned}                                               \tag{28}
\]

The reciprocal symmetry of the even modes and Fourier inversion yield

\[
 \boxed{\ R_{\rm even}(T)=F(T^2+T^{-2}),\qquad
 R_{\rm odd}(T)=T\,G(T^2)\quad\text{in }R.\ }              \tag{29}
\]

Here `deg F<=floor(q/4)` and `deg G<m`.  For every `a!=0`,

\[
 F(a^2+a^{-2})=\frac{r(a)+r(-a)}2.                           \tag{30}
\]

The right-hand sum is at most `q<p`, so its vanishing in `F_p` means both
values are genuinely absent.  This bounded-multiplicity point matters.

## 4. Exact quarter-degree and half-degree gcd criterion

The nonexceptional four-orbits under `a -> -a` and `a -> a^(-1)` have
labels `U=a^2+a^(-2)`.  The exceptional orbits are `{1,-1}` and, when
`p=1 mod 4`, the pair of square roots of `-1`; both exceptional orbits are
occupied by (24).  Put

\[
 K_m(U)=\begin{cases}
 P_{(m-1)/2}(U)+P_{(m-3)/2}(U),&m\text{ odd},\\
 P_{m/2-1}(U),&m\text{ even}.
 \end{cases}                                                 \tag{31}
\]

For `m=1`, use `P_-1=0`.  The explicit Dickson identities are

\[
 D_m(U)-2=\begin{cases}(U-2)K_m(U)^2,&m\text{ odd},\\
                          (U^2-4)K_m(U)^2,&m\text{ even}.\end{cases}
                                                                  \tag{32}
\]

`K_m` is monic, squarefree, split over `F_p`, and its roots are exactly
the labels of the generic four-orbits.  Its degree is

\[
 N=\deg K_m=\frac{q-2-2\iota}{4}.
\]

Indeed `x=a^2` runs over the subgroup of order `m`, and `x+x^(-1)` has two
preimages except at the occupied special points `x=1` and, if present,
`x=-1`.

Define the following **explicit polynomials and integer gcd degrees**:

\[
 \begin{aligned}
 d&=\deg\gcd(K_m(U),F(U)),\\
 P(X)&=F(X+X^{-1})^2-XG(X)^2
              \pmod{X^m-1}\quad(\deg P<m),\\
 g&=\deg\gcd(X^m-1,P(X)).
 \end{aligned}                                               \tag{33}
\]

The inverse `X^(-1)` in (33) means `X^(m-1)` in the quotient ring.  All
these gcds are in `F_p` polynomial rings.  Then

\[
 \boxed{\quad |A|=q-2d-g.\quad}                              \tag{34}
\]

**Proof.** `d` is the number of completely empty generic four-orbits, by
(30), since all roots of `K_m` are simple.  Consequently the number of
occupied *squared* values `a^2` is `m-2d`.  On the other hand, for
`x=a^2`, (29) gives

\[
 P(x)=R(a)R(-a)=r(a)r(-a).
\]

Hence `g` counts sign pairs `{a,-a}` in which at least one value is absent,
and `m-g` counts sign pairs with both values present.  Each occupied sign
pair contributes one value, plus one further value exactly when both are
present.  Therefore `|A|=(m-2d)+(m-g)`, proving (34). □

This is a necessary-and-sufficient quantitative bottleneck:

\[
 \boxed{\quad |A|/p\to1-1/e\quad\Longleftrightarrow\quad
                    2d+g=q/e+o(p).\quad}                    \tag{35}
\]

It does not assert the stronger individual Poisson predictions for `d` or
`g`.  Under a natural independent reflected-pair heuristic they would be
`d~e^(-2)q/4` and `g~(e^(-1)-e^(-2)/2)q`, but neither is proved or
necessary separately for (35).

The Frobenius version is also exact.  In the split squarefree algebras
`F_p[U]/(K_m)` and `F_p[X]/(X^m-1)`, the elements `F^(p-1)` and `P^(p-1)`
are idempotents.  Their algebra traces have unique integer representatives
`t_F=N-d` in `[0,N]` and `t_P=m-g` in `[0,m]`.  Thus

\[
 \boxed{\ |A|=1+\iota+2t_F+t_P.\ }                              \tag{36}
\]

No `mod p`-to-real leap is being made: the integer ranges are shorter than
`p`.  The hard part is a **uniform real asymptotic for these lifted ranks**,
where the polynomials and Frobenius exponent grow with `p`.

The factorization of the wholly missing signed part is particularly rigid.
Set

\[
 M_{\pm}(T)=\frac{T^q-1}{\gcd(T^q-1,Q(T)Q(-T))}.
\]

Its roots are the values `a` with both `a` and `-a` absent.  By (27) they
form entire generic four-orbits, and no exceptional orbit is missing.  If
`W(U)=prod_(empty orbits)(U-(a^2+a^(-2)))`, then

\[
 \boxed{\ M_{\pm}(T)=T^{2d}W(T^2+T^{-2}),\qquad
 \deg M_{\pm}=4d.\ }                                       \tag{37}
\]

Consequently `|A union -A|=q-4d`, and with `b=m-g` one has the genuine
all-prime bounds

\[
 \boxed{\quad m+1-2d\le |A|=m-2d+b\le q-4d.\quad}          \tag{38}
\]

The lower bound uses `1,-1 in A`; the upper uses `b<=m-2d`.  These bounds
are substantially too wide at the scale needed for 478.  In particular,
knowing the full polynomial `Q(T)Q(-T)` determines `d`, but not `g`.

## 5. An alternative parity factorization and mixed resultant

This section gives a separate, more geometric route to the missing sign
information.  Use the symmetric `p`-element index set `0,...,q`; it has the
same image as `1,...,q` because `f_0=f_1`.  For even indices reflection is
`a -> -1/a`; for odd indices it is `a -> 1/a`.  Pairing the actual factors
therefore gives the explicit quadratic factorization

\[
 (T-1)Q(T)=(T-f_m)
 \prod_{\substack{0\le n<m\\n\ \rm even}}
   \bigl(T^2-(f_n-f_n^{-1})T-1\bigr)
 \prod_{\substack{0\le n<m\\n\ \rm odd}}
   \bigl(T^2-(f_n+f_n^{-1})T+1\bigr).                       \tag{38a}
\]

The two signs cannot simply be combined without losing occupancy
information.  Define the squarefree split polynomials

\[
 \begin{aligned}
 E(U)&=\operatorname{rad}\prod_{\substack{0\le n\le m\\n\ \rm even}}
                        \bigl(U-(f_n-f_n^{-1})\bigr),\\
 O(V)&=\operatorname{rad}\prod_{\substack{0\le n\le m\\n\ \rm odd}}
                        \bigl(V-(f_n+f_n^{-1})\bigr).
 \end{aligned}                                               \tag{39}
\]

Their degrees are each at most `p/4+O(1)`; no matching lower bound is
asserted.  Write `beta=deg E`, `gamma=deg O`,
`kappa_E=deg gcd(E,U^2+4)`, and `kappa_O=deg gcd(O,V^2-4)`.  The even and
odd index images have sizes `2 beta-kappa_E` and `2 gamma-kappa_O`:
respectively, every trace has the two reflected roots of
`T^2-uT-1` or `T^2-vT+1`, except at a double root.

Their intersection is in bijection with

\[
 h=\#\{(u,v):E(u)=O(v)=0,\ v^2-u^2=4\},                    \tag{40}
\]

via `a=(u+v)/2`.  Consequently

\[
 |A|=2\beta+2\gamma-\kappa_E-\kappa_O-h.                   \tag{41}
\]

One can compute `h` without enumerating the roots.  Let

\[
 Z(U)=\operatorname{Res}_V(O(V),V^2-U^2-4).
\]

`E(0)=0` from `f_0=1`, and `O(2)=0` from `f_1=1`.  Then

\[
 \boxed{\ h=\deg\gcd(E,Z)+\deg\gcd(E,Z,Z')
                 -\mathbf1_{O(-2)\ne0}.\ }                 \tag{42}
\]

At a nonzero `u`, each contributing `v` gives one simple zero in `Z`, so the
two gcd degrees count one or two possible `v`'s.  At `u=0`, each of
`v=2,-2` contributes a double zero: the two gcds give 2, and the displayed
correction is needed exactly when only `v=2` occurs.  The polynomials in
(39) split and have degrees below `p`, so their radicals and the above
multiplicities behave as stated.  This exact mixed resultant uses the full
specified even and odd factorial traces; no bound for (40) in the bulk is
proved here.

## 6. Exact countermodel: even factorization plus product is insufficient

The missing `g` in (34) is not recoverable from the even factorization, even
with a true midpoint and Wilson reflection.  For every prime `p=8t+5`,
write `q=8t+4`, `m=4t+2`, and let `eta=f_m`, a square root of `-1`.
There are `2t` generic four-orbits.  Construct two **synthetic**, not
factorial, words `u_0,...,u_q` and `v_0,...,v_q` as follows.

* Put `u_0=v_0=u_1=v_1=u_(q-1)=v_(q-1)=1`,
  `u_q=v_q=-1`, and `u_m=v_m=eta`.
* The remaining even anchors `2,4,...,m-2` and odd anchors `3,5,...,m-1`
  each have `2t` slots.  Pair slots within each parity and assign one
  generic four-orbit to each pair.
* For an assigned orbit `{a,-a,a^(-1),-a^(-1)}`, put `a,-a` in the two
  anchor slots for `u`, and `a,a` for `v`.  Define their reflected values
  by `w_n w_(q-n)=(-1)^(n+1)`.

On each generic orbit `u` uses all four values once, while `v` uses two
values twice.  Their squared multisets are identical, as are their full
reflections and their products.  The original-index occupancy polynomials
satisfy the **same exact identity**

\[
 \boxed{\ Q_u(T)Q_u(-T)=Q_v(T)Q_v(-T)
  =(T^q-1)^2\frac{T^2-1}{T^2+1},\quad
 Q_u(0)=Q_v(0)=-\eta.\ }                                   \tag{43}
\]

The quotient is a polynomial because `4|q`.  Their even and odd index
polynomials have the same respective symmetrized products as well.  Yet

\[
 |\{u_1,\ldots,u_q\}|=q-1,\qquad
 |\{v_1,\ldots,v_q\}|=m+1.                                 \tag{44}
\]

In the compressed language they have identical
`F(U)=1-U K_m(U)` and `d=0`, but `g_u=1` and `g_v=m-1`.
For `p=13` these supports are 11 and 7, respectively; both have
`Q(0)=8`.  Their common `F` follows because it is 1 on all generic orbit
labels and takes values `3/2,1/2` at `2,-2`.

The example can preserve an arbitrarily prescribed true prefix of length
`K=o(p)`: set anchors `0,...,K` and their reflections to the actual
factorials, keep the true midpoint, omit the at most `O(K)` touched generic
orbits, and perform the above construction on `N-O(K)` other orbits.
Fill leftover slots identically.  Both words still have identical `Q(T)Q(-T)`
and actual product (25), but their support sizes differ by
`q/2-O(K+1)`.  This uses infinitely many primes by Dirichlet's theorem.
They **do not** obey the complete recurrence `w_n=n w_(n-1)` or necessarily
have a permutation of multipliers, so this is not a counterexample to the
conjecture.  It proves that even the entire signed product, Wilson symmetry,
the product constant, and a sublinear true prefix cannot replace an
estimate using the remaining numerical order.

## 7. Exact numerical checks, and what they do not show

The following independent direct counts use the original `q` factorials;
`d,g` are the integers in (33).  The rightmost ratio is `(q-|A|)/p`.

| prime `p` | `|A|` | `|A|/p` | `d` | `g` | `(2d+g)/p` |
|---:|---:|---:|---:|---:|---:|
| 101 | 64 | 0.633663366 | 2 | 32 | 0.356435644 |
| 1009 | 615 | 0.609514371 | 41 | 311 | 0.389494549 |
| 10007 | 6348 | 0.634355951 | 333 | 2992 | 0.365544119 |
| 100003 | 63243 | 0.632411028 | 3395 | 29969 | 0.367578973 |
| 1000003 | 632283 | 0.632281103 | 33740 | 300239 | 0.367717897 |
| 1000037 | 632117 | 0.632093613 | 33822 | 300275 | 0.367905388 |
| 2147483647 | 1357475164 | 0.632123633 | 72656576 | 644695330 | 0.367876367 |

The last prime is `2^31-1`.  Its support agrees with the separately run
byte-multiplicity histogram in `/workspace/mersenne_probe.cpp`; the new
scan uses atomic Boolean occupancy instead and checks Lucas–Lehmer and
Wilson.  The conjectured constants are `1-1/e=0.6321205588...` and
`1/e=0.3678794412...`.  These examples are consistency checks only.

The reproducible commands are:

```
python3 Submission/check_occupancy_polynomial_478.py
PATH=/opt/sage/bin:$PATH /opt/sage/bin/python Submission/check_occupancy_polynomial_478_sage.py
# Optional large scan, about 2 GiB of RAM:
g++ -O3 -march=native -fopenmp Submission/scan_mersenne_signs_478.cpp -o /tmp/scan_mersenne_signs_478
OMP_NUM_THREADS=32 /tmp/scan_mersenne_signs_478
```

The first checks 762 short-lag instances, the relabeling obstruction,
synthetic words including actual prefixes, and the smaller-prime rows.  The
second independently checks, for all 31 odd primes below 132, the transfer,
differential/gcd identity, Hankel rank, Wilson product, explicit `F,G,K`,
the two gcds, Frobenius idempotents, and the parity resultant.  It also
checks the polynomial Gram resultant and integer Smith form for odd
primes through 43, the cyclotomic determinant through 23, and the explicit
countermodel factorizations at `p=13,29,37,101`.  It also directly evaluates
the compressed gcds at `p=1009`: `deg K=251`, `deg F=252`, `d=41`, `g=311`,
and `|A|=615`.  These checks do not replace the proofs or establish a
limiting estimate.  The hypergeometric operator nilpotence and the CRT
recurrence obstruction are proved above.

## References and context

* Grebennikov, Sagdeev, Semchankau and Vasilevskii, *On the sequence
  n! mod p*, arXiv:2204.01153, local source
  `/corpus/src/2204.01153/2204.01153.tex`, gives the published
  `(sqrt(2)+o(1))sqrt(p)` lower bound and states the density conjecture.
* Klurman and Munsch, *Distribution of factorials modulo p*,
  arXiv:1505.01198, local source `/corpus/src/1505.01198/factorialsfinal.tex`,
  discusses gap-polynomial and average-prime methods.
* The local note `Submission/IndependentIncidenceResultants.md` derives
  `|A| >> p^(8/15)` using a standard incidence theorem; it remains
  sublinear.  `Submission/FactorialAffineStructuralInvestigation.md`
  already notes the gap-two consequence (15).  The present determinant
  and gcd identities are not claimed to improve those asymptotic bounds.
