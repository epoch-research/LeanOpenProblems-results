# Higher Schatten traces and actual product curves for factorial collisions

## Outcome

No exponent saving for the **full** factorial collision count is proved. In
particular, this note does not establish `C2 = O(p^(3/2-delta))` for any
`delta>0`. It gives actual-factorial sixth-trace calculations, two uniform
irreducibility results, explicit short-block Schatten savings, and several
rigorous obstructions to natural higher-moment arguments. No novelty claim
outside the local sources is made. The obstructions are to the **specified
methods**, not to a stronger theorem about factorials.

The main conclusions are as follows. All constants and ranges are stated
below, and `Submission/Spec.lean` was not changed.

* For every integer `k>=2`, the uncentered `2k`-trace of the actual gap
  matrix is at least `((q-1)q(2q-1)/6)^k`; its `2k`-th root is
  `(1/sqrt(3)+o(1)) q^(3/2)`. Thus even perfect positive counting of
  uncentered walks cannot cross the collision threshold. The exact sixth
  trace has three additional principal/mixed terms, not just a principal
  term; see (5).
* If the `k` pairwise equations in a trace walk are replaced by their one
  product equation, the resulting **actual factorial** majorant has
  `2k`-th root at least `2^(-3/2) q^(2-1/(2k))`. At `k=3` this is
  `2^(-3/2) q^(11/6)`, worse even than the Frobenius bound. This is a
  loss in an upper-bounding method, not a lower bound for `||T||`.
* Products of rising factorials with coprime **total degrees** do give
  geometrically irreducible two-variable curves, with a degree-uniform
  point count. Product equations in at least three *independent* start
  variables are also geometrically irreducible. The six-variable
  nonzero-point count has a relative power saving for all gaps
  `d<=p^(1/3-epsilon)`, for each fixed `0<epsilon<1/3`. Neither fact
  controls the missing three-equation centered trace in the bulk.
* Uniform irreducibility or uniform square-root cancellation for all
  product fibres is false. Actual aligned products with three **distinct
  even** lengths have a forced reflection component and at least
  `floor(H/2)(floor(H/2)-1)(floor(H/2)-2)(q-H-2)` non-diagonal actual
  reflected solutions when `6<=H<=q/2`. There are also
  `H^2(H-1)` non-permutation sixth-order quadratic-character degeneracies.
  Separately, the irreducible genus-zero curve
  `Y^2=P_d(X)P_(d+1)(X)` has an exact error equal to an incomplete Legendre
  sum; singular points cannot be ignored. For every prime `p>=5`, some
  `d<=q/2` has error at least `sqrt(p/12)`. A classical theorem of Paley
  makes the error `>>sqrt(p) log log p` for infinitely many primes.
* The genuine fibres obey `rho_d(a)<=d`, all multiplier Costas lags, and
  a stronger fixed-gap pair constraint. In particular
  `E_d:=sum_a rho_d(a)^2 <= (8/3)(q-d)^(3/2)`. For the actual sixth
  Schatten norm, with `H=floor(p^(2/5))` and `M=floor(p^(3/4))`,
  \[
    \|T_{d\le H}\|_{S_6}\le(2+\sqrt2)^{2/3}p^{41/30},\qquad
    \|T_{q-M\le d<q}\|_{S_6}\le\sqrt{8/3}\,p^{23/16}.
  \]
  Both save powers relative to `p^(3/2)`, but only on the indicated
  restricted blocks. More generally, for any fixed `k>=2` and
  `0<epsilon<=1/6`, the entire prefix `d<=p^(1/2-epsilon)` has
  `S_(2k)` norm at most `(2+sqrt(2))^(1-1/k)` times
  `p^(3/2-(3/2-1/(2k))epsilon)`. The uncontrolled bulk contains `p-o(p)`
  columns. Dividing it into arbitrary small blocks and combining the
  available bounds gives only `O(p^(7/4))`. The existing full `S4`
  estimate still implies the full `S6` estimate `O(p^(5/3))`, not a
  saving for `C2`.

## 1. Notation and the centered sixth trace

Let `p>=5` be prime, `q=p-1`, and `f_n=n! mod p`. For
`1<=d<q`, put

\[
 P_d(X)=\prod_{j=1}^d(X+j),\quad L_d=q-d,\quad
 \rho_d(a)=\#\{1\le n\le L_d:P_d(n)=a\},\quad a\in\mathbb F_p^*.
\]

All starts here are ordinary, nonwrapping integer starts. The roots of
`P_d` are precisely `-1,...,-d`, so `P_d(x)!=0` on `F_p` exactly when the
least representative satisfies `0<=x<=q-d`; the one point `x=0` is
excluded from `rho_d`. Set `c_d=rho_d(1)` and `C2=sum_d c_d`. The actual
character-by-gap matrix has entries

\[
 T_{\chi,d}=\sum_{n=1}^{L_d}\chi(P_d(n)),\qquad \chi\ne1.
\]

The exact marked identity in `MultidimensionalLargeSieve478.md` is

\[
 C_2-{q-1\over2}={1\over q}{\bf1}^*T{\bf1},\qquad
 \left|C_2-{q-1\over2}\right|\le {q-1\over q}\|T\|_{\rm op}. \tag{1}
\]

Thus, if for fixed `0<delta<=1/2` and a constant `K` one had

\[
 \operatorname{tr}((T^*T)^3)\le Kq^{9-6\delta},              \tag{2}
\]

then `C2 <= (q-1)/2 + K^(1/6) q^(3/2-delta)`. Estimate (2) is a
**sufficient, unproved** condition; a bare operator estimate does not
necessarily imply this precise sixth-trace bound.

Let `A_(a,d)=rho_d(a)`, `L=(L_d)`, `N=A^t A`, and

\[
 G=T^*T=qN-LL^t,\qquad
 \Phi=N-LL^t/q,\qquad M=L^tL={(q-1)q(2q-1)\over6}.      \tag{3}
\]

Both `G=q Phi` and `Phi` are positive semidefinite. In particular

\[
 \|T\|_{S_6}^6=q^3\operatorname{tr}(\Phi^3),              \tag{4}
\]

and the exact subtraction is

\[
 \operatorname{tr}(\Phi^3)=\operatorname{tr}(N^3)
 -{3\over q}L^tN^2L+{3M\over q^2}L^tNL-{M^3\over q^3}.  \tag{4a}
\]

The three pairwise equations in a positive raw trace term are explicitly

\[
 P_d(x_1)=P_e(y_1),\quad P_e(x_2)=P_f(y_2),\quad
 P_f(x_3)=P_d(y_3),                                      \tag{4b}
\]

with each of the six starts in its own genuine nonwrapping range.
Counting just one equation obtained by multiplying (4b) is a different,
strictly weaker problem; Section 2 quantifies the loss.

The prescribed singleton is actually visible in one special Gram row:
`P_1(n)=n+1` runs through `F_p^*` with `1` removed, so `T_(chi,1)=-1` for every
nonprincipal character. Thus, **without averaging over targets**,

\[
 G_{1d}=L_d-qc_d,\qquad G_{11}=q-1,\qquad
 \sum_dG_{1d}=-q\left(C_2-{q-1\over2}\right).             \tag{4c}
\]

Put `b_d=L_d/q-c_d`. Positive semidefiniteness implies
`G >= (G e_1)(G e_1)^*/G_11`, and hence

\[
 \operatorname{tr}(G^3)\ge
 \left({q^2\over q-1}\sum_db_d^2\right)^3,\qquad
 \left(C_2-{q-1\over2}\right)^2\le(q-1)\sum_db_d^2.       \tag{4d}
\]

Accordingly, for `0<delta<=1/2`, `sum_d b_d^2=O(q^(2-2delta))` is a
separate, **unproved** sufficient condition for a `delta` saving in `C2`.
The local actual-root bound `sum_d c_d^2 << q^(17/8)` in
`GlobalCollisionInvestigation478.md`, Section 3, gives only
`C2<<q^(25/16)` by this route, still worse than the known exponent. The
lower bound in (4d) is a necessary consequence of a sixth-trace estimate,
not an upper bound for it.

## 2. Exact barriers for positive trace majorants

### 2.1 The principal row and its mixed terms

Adjoin the principal-character row `L^t` to `T`, giving `T_all`. Character
orthogonality gives `T_all^* T_all=qN=G+LL^t`. Expanding **exactly**, with
`||GL||^2=L^tG^2L`,

\[
 \boxed{\quad
 q^3\operatorname{tr}(N^3)
 =\operatorname{tr}(G^3)+3\|GL\|^2
   +3M\,L^tGL+M^3.\quad}                                \tag{5}
\]

All four terms on the right are nonnegative. The last term alone is
`(1/27+o(1))q^9`. More generally, for **every** integer `k>=1`,

\[
 \|T_{\rm all}\|_{S_{2k}}^{2k}=q^k\operatorname{tr}(N^k)\ge M^k,
 \qquad
 \|T_{\rm all}\|_{S_{2k}}\ge\sqrt M
 \ge\sqrt{7/32}\,q^{3/2}.                               \tag{6}
\]

The last inequality holds for `q>=4`; asymptotically its constant is
`1/sqrt(3)`. This is an obstruction **in the actual factorial matrix**,
which retains all its polynomial-fibre, Costas, and reflection properties.
It says nothing adverse about the centered matrix: (5) shows exactly what
must be removed. To prove (2) by expansion, the cancellation in (4a)
must be accurate to a power `q^(-6delta)` relative to the `M^3` scale.

A similar barrier applies to a common all-target scalar estimate. Define

\[
 E_{\max}=\max_d\sum_a\rho_d(a)^2,\quad
 R(a)=\sum_d\rho_d(a),\quad S=\sum_aR(a)^2=\sum_{d,e}N_{de}.
\]

For every `k>=2`,

\[
 \|T\|_{S_{2k}}\le\sqrt q\,(E_{\max}S)^{1/4}.             \tag{7}
\]

Indeed `N_de<=E_max`, so `tr(N^2)<=E_max S`. Also
`sum_e N_de=sum_a rho_d(a)R(a)<=sqrt(E_max S)`, so the nonnegative matrix
`N` has operator norm at most `sqrt(E_max S)`. Finally
`0<=Phi<=N`, whence eigenvalue monotonicity and
`tr(N^k)<=||N||^(k-2)tr(N^2)` prove (7).

However `E_max>=E_1=q-1` and Cauchy gives
`S >= (sum_d L_d)^2/q=q(q-1)^2/4`. Therefore the **right side** of (7)
itself is at least

\[
 {1\over\sqrt2}q^{3/2}(1-1/q)^{3/4}.                     \tag{8}
\]

Consequently the particular estimate (7) cannot yield a power saving
below `q^(3/2)` merely by improving its two scalar inputs, even to their
optimal orders. This is not a general no-go theorem for every possible
use of those statistics. The earlier estimate `I2<<q^(19/6)` and
`S<=I2`, together with
`E_max<<(q)^(3/2)`, give `||T||_(S_(2k))<<q^(5/3)` for every fixed
`k>=2`. Passing to higher traces through (7) does not change that exponent.
This does not rule out estimates for the **signed, centered** correlations.

### 2.2 The loss from one product equation

For a gap tuple `d=(d_1,...,d_k)`, let `F_d(a)` count independent actual
starts `n_i in [1,L_(d_i)]` for which
`product_i P_(d_i)(n_i)=a`, and write

\[
 M_{\boldsymbol d}=\sum_aF_{\boldsymbol d}(a)^2.
\]

Multiplying the `k` equations in a raw trace cycle yields a product
equality with the same multiset of gaps on both sides. Hence

\[
 \|T\|_{S_{2k}}^{2k}\le q^k\operatorname{tr}(N^k)
  \le q^k\sum_{d_1,...,d_k}M_{\boldsymbol d}=:\mathcal R_k. \tag{9}
\]

The first inequality uses eigenvalue monotonicity from `0<=G<=qN`.
The second discards `k-1` simultaneous equations. By Cauchy,

\[
 M_{\boldsymbol d}\ge {1\over q}\left(\prod_iL_{d_i}\right)^2.
\]

There are `(q/2)^k` tuples with every `d_i<=q/2`, and each such length is
at least `q/2`. Thus, exactly for `q>=4`,

\[
 \boxed{\quad
 \mathcal R_k\ge2^{-3k}q^{4k-1},\qquad
 \mathcal R_k^{1/(2k)}\ge2^{-3/2}q^{2-1/(2k)}.\quad}     \tag{10}
\]

At `k=3` this is `q^11/512` before the sixth root. Even an optimal
point count for every individual product equality cannot turn the
particular majorant (9) into an improved full bound. Equation (10) is
**not** a lower bound for the true centered trace or for `||T||`.

## 3. Actual fibres, full Costas, and multiscale sixth norms

For `a!=0`, the polynomial `P_d-a` has degree `d`, so
`rho_d(a)<=d`. The actual multiplier word is full-Costas: for each
`1<=h<q`,

\[
 {n+h\over n}=1+{h\over n}
\]

is injective as `n` runs through the nonwrapping range `1<=n<=q-h`.
Indeed on `F_p^*\{-h}` it maps bijectively onto `F_p^*\{1}`. In particular,
for a fixed gap `d`,

\[
 {P_d(n+1)\over P_d(n)}={n+d+1\over n+1}\ne1,
\]

so a nonzero fibre has no adjacent starts. Thus
`rho_d(a)<=min(d,ceil(L_d/2))`.

The ordered factors give a stronger all-lag constraint. If
`P_d(n+h)=P_d(n)` for two actual starts, then
`P_h(n+d)=P_h(n)`. For `1<=h<L_d`, this is a nonzero polynomial equation
of degree `h-1` with leading coefficient `hd`. Therefore the **total over
all targets** of such `h`-separated pairs is at most `h-1`. Sliding
zero-padded windows of length `J=ceil(sqrt(L_d))` and applying Cauchy gives

\[
 E_d\le {L_d+J-1\over J}
          \left(L_d+{(J-1)(J-2)\over3}\right)
     \le {8\over3}L_d^{3/2}.                              \tag{11}
\]

For the second inequality use `(J-1)(J-2)<=L_d` and
`(L_d+J-1)/J<=sqrt(L_d)+1<=2sqrt(L_d)`; it also holds at `L_d=1`.
This is an actual-factorial assertion, not an aggregate histogram model.
Reflection also gives an unconditional lower calibration. For even `d`,
the involution `n -> L_d-n` produces `L_d-2` off-diagonal ordered pairs,
so `E_d>=2L_d-2`; for odd `d`, trivially `E_d>=L_d`. Consequently

\[
 \|T\|_F^2\ge {q(5q^2-18q+22)\over12},\qquad
 \|T\|_{S_6}\ge
 {\sqrt{q(5q^2-18q+22)/12}\over(q-1)^{1/3}}
 =\bigl(\sqrt{5/12}+o(1)\bigr)q^{7/6}.                    \tag{11a}
\]

The second inequality is power-mean on the at most `q-1` singular values.
This lower bound is far below `q^(3/2)` and does not obstruct a saving.

For any set `D` of `K` gap columns, (11) and Parseval imply

\[
 \|T_D\|_{S_6}\le\|T_D\|_F
 \le\left({8q\over3}\sum_{d\in D}L_d^{3/2}\right)^{1/2}
 \le\sqrt{8/3}\,q^{5/4}\sqrt K.                         \tag{12}
\]

Consequently, for `0<delta<=1/4`, **any** `K<=q^(1/2-2delta)`
actual gap columns have `||T_D||_(S6)<=sqrt(8/3) q^(3/2-delta)`.
For a terminal block with `L_d<=M<=q-1`, (11) gives

\[
 \|T_{q-M\le d<q}\|_{S_6}
 \le\sqrt{8/3}\,q^{1/2}M^{5/4}.                          \tag{13}
\]

For an initial block, use the degree-uniform curve estimate proved in
Section 4 with `P_d(X)-P_e(Y)`. Since `N_de` is no larger than its
full-field point count, for `1<=H<q`,

\[
 N_{de}\le p\gcd(d,e)+4H^2\sqrt p\quad(d,e\le H).
\]

Also `sum_(e<=H) gcd(d,e)<=H tau(d)<=2H^(3/2)`. The matrix `N` is
entrywise nonnegative, and the centered Gram is at most `N` in PSD order.
Thus

\[
 \|T_{d\le H}\|_{\rm op}\le
 \sqrt2\,pH^{3/4}+2p^{3/4}H^{3/2}.                        \tag{14}
\]

Separately, `E_d<=d L_d` gives `||T_(d<=H)||_F<=qH<=pH`. Interpolating
`||X||_(S6)^6<=||X||_op^4 ||X||_F^2` and setting
`H=floor(p^(2/5))` yields

\[
 \boxed{\quad\|T_{d\le H}\|_{S_6}
   \le(2+\sqrt2)^{2/3}p^{41/30}.\quad}                   \tag{15}
\]

More generally, for `k>=2`, `0<alpha<1/2`, and `H=floor(p^alpha)`,
interpolating `S_(2k)` between operator and Frobenius norms gives

\[
 \|T_{d\le H}\|_{S_{2k}}\le(2+\sqrt2)^{1-1/k}
 \begin{cases}
 p^{1+\alpha(3/4+1/(4k))},&0<\alpha\le1/3,\\
 p^{3/4+3\alpha/2+(1-2\alpha)/(4k)},&1/3\le\alpha<1/2.
 \end{cases}                                             \tag{15a}
\]

In particular, `alpha=1/2-epsilon` with `0<epsilon<=1/6` gives
`p^(3/2-(3/2-1/(2k))epsilon)`. Also, for `0<beta<4/5`, a terminal block
of width `M=floor(p^beta)` has `S_(2k)` norm at most
`sqrt(8/3) p^(1/2+5beta/4)` by (13), for every `k>=1`.

With `M=floor(p^(3/4))<=q-1`, (13) gives

\[
 \boxed{\quad\|T_{q-M\le d<q}\|_{S_6}
   \le\sqrt{8/3}\,p^{23/16}.\quad}                       \tag{16}
\]

For `p>=29` these two blocks are disjoint and their complement has
`q-o(q)` columns. Estimates (15)--(16) are genuine restricted-block
savings, not a full estimate. If the complement is partitioned into
arbitrary blocks `D_j`, the triangle inequality for the Schatten-3 norm
of `TT^*=sum_j T_(D_j)T_(D_j)^*` gives

\[
 \|T\|_{S_6}^2\le\sum_j\|T_{D_j}\|_{S_6}^2.
\]

Inserting only (12) yields `||T||_(S6)<=sqrt(8/3)q^(7/4)` whatever the
block sizes; it loses the coherence information needed for the bulk.

## 4. Geometric irreducibility and uniform degree dependence

### 4.1 Products sharing each start variable

Let `k` be an algebraic closure of `F_p`. For **any** two monic
polynomials `f(X),g(Y)` of positive degrees `A,B`, respectively,

\[
 f(X)-g(Y)\quad\text{has at most }\gcd(A,B)
 \text{ geometric irreducible factors, counted with multiplicity}. \tag{17}
\]

In particular it is geometrically irreducible if `gcd(A,B)=1`.
To prove (17), every factor has positive `X`-degree because the
polynomial is monic in `X`. Let `alpha` be a root of one factor over
`k(Y)`, and take a place above `Y=infinity` with ramification index `e`.
Then `v(Y)=-e`, `v(alpha)<0`, and monicity gives
`A v(alpha)=-B e`. Thus `A/gcd(A,B)` divides `e`, so the `X`-degree of
that factor is at least `A/gcd(A,B)`. Their degrees, with multiplicity,
sum to `A`. This works even if a total degree is divisible by the
characteristic.

For a plane curve of total degree `D` over `F_p`, applying the genus bound
and Hasse--Weil to each normalized component, and Bezout to non-rational
conjugate components, gives the explicit consequences

\[
 \#\{(x,y):f(x)=g(y)\}\le\gcd(A,B)p+4D^2\sqrt p,          \tag{18}
\]

\[
 \gcd(A,B)=1\quad\Longrightarrow\quad
 \left|\#\{(x,y):f(x)=g(y)\}-p\right|
 \le3D^2\sqrt p.                                         \tag{19}
\]

For completeness, an absolutely irreducible affine degree-`n` plane
curve has error at most `3n^2 sqrt(p)`: its normalization has genus at
most `(n-1)(n-2)/2`; singular fibres contribute at most that arithmetic
genus, and there are at most `n` points at infinity. Non-`F_p` geometric
components contribute rational points only at pairwise intersections,
which total at most `D^2/2`. The sum of component degrees is at most
`D`, proving (18)--(19).

Apply this to the **actual** products

\[
 Q_{\boldsymbol d}(X)=\prod_{i=1}^3P_{d_i}(X),\qquad
 Q_{\boldsymbol e}(Y)=\prod_{j=1}^3P_{e_j}(Y),
\]

where all six lengths lie in `[1,H]`, `1<=H<q`. If their total degrees
`A=sum d_i`, `B=sum e_j` are coprime, define `N_actual` using
`1<=x<=q-max(d_i)` and `1<=y<=q-max(e_j)`. Then

\[
 \boxed{\quad|N_{\rm actual}-p|\le34H^2\sqrt p.\quad}    \tag{20}
\]

Indeed the geometric degree is at most `3H`; deleting zero-product pairs
costs at most `H^2`, and deleting starts `x=0` or `y=0` costs at most
`A+B<=6H`. In particular, for `0<epsilon<1/4`, the error is at most
`34p^(1-2epsilon)` when `H<=p^(1/4-epsilon)`. This is a uniform
all-prime bound, but only for coprime total degrees and these two shared
starts; it is not the sixth trace (4b).

### 4.2 Products with independent starts

Suppose `r,s>=1`, `r+s>=3`, and every length is in `[1,p-1]`. Then the
hypersurface

\[
 \prod_{i=1}^rP_{d_i}(X_i)-\prod_{j=1}^sP_{e_j}(Y_j)=0        \tag{21}
\]

is geometrically irreducible. For a proof, assume `r>=2` (otherwise swap
sides). Work over the rational-function field in all variables except
`X_1`, and write the equation as `P_(d_1)(X_1)=B/A`, where
`A=product_(i>=2) P_(d_i)(X_i)` and `B=product_j P_(e_j)(Y_j)`.
Since `P_(d_2)` has a simple root at `X_2=-1`, `B/A` has a simple pole
there. For a root `alpha`, a place above that pole satisfies
`d_1 v(alpha)=-e`, so `d_1` divides the ramification index and the field
degree is at least `d_1`. Thus this monic degree-`d_1` polynomial is
irreducible over the rational-function field. Its original coefficients
are primitive because `A` and `B` use disjoint variables; Gauss's lemma
proves irreducibility over `k`.

There is also a **quantitative** bound for the actual nonwrapping
nonzero points of (21). For a length `d=q` extend the notation by
`L_q=0` and `T_(chi,q)=0`; alternatively restrict all lengths to `<q`.
Let `m=r+s` and let `mathcal M` denote their number. Character
orthogonality, with the principal row included, gives

\[
 \left|\mathcal M-{\prod_iL_{d_i}\prod_jL_{e_j}\over q}\right|
 \le p^{m/2}\prod_i d_i\prod_j e_j.                       \tag{22}
\]

Indeed, for `chi!=1`, the complete Weil bound is
`|sum_(x in F_p) chi(P_d(x))| <= (d-1)sqrt(p)`, and deleting `x=0`
gives `|T_(chi,d)| <= (d-1)sqrt(p)+1 <= d sqrt(p)`.

For `m=2k`, if every length is at most `H<=q/2`, the relative error in
(22) is at most

\[
 3^{2k}p^{1-k}H^{2k}.                                    \tag{23}
\]

Thus for `0<epsilon<1/2-1/(2k)`, the range
`H<=p^(1/2-1/(2k)-epsilon)` gives relative error at most
`3^(2k)p^(-2k epsilon)`. In particular, **six independent starts** have
relative error at most `729 p^(-6epsilon)` for
`H<=p^(1/3-epsilon)`. This is one multiplicative product equation, not
three independent pairwise equations. For `H>=sqrt(p)` the uniform
termwise bound `H sqrt(p)` is already at least the trivial bound `p` for
each factor; increasing any fixed `k` does not produce relative
cancellation there by this calculation. It does not exclude genuinely
correlated cancellation across characters or equations.

## 5. Explicit exceptional product fibres

### 5.1 Reflection survives distinct lengths and the Costas restrictions

Assume `p>=13` and `6<=H<=q/2`. Choose an ordered triple of distinct even
lengths `d_i<=H`, put `D=max(d_i)`, `s_i=(D-d_i)/2`, and

\[
 Q(X)=\prod_{i=1}^3P_{d_i}(X+s_i).
\]

The exact identity `P_d(-d-1-X)=(-1)^d P_d(X)` yields
`Q(-D-1-X)=Q(X)`. Consequently the curve `Q(X)-Q(Y)=0` has the two
distinct geometric line components

\[
 X-Y=0,\qquad X+Y+D+1=0.                                 \tag{24}
\]

Thus even the quotient by the diagonal is reducible. Write `L=q-D`, an
even number. For each `x in [1,L-1]` except `x=L/2`, let `y=L-x`.
For each `i`, **individually**

\[
 P_{d_i}(x+s_i)=P_{d_i}(y+s_i),
\]

and both starts are actual factorial starts. There are exactly `L-2`
ordered off-diagonal choices; their separation is an even integer at
least 2, so none is excluded by the adjacent-root Costas restriction.
With `m=floor(H/2)` choices of even lengths, the total over distinct
ordered triples is at least

\[
 \boxed{\quad m(m-1)(m-2)(q-H-2).\quad}                 \tag{25}
\]

These are actual factorial identities, not a synthetic histogram. They
show that any claimed uniform irreducibility of all aligned product
curves after deleting the diagonal is false. They are special product
fibres, not a claimed lower bound for the centered sixth trace.

### 5.2 Complete classification of the one-variable power degeneracy

For an ordered `k`-tuple `d` with entries at most `H<p`, write
`Q_d(X)=product_i P_(d_i)(X)` and
`m_j(d)=#{i:d_i>=j}`. In the rational function field over the algebraic
closure,

\[
 {Q_{\boldsymbol d}(X)\over Q_{\boldsymbol e}(X)}
 =\prod_{j=1}^H (X+j)^{m_j(\boldsymbol d)-m_j(\boldsymbol e)}. \tag{26}
\]

For an integer `t>=2`, this ratio is a `t`-th power **if and only if**
all exponent differences in (26) are divisible by `t`. Equivalently, the
multiplicity of every length in `d` and `e` is congruent modulo `t`, since
successive differences of the `m_j` give those multiplicities. If `t>k`,
this reduces to equality of the two multisets; for `t<=k` there are
additional exceptional families.

For example, let `eta` be the quadratic character, take `d!=e` and any
`h`, and compare the genuinely different triples `(d,d,h)` and `(e,e,h)`.
For every `1<=d,e,h<=H<q`, exactly

\[
 \sum_{x\in F_p}\eta(P_d(x)^2P_h(x))
       \overline{\eta(P_e(x)^2P_h(x))}
 =p-\max(d,e,h).                                         \tag{27}
\]

There are `H^2(H-1)` such ordered parameter triples; for `H<=q/2` every
sum is at least `p-H`. Restricting instead to the common actual start
interval `1<=x<=q-H`, the sum is exactly `q-H`. These partial diagonals
are not permutations of each other and cannot be treated by a uniform
non-power Weil bound. They can of course be isolated as exceptional
terms; (27) alone does not prove a large Schatten norm.

### 5.3 An irreducible genus-zero curve with a large singular correction

For `1<=d<=p-2` consider the genuine product

\[
 C_d:\quad Y^2=P_d(X)P_{d+1}(X)=P_d(X)^2(X+d+1).          \tag{28}
\]

It is geometrically irreducible because `X+d+1` is not a square in the
rational function field. Its normalization is the affine line: put
`z=Y/P_d(X)`, so `X=z^2-(d+1)`. Nevertheless `C_d` has `d` nodes at
`(X,Y)=(-j,0)`, `1<=j<=d`. Writing `eta` for the Legendre symbol,

\[
 \begin{aligned}
 \sum_{x\in F_p}\eta(P_d(x)P_{d+1}(x))
   &=-\sum_{j=1}^d\eta(j),\\
 \#C_d(F_p)&=p-\sum_{j=1}^d\eta(j).                      \tag{29}
 \end{aligned}
\]

The first identity follows because `eta(P_d^2(X)(X+d+1))` agrees with
`eta(X+d+1)` away from the `d` roots of `P_d`, while the complete sum of
the latter is zero. Thus cancelling the square and silently replacing
the character sum at its removed zeroes by a complete linear sum is
invalid.

There is an elementary, explicit obstruction in **every** odd prime
`p>=5`. Set `S_d=sum_(j=1)^d eta(j)`, `0<=d<=p-1`. Discrete Fourier
transform, the quadratic Gauss-sum magnitude `sqrt(p)`, and
`sum_(t=1)^(p-1) csc^2(pi t/p)=(p^2-1)/3` give the exact identity

\[
 \sum_{d=0}^{p-1}S_d^2
 ={p^2-1\over12}+{1\over p}\left(\sum_{d=0}^{p-1}S_d\right)^2. \tag{30}
\]

Since `S_0=S_(p-1)=0` and
`S_(q-d)=-eta(-1) S_d`, some `1<=d<=q/2` obeys

\[
 |\#C_d(F_p)-p|=|S_d|
 \ge\sqrt{{p^2-1\over12(p-2)}}>\sqrt{p/12}.             \tag{31}
\]

Hence no uniform `O(p^(1/2-delta))` error holds for these irreducible
curves, even though their normalizations have genus zero. In fact the
classical Paley theorem gives an absolute `c>0` and infinitely many prime
`p` for which `max_d |S_d|>=c sqrt(p) log log p`; see, for example,
Bonolis, *On the size of the maximum of incomplete Kloosterman sums*,
arXiv:1811.10563, Introduction (iv). By the symmetry just used the
corresponding `d` may be taken at most `q/2`, and `|S_d|<=d` forces
`d>=c sqrt(p) log log p`. Thus even a degree-independent `O(sqrt(p))`
claim is false. The elementary (31) is independent of Paley's theorem.

## 6. Why uncentered product moments do not reach the marked target

The usual sliding-window inequality gives, for `1<=H<=q`,

\[
 q+2C_2\le{q+H-1\over H^2}
   \left(qH+2\sum_{d<H}(H-d)c_d\right).
\]

Writing `V_H(a)=sum_(d<=H)rho_d(a)` and `V_0=0`, this implies

\[
 C_2\le {q^2\over H}+{2q\over H}V_{H-1}(1).             \tag{32}
\]

To obtain a power saving by this particular inequality one must use a
scale `H>>q^(1/2+delta)` and control the **marked** value by
`V_(H-1)(1)<<H q^(1/2-delta)`, up to constants.

For any integer `k>=2`, let `F=V_H^{*k}` be multiplicative convolution.
Since `F(1)>=V_H(1)^k` and `sum F=(sum V_H)^k`,

\[
 V_H(1)\le\left(\sum_aF(a)^2\right)^{1/(2k)},\quad
 \left(\sum_aF(a)^2\right)^{1/(2k)}
 \ge{\sum_aV_H(a)\over q^{1/(2k)}}
 \ge {H\over2}q^{1-1/(2k)}.                              \tag{33}
\]

The last inequality holds for `1<=H<q` since
`sum_a V_H(a)=sum_(d<=H)(q-d)>=Hq/2`. For `k=3`, even the best possible
uncentered product-energy upper bound in (33) is therefore at least
`(H/2)q^(5/6)`, a factor `q^(1/3)` above `H sqrt(q)`. This does not
bound the true singleton from below. It pinpoints why positive product
moments or an average over targets cannot simply be substituted for the
marked, centered cancellation demanded by (1) or (32).

## 7. Verification and status

* `OPENBLAS_NUM_THREADS=1 python3 Submission/check_higher_schatten_factorial_478.py`
  checks the actual Costas ratios, degree and all-lag pair bounds, (11),
  exact marked Gram row, sixth-trace expansion (5), the reflection lower
  bound, the product relaxation for `k=2,3,4,5`, the six-variable
  character count, reflected distinct-length triples, quadratic exceptional
  sums, and (29)--(31). It passes for all 24 primes `5<=p<102` and also `197,401`;
  the product-relaxation enumeration uses `p=5,7,11`.
* `OPENBLAS_NUM_THREADS=1 sage Submission/check_higher_schatten_geometry_478.sage`
  certifies nine sample coprime-total plane curves over all extension
  degrees needed for finite absolute-irreducibility checks; tests the
  reflected factorization; and tests singular and six-variable examples
  over several extensions. These checks do not replace the proofs.

Numerical illustrations, using the full actual matrix, are:

| `p` | `||T||_op/q` | `tr((T* T)^3)/q^7` |
|---:|---:|---:|
| 31 | 1.498533 | 1.168133 |
| 101 | 1.820707 | 2.595543 |
| 197 | 2.069610 | 3.613795 |
| 401 | 1.990243 | 3.422974 |

At `p=13, H=6`, (25) gives 24 genuine ordered reflected configurations;
at `p=11, d=5`, (29) gives `#C_d(F_11)=8`. Finite calculations do not
establish any limiting law or all-prime exponent. The unresolved step is
a power-saving **centered** estimate such as (2), or a weaker estimate
specifically in the marked direction (1), for the long-gap bulk.

`Submission/Spec.lean` has SHA-256
`8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`,
unchanged.
