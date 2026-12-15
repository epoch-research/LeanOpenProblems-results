# Erdős 478: coefficient spectra, p-curvature and a Morse generating polynomial

## Outcome and scope

Let `p` be an odd prime, `q=p-1`, `m=q/2`, and put

\[
 f_n=n!\pmod p\quad(0\le n\le q),\qquad
 F_p(z)=\sum_{n=0}^{q}f_nz^n,\qquad
 A_p=\{f_1,\ldots,f_q\}.
\]

**The requested density theorem is not proved or disproved.** In
particular, nothing below gives either
\(|A_p|/p\to1-e^{-1}\) for all primes or a fixed positive deviation on
infinitely many primes **for the actual factorial sequence**. The examples
with such deviations below are explicitly *synthetic words*, not factorials.
All limiting statements about them are proved as countermodels to specified
intermediate criteria, not as counterexamples to Erdős 478.

The main exact results in this investigation are:

1. An explicit circulant made only of the field values `F_p(a)` has
   eigenvalues `-n!`. Its Krylov rank is **exactly** `|A_p|`, and the
   eigenspace dimensions give the entire factorial multiplicity histogram.
   Hypergeometric differential equations and Newton identities give a second
   exact reconstruction. A Cartesian-incidence argument already in the
   workspace gives the all-prime lower bound `|A_p| >> p^(8/15)`, still
   sublinear; neither reconstruction estimates the rank at linear scale.
2. The homogeneous factorial differential equation has p-curvature `-1`
   relative to `z^2 d/dz`. I give an explicit nonreduced Picard--Vessiot
   ring with differential Galois **group scheme** `mu_p`. On the finite
   torus, however, the natural coefficient representative has a cyclic
   weighted shift with `B^q=-I`, not `B^p=0`. Even its pointed similarity
   class and the fact that its weights permute `F_p^*` allow supports from
   `O(sqrt(p))` to `p-1` in nonfactorial words.
3. For every odd `p`, the actual `F_p` is Morse: its finite critical points
   are simple with distinct critical values, and its geometric and arithmetic
   monodromy groups over the respective rational-function fields are both
   `S_(p-1)`. Its discriminant and even the discriminant of its branch
   polynomial are explicit. In particular, `F_p` is reducible over `F_p`
   for every `p == 1 (mod 4)`. These are theorems about the **values/roots
   of F**, not a factorial coefficient-support bound.
4. For each `p>=5`, explicit nonfactorial polynomials with isomorphic covers
   and the same `S_(p-1)` monodromy have respectively two and `p-1` distinct
   nonzero coefficients. More sharply, for each fixed `K>=2` there are two
   Wilson-reflected synthetic words which have all first `K` Poisson
   occupancy moments, uniformly square-root-log multiplicative-character
   sums, and no collisions among positions `1,...,q` at any lag up to
   `floor(q/log^2 q)`, but whose limiting support densities lie a fixed
   distance on opposite sides of `1-e^-1`.
   They do **not** satisfy the ordered factorial multiplier recurrence.

The computations are reproducible using the two new scripts listed in §8.
The literature search used local `/corpus`, `/opt`, and Mathlib; external
DNS was unavailable. I do not assert literature-wide novelty for any lemma.
`Submission/Spec.lean` was not modified.

## 1. The coefficient-support problem as a circulant spectral rank

Let `g` be a primitive element of `F_p^*` and define the `q` by `q`
circulant, with indices `0,...,q-1`, by

\[
 C_{ij}=F_p(g^{i-j})-1.
\]

The subtraction is essential: at a nonzero field element,
`F_p(z)-1 = sum_(n=1)^q f_n z^n`, so its coefficient in mode zero is
`f_q=-1`; using `F_p` alone would merge `f_0` and `f_q` and cancel them.
Write

\[
 r(a)=\#\{1\le n\le q:f_n=a\},\qquad
 Q_p(T)=\prod_{n=1}^{q}(T-f_n)\in\mathbb F_p[T].
\]

**Exact spectral theorem.** With `e_0=(1,0,...,0)^t`,

\[
 \boxed{\begin{aligned}
 Q_p(T)&=\det(TI+C),\\
 r(a)&=\dim_{\mathbb F_p}\ker(C+aI)\quad(a\ne0),\\
 |A_p|&=\deg\minpoly(C)
       =\operatorname{rank}_{\mathbb F_p}[e_0,Ce_0,\ldots,C^{q-1}e_0].
 \end{aligned}}                                                   \tag{1}
\]

The rank and dimensions in (1) are ordinary integers, not just residues
modulo `p`. In particular

\[
 |A_p|=\deg\gcd(Q_p(T),T^q-1).                                   \tag{2}
\]

*Proof.* The Fourier vector `v_k=(g^(ik))_(0<=i<q)` is an eigenvector of
`C`. Orthogonality on `F_p^*` gives the eigenvalue `q f_k=-f_k` for
`1<=k<q` and `q f_q=-f_q` for `k=0`. The vectors form a basis because
`q` is nonzero in `F_p`. This proves the determinant and nullity identities.
Moreover `e_0=q^(-1) sum_k v_k` has nonzero projection on every eigenspace.
The vectors `C^j e_0` therefore form a Vandermonde Krylov system whose rank
is the number of distinct eigenvalues. Since `T^q-1` is squarefree and
contains all `f_n`, (2) follows. □

Thus even the whole histogram can be expressed without a separate equality
test on factorial pairs:

\[
 \#\{a:r(a)=j\}
 =\#\{a\in\mathbb F_p^*:\operatorname{rank}(C+aI)=q-j\}.          \tag{3}
\]

This is an exact `p`-dependent rank formula, **not** a nontrivial estimate
on the rank. The elementary quotient observation already implies
`|A_p|(|A_p|-1)>=q-1`, since `f_n/f_(n-1)=n` for `2<=n<=q` gives all
nonidentity ratios. This lower bound is only of square-root scale.

### 1a. Hypergeometric and Newton reconstruction

For `k>=1`, let

\[
 S_k=\sum_{n=1}^q f_n^k\in\mathbb F_p,\quad
 F_{k,p}(z)=\sum_{n=0}^q f_n^kz^n,\quad
 \theta=z\frac d{dz},\quad B_k=z(\theta+1)^k.
\]

Then, as polynomial identities in characteristic `p`,

\[
 (1-B_k)F_{k,p}=1,\qquad S_k=F_{k,p}(1)-1.                     \tag{4}
\]

On the rational function field `F_p(z)`, `theta^p=theta` and

\[
 B_k^p=z^p\prod_{j=1}^{p}(\theta+j)^k
       =z^p(\theta^p-\theta)^k=0,\qquad
 F_{k,p}=\sum_{j=0}^{p-1}B_k^j(1).                               \tag{5}
\]

In particular the solution of (4) in `F_p(z)` is unique. If
`Q_p=T^q+c_1T^(q-1)+...+c_q`, `c_0=1`, then for `1<=j<=q`

\[
 j c_j=-\sum_{k=1}^j c_{j-k}S_k,\qquad
 \operatorname{tr}(C^k)=(-1)^kS_k.                               \tag{6}
\]

There is no division by zero in Newton's formula, because `j<p`. Thus
(4)--(6), followed by (2), are a second exact computation of `|A_p|`.
The operator order `k`, the number of moments needed, and the matrix size
all grow with `p`; (5) is not a cancellation estimate.

Even the first evaluation `F_p(1)=sum_(n=0)^q n!` is Kurepa's left
factorial residue; the assertion that it never vanishes for an odd prime
is itself open in the cited local source. This does not imply that a
support estimate must solve Kurepa, but it cautions against treating the
special-function evaluations as already known.

The finite-field `S_k` should not be confused with complex-valued character
sums. One can reduce the cyclotomic sum for `chi_k(g)=exp(2*pi*i*k/q)`
modulo a prime over `p` sending the root of unity to `g`; its reduction is
`S_k`. A complex absolute-value bound does not itself bound a residue
modulo `p` or the degree in (2).

### 1b. An all-prime rank lower bound, still sublinear

The actual ordered recurrence and the Cartesian incidence theorem of
Stevens--de Zeeuw give the stronger, unconditional estimate

\[
 \boxed{|A_p|=\operatorname{rank}[e_0,Ce_0,\ldots,C^{q-1}e_0]
        \gg p^{8/15}.}                                             \tag{6a}
\]

This consequence was already derived in
`Submission/IndependentIncidenceResultants.md`; it is included here as a
checkable bound on the exact rank, not as a novelty claim. It is not a
positive-density estimate.

For completeness, let `B=A_p`, `k=|B|`, `S=B^(-1)`, and let `R(z)` count
`(b,x) in B x S` with `b^2 x+b=z`. The `q-1` consecutive-factorial pairs

\[
 (b,x)=(f_n,f_{n-1}^{-1}),\quad 1\le n<q,
\quad bx=n,\quad b^2x+b=f_{n+1}\in B
\]

are distinct. By Cauchy, `(q-1)^2<=k sum_z R(z)^2`. For `b,c in B`,
equality of two representations is an incidence on `S x S` with

\[
 y=(b/c)^2x+(b-c)/c^2.
\]

The `b=c` part contributes `k^2`. Each other line occurs at most twice:
its nonzero intercept and slope determine `c` after choosing one of at
most two values of `b/c`. Hence there are `M=Theta(k^2)` distinct lines. If
`k^3<=c_0p^2` for a sufficiently small absolute `c_0`, the Cartesian
incidence bound
`I(S x S,L) << k^(3/4) k^(1/2) M^(3/4)+M << k^(11/4)` applies, so
`q-1 << k^(15/8)`. Otherwise `k >> p^(2/3)`, which is stronger than (6a).
The cited theorem's size conditions are `k^3<=M^3` and `kM<<p^2`, both
satisfied in the first case. The finitely small cases are absorbed in the
constant. This proof crucially uses the actual relation
`f_(n+1)=(n+1)f_n`; the permutation-shift countermodels below need not
satisfy it. The same proof with the `N-2` interior indices gives the
stronger interval statement
\(\#\{f_n:n\in I\}\gg N^{8/15}\) whenever
\(I\subseteq\{0,\ldots,p-1\}\) is an interval of length `N`.

## 2. The differential module and its actual p-curvature

Let `K=F_p(z)`, `partial=d/dz`, `delta=z^2 partial`, and

\[
 L=\delta+(z-1),\qquad a(z)=\frac{z-1}{z^2},\qquad
 \nabla=\partial+a(z).
\]

The differential equation in the question is `L F_p=-1`. The
characteristic-`p` operator formula
`(delta+b)^p=delta^p+delta^(p-1)(b)+b^p` gives

\[
 \delta^p=0,\qquad \delta^{p-1}(z-1)=-z^p,\qquad
 \boxed{L^p=-1,\quad F_p=L^{p-1}(1).}                            \tag{7}
\]

For example, `delta^p` is a derivation and kills `z`; the identity then
holds on all of `K`. In the ordinary-derivative normalization,

\[
 \nabla^p=-z^{-2p},\quad
 \partial^{p-1}a+a^p=-z^{-2p}.                                  \tag{8}
\]

Thus the rank-one p-curvature is nonzero. Equation (7) also proves that
`F_p` is the unique rational solution of `L F=-1`, and that the homogeneous
equation has no nonzero solution in `K`.

### 2a. The differential Galois group, including nilpotents

The constant field is `C=F_p(z^p)=K^p`. Define the differential `K`-algebra

\[
 R=K[Y]/(Y^p-1),\qquad \partial Y=-aY.                            \tag{9}
\]

This derivation is well-defined, `Y` is invertible, and
`(Y-1)^p=0` but `Y-1!=0`. We use the ordinary one-derivation
Picard--Vessiot-ring definition; the extended derivation is **not**
assumed to have zero `p`th iterate. For `0<=j<p`,

\[
 \partial^p(Y^j)=jz^{-2p}Y^j.                                   \tag{10}
\]

Indeed apply the same p-curvature formula to `-j a`. The `p` eigenvalues
in (10) are distinct, and `partial^p` kills `K`. Consequently a constant
of `R` lies in `K`, hence the constants of `R` are exactly `C`. The same
eigenvalue projections show that a nonzero differential ideal contains a
unit `bY^j`, hence is all of `R`. Thus (9) is a simple Picard--Vessiot
ring for the homogeneous equation. Its differential automorphism functor
sends `Y` to `uY` with `u^p=1`, so its group scheme is

\[
 \boxed{\operatorname{Gal}_\partial(R/K)=\mu_p\quad\text{over }C.} \tag{11}
\]

This is a nonreduced group scheme, although its `C`-points are just the
identity. In fact there is **no differential field** solution extension
with the same constants: a solution `y` would have `y^p in C=K^p`, hence
`y in K`, contrary to (7). The affine rank-two system for `LF=-1` splits
by the rational particular solution `F_p` and has the same group scheme.
For any other rational particular solution `H`, the equation `L Y=L H`
has the same homogeneous module and group scheme. Its inhomogeneous source
need not be `-1`. This is why (11), without the complete source/coordinate
information, is not a coefficient-distribution theorem.

### 2b. Why p-curvature does not simply descend to field values

Set `V=F_p[z]/(z^q-1)` and use the unique degree-`<q` representative. On
basis vectors `e_n=z^n`, define `Theta e_n=n e_n` for `0<=n<q`; let `P`
be multiplication by `z` in `V`. **Theta is not the derivation induced
from `z d/dz`:** `theta(z^q-1)=qz^q` is `-1` modulo `z^q-1`, so that
ideal is not differential-stable. Put

\[
 B=P(\Theta+1),\quad B e_n=(n+1)e_{n+1\bmod q},\quad
 h=F_p\bmod(z^q-1)=\sum_{n=1}^{q-1}f_nz^n.
\]

Wilson now gives the exact finite-dimensional identities

\[
 \boxed{B^q=-I,\quad B^p=-B,\quad (I-B)h=1+z,\quad
 (I-B)^{-1}=\tfrac12\sum_{j=0}^{q-1}B^j.}                       \tag{12}
\]

This is not the nilpotent operator of (5): imposing `z^q=1` changes the
operator because the quotient is not differential-stable. Equation (12)
can also be checked coefficient by coefficient; the constant term of `h`
is `f_0+f_q=0`.

The pointed cyclic spectrum is still far too weak to determine coefficient
support. Replace the weights `1,2,...,q` by any permutation
`w_0,...,w_(q-1)` of `F_p^*` with `w_0=1`, and set
`B_w e_i=w_i e_(i+1 mod q)`. Then `B_w^q=-I`, and every `B_w` is
*diagonally conjugate* to the original `B` by a diagonal matrix fixing both
`e_0` and `e_1`. Hence the pointed pairs `(B_w,1+z)` are all isomorphic.
The unique solution of `(I-B_w)h_w=1+z` has coefficients

\[
 (h_w)_0=0,\qquad (h_w)_j=w_1\cdots w_{j-1}\quad(1\le j<q),
\]

and appending `-1` gives precisely the `q` partial products of the full
permutation word `w_0,...,w_(q-1)`.

There are such words with `O(sqrt(q))` and with `q` distinct partial
products. For the high example, write the exponent group as `Z/qZ` and
use the Walecki vertex list `v_(2j)=j`, `v_(2j+1)=q-1-j`
(`0<=j<m`). Its successive differences are all nonzero residues exactly
once; prepend the zero difference. The partial sums visit every group
element and end at `m`.

For the low example put `h0=ceil(sqrt(m))`. For every `1<=a<m`, write
`a=u h0+v`, `0<=v<h0`, and add the two directed edges
`-v -> u h0` and `u h0 -> -v`. Their labels are `a,-a`; the edge graph is
connected and balanced, and has an Euler circuit starting at 0. Prepend a
zero loop and append `0 -> m`. These `q` edge labels are all residues once,
and all prefix vertices lie in
`{0,-1,...,-(h0-1)} union {h0,2h0,...} union {m}`, of size `O(sqrt(q))`.
Exponentiating with `g` gives the multiplier permutation. These artificial
words are not claimed to have the factorial *ordering* or full Wilson
reflection. They show exactly what (12), its similarity class, and the
multiplier permutation **alone** fail to control.

## 3. Truncated exponential, binomial transform, and a discriminant theorem

Let

\[
 E_p(x)=\sum_{n=0}^q\frac{x^n}{n!},\qquad
 d_n=n!\sum_{j=0}^n\frac{(-1)^j}{j!}\quad\text{(derangements mod }p),
\]

and define `D(u)=sum_(n=0)^q d_n u^n`. Wilson's theorem gives

\[
 \boxed{F_p(z)=-z^q E_p(-1/z),\quad E_p'=E_p+x^q,\quad
 D(u)=(1+u)^qF_p\!\left(\frac{u}{1+u}\right).}                  \tag{13}
\]

The right side of the last identity is a polynomial; its `u^n`
coefficient is `sum_(k<=n) (-1)^(n-k) binom(n,k) k! = d_n`.
Here `d_0=1`, `d_1=0`, `d_2=1`, and
`d_n=n d_(n-1)+(-1)^n`. Define the degree-`p-2` polynomial

\[
 W_p(u)=\frac{D(u)-1-u^p}{u^2}
       =\sum_{n=2}^q d_nu^{n-2}-u^{p-2}.                          \tag{14}
\]

**Theorem.** For every odd prime, with discriminants taken over `F_p`,

\[
 \boxed{\begin{aligned}
 \operatorname{disc}_z F_p(z)&=(-1)^m,\\
 \operatorname{disc}_z(F_p(z)-T)&=(-1)^{m+1}W_p(T-1),\\
 \operatorname{disc}_u W_p(u)&=(-1)^{m-1}.
 \end{aligned}}                                                    \tag{15}
\]

Both `F_p` and `W_p` are squarefree. In the factorization over `F_p`, the
number of irreducible factors of `F_p` has the parity of `m`; the number
of factors of `W_p` is odd. Thus for every `p == 1 (mod 4)`, `F_p` is
reducible over `F_p`.

*Proof.* For a root `alpha` of `F_p`, the differential equation gives
`F_p'(alpha)=-alpha^(-2)`. The roots have product `-1`, the leading
coefficient is `-1`, and the standard product formula for a discriminant
gives the first line of (15).

For `T` transcendental, if `alpha` is a root of `F_p(z)-T`, put
`beta=1-1/T`. The ODE gives
`F_p'(alpha)=T(beta-alpha)/alpha^2`. The root product is `T-1`, so

\[
 \operatorname{disc}_z(F_p-T)=(-1)^{m+1}
 \frac{T^q\bigl(F_p(1-1/T)-T\bigr)}{(T-1)^2}.
\]

With `u=T-1`, (13) and `T^p=1+u^p` turn this into the second line of
(15). The initially rational expression is therefore a polynomial.

The derangement recurrence gives

\[
 u^2D'(u)+(u-1)D(u)+(1+u)^q=0,
 \quad u^2W_p'(u)+(3u-1)W_p(u)+(1+u)^q=0.                      \tag{16}
\]

Also `W_p(0)=1`, `W_p(-1)=-1`. At a root `u` of `W_p`, (16) implies
`W_p'(u)=-(1+u)^q/u^2 != 0`. Thus `W_p` is squarefree. Its degree
`d=q-1` is odd, its leading coefficient is `-1`, and its root products
satisfy `prod u=1`, `prod(1+u)=-1`. Therefore `prod W_p'(u)=-1`, and
the discriminant formula gives `(-1)^(d(d-1)/2)=(-1)^(m-1)`.

For a squarefree polynomial over an odd finite field, the quadratic
character of its discriminant is the sign of Frobenius on its roots,
namely `(-1)^(degree-number of irreducible factors)`. Applying this to
both discriminants proves the parity statements. □

### 3a. A special fibre of the reciprocal exponential

The reciprocal identity is **not** a conjugacy of the value covers: its
factor `-z^q` depends on the input. In fact, unlike `F_p`, the truncated
exponential need not be Morse. Put

\[
 J_p(z)=\frac{F_p(z)-1}{z}=-z^{q-1}E_p'(-1/z),\qquad
 H_p(x)=\gcd(E_p'(x),x^q-1).
\]

There are exact identities and bounds

\[
 \boxed{\begin{aligned}
 \operatorname{disc}(J_p)&=(-1)^{m-1},\\
 H_p&=\gcd(E_p+1,x^q-1),\qquad H_p^2\mid E_p+1,\\
 \#\{z\in\mathbb F_p:F_p(z)=1\}&=1+\deg H_p\le m+1.
 \end{aligned}}                                                  \tag{16a}
\]

Also `J_p` is squarefree and has an odd number of irreducible factors.
For example, at `p=11`, the distinct field elements `4` and `10` are
both critical points of `E_p` and have the same critical value `-1`, so
`E_p` is not Morse. This says nothing by itself about the number of
**coefficient values** of `F_p`.

*Proof.* The displayed formula for `J_p` follows from
`E_p'=E_p+x^q`. At a root `r` of `J_p`, the ODE gives
`F_p'(r)=-1/r`, so `J_p'(r)=-1/r^2`. Its roots have product 1, its
leading coefficient is `-1`, and its degree is `q-1`; the usual
product formula gives the discriminant. It is squarefree, and this
discriminant is a square in `F_p`, so Frobenius parity gives an odd
factor count.

Since `x^q=1` on `F_p^*`, the two gcds in (16a) are identical and split
into distinct linear factors. At a field root `x` of `E_p+1`,
`E_p'(x)=0` and `E_p''(x)=E_p'(x)-x^{q-1}=-x^{q-1}!=0`, so each
such root is double and `H_p^2` divides `E_p+1`. The latter has degree
`q`, hence `deg H_p<=m`. For nonzero `z in F_p`,
`F_p(z)=-E_p(-1/z)`, so these roots biject with the nonzero field
solutions of `F_p(z)=1`; the additional solution is `z=0`. □

### 3b. Full symmetric monodromy for the actual generating function

**Theorem.** For every odd `p`, `F_p(z)-T` has geometric and arithmetic
Galois groups `S_q` over `Fbar_p(T)` and `F_p(T)`, respectively.

*Proof.* At a zero `r` of `F_p'`, the original ODE gives
`F_p(r)=1/(1-r)`; `r=0,1` are impossible because `F_p'(0)=1` and
`F_p'(1)=-1`. Differentiating the ODE and using `F_p'(r)=0` yields
`r^2 F_p''(r)=-F_p(r) != 0`. Thus all `q-1` critical points are simple,
and their critical values are distinct because `r -> 1/(1-r)` is
injective. The finite inertia permutations are transpositions. The cover
is transitive, and its Galois closure is tame since its group is a subgroup
of `S_q` and `p` does not divide `q!`. The normal subgroup generated by
all finite inertia groups is the entire geometric group: a nontrivial
quotient cover tamely ramified only at infinity is impossible by
Riemann--Hurwitz. A transitive group generated by transpositions is the
full symmetric group. The arithmetic group lies between the geometric
group and `S_q`, so it is also `S_q`. □

The Galois closure has genus

\[
 1+\frac{q!}{2}\left(\frac{q-3}{2}-\frac1q\right).              \tag{17}
\]

This is already enormous compared with `p`: the usual fixed-degree
Chebotarev intuition cannot be used with a uniform error here. More
fundamentally, the theorem concerns `F_p` as a map on **input values**;
Erdős 478 concerns its **coefficients**.

## 4. Same cover, radically different coefficient support

For `p>=5` and `a in F_p^*`, consider

\[
 G_a(z)=(z-a)^q-2z^q=G_1(z/a).
\]

Because `a^q=1`, its coefficient at `z^n` is `a^(-n)` for `0<=n<q`,
and its last coefficient is `-1`. In particular every coefficient is
nonzero and

\[
 \boxed{|\{[z^n]G_a:0\le n\le q\}|
 =\operatorname{ord}(a)+\mathbf1_{\operatorname{ord}(a)\text{ odd}}.} \tag{18}
\]

For `a=1` this is 2; for a primitive `a` it is `q`. Both polynomials have
constant coefficient 1 and leading coefficient `-1`, and `G_1` also has
linear and next-to-leading coefficients 1, as does `F_p`.

These covers are isomorphic by the displayed input dilation. Consequently
`G_1` and `G_a` have the *same* value-fibre cardinalities over every
finite extension of `F_p`, the same branch discriminant, and the same
arithmetic and geometric monodromy. In fact each is Morse and has group
`S_q`:

*Proof of Morse assertion.* Scale to `a=1`, put `n=p-2` and
`lambda=1/2`. A critical point is neither 0 nor 1; with
`u=z/(z-1)` it satisfies `u^n=lambda`, giving `n` simple critical points.
Its critical value is `-(u-1)^(-n)`. If two roots `u!=v` of
`X^n-lambda` gave the same value, put `s=u+v`, `t=uv`. The identities
`u^p=lambda u^2`, `v^p=lambda v^2` imply

\[
 2\lambda t-(\lambda+1)s+2=0,
 \qquad s(\lambda-1)(\lambda+1)(\lambda s-2)=0.
\]

The second equation follows by taking the Frobenius of the first and
eliminating `t`. Since `lambda` is neither 0 nor `+/-1`, `s=0` would
contradict oddness of `n`, while `lambda s=2` gives `t=1/lambda^2` and
hence `(u-v)^2=0`. Both are impossible. The same tame-monodromy argument
as above gives `S_q`. □

This is an obstruction to using even the **full isomorphism class of the
value cover** to infer coefficient support. It does not give a counterexample
to (7): the polynomials `G_a` do not satisfy the factorial equation with
source `-1`.

## 5. Character sums and the precise missing cancellation

For complex multiplicative characters, put
`Z_chi=sum_(n=1)^q chi(f_n)`. Fourier inversion gives

\[
 r(a)=\frac1q\sum_\chi Z_\chi\overline{\chi(a)},\qquad
 \frac1q\sum_a(r(a)-1)^j
 =\frac1{q^j}\!\sum_{\substack{\chi_1,\ldots,\chi_j\ne1\\
                                  \chi_1\cdots\chi_j=1}}
                    Z_{\chi_1}\cdots Z_{\chi_j}.               \tag{19}
\]

This is exact; no cancellation in the constrained multi-character sum is
being asserted. The `j=2` case is the usual character energy. The known
Garaev--Luca--Shparlinski pointwise estimate on a full interval is
`max_(chi!=1)|Z_chi| << p^(7/8)(log p)^(1/4)`; their average square bound
gives only `sum_a r(a)^2=O(p^(3/2))`. These do not yield the Poisson
collision moments, much less the support constant.

For a direct real-valued target, set

\[
 C_j=\sum_{a\ne0}\binom{r(a)}j,\qquad
 P_p(s)=\frac1q\sum_{a\ne0}s^{r(a)}
       =\frac1q\sum_{j=0}^q(s-1)^j C_j\quad(0\le s\le1).          \tag{20}
\]

If `N_0` is the number of missing nonzero residues, then
`0<=P_p(s)-N_0/q<=s`. Hence, for *any* chosen `s_p -> 0`, the original
conjecture is **equivalent** to `P_p(s_p)->e^(-1)`. For example,
`N_0=floor(sum_(a!=0)(2q)^(-r(a)))`. This is exact but still contains the
full histogram. It is sufficient (not necessary) to prove
`C_j/q -> 1/j!` for every fixed `j`: Bonferroni bounds and the alternating
series for `e^-1` then squeeze `N_0/q`. The next theorem shows why a
*fixed finite* list of these moment estimates and very strong character
cancellation are insufficient, even with Wilson reflection.

## 6. A Wilson-reflected finite-moment and short-lag barrier

**Synthetic countermodel theorem.** Fix any integer `K>=2` and let

\[
 \eta_K=\frac{e^{-1}}{2(K+1)!}>0.
\]

For every sufficiently large odd prime there exist two words
`w^+_0,...,w^+_q` and `w^-_0,...,w^-_q` in `F_p^*` such that, for each
sign:

1. `w_0=w_1=w_(q-1)=1`, `w_q=-1`, `w_m=m!`, and
   `w_n w_(q-n)=(-1)^(n+1)` for all `0<=n<=q`;
2. writing `r(a)=#{1<=n<=q:w_n=a}`,
   \(q^{-1}\sum_a\binom{r(a)}j\to1/j!\) for every `0<=j<=K`;
3. uniformly over all nonprincipal multiplicative characters,
   \(\left|\sum_{n=1}^q\chi(w_n)\right|
        =O_K(\sqrt q\,(\log q)^{3/2})\);
4. `w_i != w_j` whenever \(1\le i<j\le q\) and
   \(j-i\le H_p=\lfloor q/(\log q)^2\rfloor\), and `w_2 != 2`; and
5. the support densities converge to
   \(1-e^{-1}\mp\eta_K\), respectively.

These are not factorial words and are not counterexamples to the original
problem. In particular, their consecutive ratios are not the prescribed
ordered multipliers `1,2,...,q`; they need not even form a permutation.
For primes with `(5/p)=1`, condition 4 also disagrees with the actual exact
factorial gap-two count. Condition 4 is only stronger than the **upper
bound** on short-lag collisions, not a reproduction of all gap identities.

### Proof: perturb Poisson and realize reflection

For `j>=0` let

\[
 \pi_j^\pm=\frac{e^{-1}}{j!}
 \;\pm\;\eta_K(-1)^j\binom{K+1}{j},                            \tag{21}
\]

where the binomial coefficient is zero for `j>K+1`. All probabilities
are nonnegative: for `j<=K+1` the absolute perturbation is at most half
of `e^-1/j!`. The `(K+1)`st finite-difference identity gives

\[
 \sum_j\pi_j^\pm=1,\quad \sum_j j\pi_j^\pm=1,\quad
 \sum_j\binom j\ell\pi_j^\pm=1/\ell!\ (0\le\ell\le K),\quad
 \pi_0^\pm=e^{-1}\pm\eta_K.                                    \tag{22}
\]

The generic orbits of `a -> -a` and `a -> a^(-1)` have four elements.
Let their number be `M`; there are only two or four exceptional labels.
Choose `M` nonnegative integers `t_O` with empirical law tending to
`pi^+` or `pi^-`, maximum `O(log p)`, and total `M-kappa`, where
`kappa` is 0 or 1 as in the table below. Such integers exist by truncating
at `ceil(log M)`, rounding the counts, and correcting `O(log^2 M)` units
using distinct zero/positive bins; the Poisson tail is negligible. Set
`r(a)=t_O` on every generic four-orbit `O`.

Let `h=m!`; when `p=1 (mod 4)`, `h^2=-1`, while for `p=3 (mod 4)`,
`h=+/-1`. Put `delta=1` if `h=1` and 0 otherwise. The exceptional counts
and pair placements are:

| `p mod 8` | `r(1), r(-1)` | `r(h), r(-h)` when `h^2=-1` | extra reflected pairs | `kappa` |
|---|---|---|---|---:|
| 1 | `5, 2` | `1, 0` | even `(1,-1)`, odd `(1,1)` | 1 |
| 5 | `2, 1` | `1, 0` | none | 0 |
| 3 | `2+delta, 4-delta` | -- | odd `(-1,-1)` | 1 |
| 7 | `3+delta, 3-delta` | -- | even `(1,-1)` | 1 |

Besides these extra pairs, always put `(w_0,w_q)=(1,-1)`,
`(w_1,w_(q-1))=(1,1)`, and `w_m=h`. The table makes the total number
of occurrences exactly `q` and leaves an **even** number of slots of each
parity on the left half.

On a generic orbit `{a,-a,a^-1,-a^-1}`, the even-reflection pairs
`(a,-a^-1),(-a,a^-1)` and the odd-reflection pairs
`(a,a^-1),(-a,-a^-1)` are two perfect matchings. For an orbit of count
`t_O`, use any `b_O` copies of the even matching and `t_O-b_O` of the
odd matching. Since `0<=b_O<=t_O`, choose the `b_O` to fill the remaining
even slots exactly; the odd slots are then filled automatically. This
constructs the full Wilson-reflected word and gives (2) and (5) from (22).

### Proof: simultaneous character cancellation

Randomly permute the fixed `t_O` among the generic orbits. For a fixed
nonprincipal `chi`, write `W_O(chi)=sum_(a in O) chi(a)`, so
`|W_O(chi)|<=4` and `sum_O W_O(chi)=O(1)` because the total character sum
on `F_p^*` is zero and there are only `O(1)` exceptional elements. A
swap of two assigned orbit counts changes the character sum by
`O(log p)`. The bounded-difference/Azuma inequality for a uniformly random
permutation, applied to real and imaginary parts, yields

\[
 \Pr\{|Z_\chi-\mathbb E Z_\chi|>t\}
 \le4\exp\!\left(-\frac{t^2}{C p\log^2p}\right)
\]

with an absolute constant `C`. A union bound over the `q-1` nonprincipal
characters gives an assignment with (3). Its expected character sums are
`O(1)`. This is a genuine existence proof, not an assertion that the true
factorials have such strong cancellation.

### Proof: eliminating short collisions without changing the histogram

The constructed word has maximum multiplicity `R=O(log p)`. More
generally, in any such reflected word with the five protected values in
(1), if `H R=o(q)` and `H<m-2`, one can remove all collisions of positive
lag at most `H` **between positions `1,...,q`**, while preserving the
histogram, reflection, and those protected values. Position `0` is excluded:
`w_0=w_1=1` is an unavoidable collision of the extended list. Here is the
finite swapping argument.

If a short collision exists, at least one of its positions belongs to a
movable reflected pair `{u,q-u}`, `2<=u<m`; the protected positive
positions have no short collision among themselves. Swap that whole pair
with `{t,q-t}` for another left index `t` of the same parity. There are
`q/4+O(1)` candidate `t`. Exclude candidates within distance `H` of the
source pair or midpoint; candidates whose pair entries coincide; those
whose entries appear within distance `H` of the source pair; and those
whose positions lie within distance `H` of an occurrence of either source
entry. There are only `O(HR+H+R)` exclusions: an equal-entry reflected
pair must use one of the at most four solutions of `x^2=+/-1`, and each
label occurs at most `R` times. For large `p` a candidate remains. The
swap makes no new short collision involving any of the four moved positions
and removes the chosen one. Repeating strictly decreases the finite number
of short collisions. Taking `H=H_p` is allowed because `H_p R=o(q)`.
Histogram-based character sums and moments are unchanged. If the result
has `w_2=2`, make one further safe same-parity pair swap involving
`{2,q-2}`, also excluding the at most `R` candidates whose left entry is
2. This preserves the zero-collision property and forces `w_2!=2`. Thus
the words are demonstrably nonfactorial for every sufficiently large
prime. □

This barrier remains compatible with using **additional** factorial
arithmetic not listed above. In particular, the complete recurrence and
its exact root counts have not been transferred to the model.

## 7. What would finish the actual problem

The exact reduction (1) asks for an asymptotic rank of a `p`-dependent
Krylov matrix, equivalently a gcd degree in (2). The exact reduction (20)
asks for the zero-mass of the *actual* factorial multiplicities. Equation
(19) exposes the missing signed, high-order character correlations. None
of the ODE uniqueness, p-curvature, the `S_q` value monodromy, or the
currently cited pointwise/mean-square character bounds evaluates these
quantities.

It would suffice, for example, to prove the factorial estimates
`C_j/q=1/j!+o(1)` for **every fixed** `j`, or directly
`P_p(s_p)=e^-1+o(1)` for a single `s_p -> 0`. Conversely, an actual
all-prime bound separating the limsup or liminf of `|A_p|/p` from
`1-e^-1` by a fixed epsilon on infinitely many primes would disprove the
Spec. These are stated as targets, not established estimates.

## 8. Reproducibility and sources

Run from `/workspace/leanproject`:

```text
PATH=/opt/sage/bin:$PATH /opt/sage/bin/python \
  Submission/check_generating_functions_new478_sage.py
python3 Submission/check_generating_functions_new478.py
# Optional: also check H=floor(q/log(q)^2) at p=100003
python3 Submission/check_generating_functions_new478.py --long
```

The Sage script checks all 45 odd primes below 200 for the ODE, small-`k`
hypergeometric equations, occupancy gcd and Newton identities, reciprocal
truncated exponential, special-fibre identities (16a), derangement
transform, discriminants, squarefreeness, and factorization parity; the
more expensive symbolic branch-resultant, differential-ring, and
matrix/Krylov checks have the smaller bounds visible in the script. It
checks the `G_a` coefficient formula and isomorphic value histograms
through `p<=101` and symbolic branch discriminants through `p<=31`.
These finite tests supplement, but do not replace, the proofs.

The Python script verifies the two multiplier-permutation shift models and
four Wilson congruence classes. For example, at `p=100003`, the actual
factorial support is `63243/100002=0.632417`, while the two **synthetic**
reflected models have `0.602048` and `0.663327`, compared with their
respective limiting targets `0.601464` and `0.662777`. In each model the
script removes all collisions among positions `1,...,q` at lags
`1,...,100`, verifies the reflection and histogram exactly, and finds only
`63416` or `63398` distinct consecutive multipliers rather than
`q=100002`. The optional long check at
that prime verifies the full sample cutoff `H=754`; it removes 1479 short
collision pairs in 722 reflected-pair swaps. FFT character magnitudes are
numerical; the algebraic/word checks are exact. Finite data do not
establish any factorial asymptotic.

Relevant local sources include:

* `Submission/Spec.lean` for the exact all-prime target.
* `/corpus/src/math_0403422/math0403422.tex`, Garaev--Luca--Shparlinski,
  Theorems `Char-Indiv` and `Char-Aver` for the character-sum bounds.
* `/corpus/src/2204.01153/2204.01153.tex`,
  Grebennikov--Sagdeev--Semchankau--Vasilevskii, for the product-set and
  `(sqrt(2)+o(1))*sqrt(p)` factorial lower bound; this is not a positive
  density bound.
* `/corpus/src/1505.01198/factorialsfinal.tex`, Klurman--Munsch, for
  factorial distribution and prior average missing-residue bounds.
* `/corpus/src/2011.07582/OnFactorialsModp.tex`, Cobeli--Zaharescu, for
  Poisson occupancy of almost all random maps/tuples; the corresponding
  factorial occupancy is explicitly a conjecture there, not their theorem.
* `/corpus/src/1609.06284/1609.06284.tex`, Stevens--de Zeeuw,
  Theorem `cartszemtrot`, for the Cartesian incidence bound in (6a).
* `/corpus/src/1803.11066/`, Avitabile--Mattarei, for background on the
  characteristic-`p` truncated exponential.
* `/corpus/src/1904.09196/1904.09196.tex`, Andrejić--Bostan--Tatarevic,
  on Kurepa's left factorial residues and computations through `2^40`.
* `Submission/OccupancyPolynomial478.md`,
  `Submission/InterpolationMonodromy478.md`, and
  `Submission/SkewProductDynamics478.md` for related existing finite-field,
  occupancy, and permutation-word reductions in this workspace. In
  particular, their earlier generating-function p-curvature calculation is
  consistent with (7); the Krylov bridge, explicit branch-discriminant
  computation, and the barriers here are presented with full proofs above.
* Mathlib has `ZMod.wilsons_lemma` in `Mathlib/NumberTheory/Wilson.lean`
  and `ZMod.cast_descFactorial` in `Mathlib/Data/ZMod/Factorial.lean`.
  No Mathlib theorem located in this search supplies the missing density.
