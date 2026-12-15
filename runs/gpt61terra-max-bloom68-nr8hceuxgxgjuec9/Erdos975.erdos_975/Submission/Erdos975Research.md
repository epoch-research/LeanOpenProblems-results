# Erdős 975: existence-only reduction and the remaining obstruction

**Outcome.** No proof or disproof of the requested limit was obtained. The
argument below gives an unconditional reduction that does *not* assume the
usual predicted constant, together with several rigorous tests showing why
natural scaling, Tauberian, and mean-value shortcuts do not settle it. The
analytic number theory quoted below is not formalized in these files. The
finite divisor partition and an abstract limit equivalence are proved in Lean
in `Erdos975Pairing.lean`, and a concrete eligible cubic is proved in
`Erdos975Cubic.lean`. `Spec.lean` was not changed.

**Further checked progress.** The companion note `Erdos975MovingRoot.md` uses
Hooley plus Martin--Sitar's moving-target inequality to prove a uniform
`o(x)` moving-root estimate for moduli up to a fixed multiple of `x`. This
sharpens the switching and diagonal comparison to explicit second-order
terms, treats `C^1` weights, and recovers a two-term asymptotic for every
irreducible quadratic. The corresponding finite weighted-cutoff and sparse
absolute-discrepancy identities are kernel-checked without `sorryAx` in
`Erdos975CutoffSmoothing.lean`. `Erdos975SquareRoot.md` further uses the
actual square-root hyperbola to reduce the cubic's unproved root estimate to
moduli between `x` and `x^{3/2}`; `Erdos975Hyperbola.lean` kernel-checks the
exact comparison with the fixed band. The required large-modulus estimate
is still not obtained.

## 1. Local root mean and small divisors

Let `f` be as in the specification, with degree `d >= 2` and positive leading
coefficient `a`, and put

\[
 \rho(q)=\#\{r\pmod q:f(r)\equiv0\pmod q\},\qquad
 N(x;q)=\#\{1\le n\le x:q\mid f(n)\}.
\]

The hypotheses imply that `f` is primitive and irreducible over `Q`, and has
no integral zero when `d >= 2`. It is eventually positive and increasing.
Changing the finitely many nonpositive values to absolute values only changes
the summatory divisor function by a constant. Let

\[
 C_f=\prod_p(1-p^{-1})\sum_{j\ge0}\frac{\rho(p^j)}{p^j}>0,
\]

where the product is in increasing prime order. This is also the residue at
`s = 1` of `sum rho(q)/q^s`. The standard root-count theorem quoted, with a
power-saving error, in Ford--Qian, `/corpus/src/1910.02832/1910.02832.tex`,
lines 289--300, gives, for some `kappa > 0`,

\[
 \sum_{q\le y}\rho(q)=C_f y+O_f(y^{1-\kappa}),\qquad
 \sum_{q\le y}\frac{\rho(q)}q=C_f\log y+B_f+O_f(y^{-\kappa}). \tag{1}
\]

The second equation follows from the first by partial summation. For
positivity and the displayed Euler product, one can compare the root Dirichlet
series with the Dedekind zeta function of `Q(alpha)`, where `f(alpha)=0`:
away from finitely many primes, their local factors agree to first order in
`p^{-s}`, so their quotient is an absolutely convergent, positive product at
`s=1`. Alternatively, the prime-ideal Mertens formula in the same Ford--Qian
source makes the indicated prime product converge to a positive limit.
Also `rho(q) <<_{f,epsilon} q^epsilon`: for good primes Hensel's lemma gives
`rho(p^j)=rho(p)<=d`, while the finitely many bad prime-power counts are
uniformly bounded; see lines 228--236 of the same source.

For `q <= x`, counting complete residue classes gives
`N(x;q)=x rho(q)/q+O(rho(q))`. Hence, with positive values only on the left,

\[
 A(x):=\sum_{1\le n\le x,\ f(n)>0}\#\{q\mid f(n):q\le x\}
       =C_f x\log x+O_f(x).                                  \tag{2}
\]

Omitting finitely many negative, nonzero `f(n)` changes this by `O_f(1)`.

## 2. Exact existence-only reduction for every `d >= 3`

For positive integer `x` sufficiently large let

\[
 Y=\frac{f(x)}x,\qquad
 T(x)=\sum_{x<q\le Y}N(x;q),\qquad
 S(x)=\sum_{1\le n\le x,\ f(n)>0}\tau(f(n)).
\]

The inequalities in sums over `q` are interpreted literally, so `q` is an
integer and the upper bound is `floor(Y)`. Then the following is
**unconditional**:

\[
 \boxed{\ S(x)=2C_f x\log x+T(x)+O_f(x).\ }                  \tag{3}
\]

Proof. For each positive `m > x^2`, the involution `q -> m/q` partitions its
divisors into `q<=x`, their complements `q>=m/x`, and the unpaired middle
`x<q<m/x`; the small and large parts do not overlap. Thus

\[
 \tau(m)=2\#\{q\mid m:q\le x\}+
                 \#\{q\mid m:x<q<m/x\}.
\]

Let `M(x)` be the sum of the middle terms for `m=f(n)>x^2`. The contribution
from `0<f(n)<=x^2` is `o(x)`: there are `O(x^{2/d})` such `n`, and
`tau(m) <<_epsilon m^epsilon`; take `epsilon` sufficiently small. Hence
`S(x)=2 A(x)+M(x)+o(x)`.

For large `x`, `f(n)<=f(x)` for all `1<=n<=x`, so every term in `M` occurs in
`T`. For `q` counted by `T` but not `M`, put `r=f(n)/q`. Then `r<=x`,
`r | f(n)`, and `0<f(n)<=Yr`. Conversely these are precisely the relevant
complements if also `f(n)>xr`. In particular,

\[
 0\le T(x)-M(x)
 \le \sum_{r\le x}\#\{n\le x:r\mid f(n),\ 0<f(n)\le Yr\}.
\]

Since `f(n) >>_f n^d` eventually and `Y <<_f x^{d-1}`, the right side is at
most a constant times

\[
 \sum_{r\le x}\rho(r)\bigl(x^{1-1/d}r^{1/d-1}+1\bigr)=O_f(x),
\]

by (1) and partial summation. Insert (2) to obtain (3). The same conclusion
holds with `N` counting only positive `f(n)`: for the finite set of negative
values, no `q>x` divides them once `x` is large.

Since `T>=0`, (3) gives the exact equivalence

\[
 \exists c>0,\quad S(x)/(x\log x)\to c
 \quad\Longleftrightarrow\quad
 \lim_{x\to\infty}T(x)/(x\log x)\ \text{exists finitely}. \tag{4}
\]

If the limit on the right is `v`, then necessarily `v>=0` and `c=2C_f+v>0`.
Thus positivity requires no additional work once the middle limit exists.
This is an existence-only target: it does **not** assume `v=(d-2)C_f`.

Using (1), the local-density prediction for `T` is

\[
 x\sum_{x<q\le Y}\rho(q)/q=(d-2)C_f x\log x+O_f(x).
\]

Consequently, if

\[
 E(x)=\sum_{x<q\le Y}\left(N(x;q)-x\rho(q)/q\right),
\]

then the *exactly equivalent*, but not necessarily zero, target is convergence
of `E(x)/(x log x)`. Explicitly,

\[
 S(x)=dC_f x\log x+E(x)+O_f(x).                              \tag{5}
\]

Showing `E=o(x log x)` would prove the sharper, prescribed-constant version,
but for the task it would be sufficient merely to show that the normalized
signed error has *some* finite limit. No such convergence was derived.

For the checked Selmer cubic `f(n)=n^3-n-1`,
`floor(f(x)/x)=x^2-2` for every integer `x>=2`. Thus it is already necessary
and sufficient to settle convergence of

\[
 \frac{1}{x\log x}\sum_{x<q\le x^2-2}
       \#\{1\le n\le x:n^3-n-1\equiv0\pmod q\}.            \tag{6}
\]

Replacing the upper cutoff `x^2-2` in (6) by `x^2` changes its numerator by
at most `2x`, hence leaves the limit question unchanged. The Lean theorem
`Erdos975Cubic.cubic_fixed_band_exact` instantiates the complete finite
identity with this slightly simpler `(x,x^2]` band. The exact finite identities
underlying (3) were also enumerated independently for every integer cutoff
`3 <= x < 150` for the Selmer cubic, Selmer quartic, and `2n^3-3n+5`.

For degrees `d=1,2`, the hyperbola method closes. Indeed `sqrt(f(x)) << x`,
and the same residue counting and (1) give
`S(x)=d C_f x log x+O_f(x)`. For a primitive linear polynomial `an+b`,
`rho(q)=1` if `(q,a)=1` and is zero otherwise; its version of (1) follows
by inclusion--exclusion. To see the contribution from the moving lower
endpoint, if `q<=sqrt(f(x))` and `f` is increasing then its cutoff in `n` is
`O_f(1+q^{2/d})`, so the sum of its local expected contributions is
`O_f(sum_{q<=sqrt(f(x))} rho(q) q^{2/d-1})=O_f(x)`; the residue errors sum to
`O_f(sqrt(f(x)))=O_f(x)`. Square values contribute at most `x`. The Lean file
`Erdos975Linear.lean` independently formalizes the special case `f=X`.

### 2A. The simpler diagonal cutoff

There is an alternative reduction that keeps the cutoff local to each input.
For `d>=3`, write, after making harmless changes at finitely many early
inputs,

\[
 A_{\mathrm{diag}}(x)=\sum_{n\le x}\#\{q\mid f(n):q\le n\},\qquad
 L_f(n)=\#\{q\mid f(n):n<q<f(n)/n\}.
\]

The root mean gives the same known small-divisor term:

\[
 A_{\mathrm{diag}}(x)=C_f x\log x+O_f(x).                    \tag{D1}
\]

Indeed, after interchanging sums, the `q`th term differs from `N(x;q)` by
at most `rho(q)`, because there are at most `rho(q)` roots among `1<=n<q`;
apply (1) to `q<=x`. Since `f(n)>n^2` for all sufficiently large `n`,
complementation at the *moving* cutoff gives

\[
 \boxed{\ S(x)=2C_f x\log x+\sum_{n\le x}L_f(n)+O_f(x).\ } \tag{D2}
\]

It follows both that the requested positive limit exists if and only if
`sum_{n<=x} L_f(n)/(x log x)` has a finite limit, and that
`T(x)=sum_{n<=x}L_f(n)+O_f(x)`. These statements require no value for that
limit. For `f(n)=n^3-n-1` and `n>=2`,

\[
 L_f(n)=\#\{q\mid n^3-n-1:n<q\le n^2-2\}.                   \tag{D3}
\]

`Erdos975Cubic.cubic_diagonal_partition`,
`cubic_sum_diagonal_partition`, and `cubic_diagonal_middle_range` kernel-check
the finite cubic identities, including the early values; (D1)--(D2) use the
analytic root mean and are **not** Lean theorems.

### 2B. What divisor pairing forces at every subsequential limit

There is a useful scale-profile formulation that keeps the distinction between
**some limit** and a prescribed value visible. For `d>=3`, define a positive
finite measure

\[
 \mu_x=\frac1{x\log x}\sum_{\substack{1\le n\le x\\f(n)>0}}
       \sum_{q\mid f(n)}\delta_{\log q/\log x}.
\]

Erdős's upper bound `S(x)<<x log x` (also obtainable from Henriot with
`g=tau`) gives uniformly bounded total mass, and the supports lie in a fixed
compact set for large `x`. Thus every sequence `x_j -> infinity` has a
subsequence along which `mu_x` converges weakly. **Every** such limit `mu`:

* is supported on `[0,d]`, has no atoms at `0` or `d`, and is invariant under
  reflection `t -> d-t`;
* equals `C_f dt` on `(0,1)` and on `(d-1,d)`;
* has total mass `2 C_f + mu([1,d-1])`.

For the edge statement, (1) gives uniformly for `0<=u<=1`

\[
 \mu_x([0,u])=C_f u+O_f(1/\log x).
\]

For reflection, pair every divisor `q` with `f(n)/q`. For `n>=x^{1-eps}`,
`log f(n)/log x` differs from `d` by at most `d eps+o(1)`, so paired test
functions differ by at most their modulus of continuity at that distance,
times the bounded total mass. The discarded values `n<x^{1-eps}` have
`o(x)` total divisors by the elementary `tau(m)<<m^eta` bound with `eta`
small. Let `eps -> 0`.

Consequently the requested convergence is equivalent to all subsequential
profiles having the same **central mass**, not to convergence of the entire
profile and not to uniform density there. In particular, symmetry and the two
forced edge pieces leave `mu([1,d-1])` undetermined. The preceding elementary
arguments alone do not exclude atoms at the two boundary points, but the
additional sieve argument below does. The cubic band limit (6) is exactly this
undetermined mass.

### 2B.1. A uniform anti-concentration theorem for the divisor profiles

A further unconditional consequence of the available polynomial-sieve bound is
that **every** subsequential divisor profile above is atomless. In fact, for
`d>=2` and the irreducible `f` in the specification, there is a constant
`K_f` such that, for sufficiently small fixed `epsilon>0`,

\[
 \boxed{\quad
 \limsup_{x\to\infty}\ \sup_{u\in\mathbb R}
   \mu_x([u,u+2\epsilon])\le K_f\epsilon^{1/12}.\quad}        \tag{AC1}
\]

This is a proof using cited analytic results, not a Lean theorem. The key
point is that the multiplicative-function estimate must be **uniform in the
function**: merely having an upper bound for each fixed function is not
sufficient. The needed uniformity is explicitly present in Henriot,
`/corpus/src/1102.1643/1102.1643.tex`, Corollary `cor:Fmultbound`, lines
489--500. We use the corollary, rather than the abbreviated one-variable
formula in its introduction. The corollary allows fixed prime divisors:
its first product starts at primes greater than the degree. Its constants
are uniform over functions in a fixed class `M_1(A,B,eta)`, and its finite
bad-discriminant factor is uniformly bounded for all functions used below.

Here is the detailed argument, including the two exceptional sets.

1. Take `0<epsilon<1/256` and put
   `J=floor(log_64(1/(4 epsilon)))`. For `j=0,...,J-1`, let
   \[
      I_j=\bigl(x^{4\epsilon 64^j},\ x^{64\epsilon 64^j}\bigr].
   \]
   All these intervals are disjoint and lie between `x^(4 epsilon)` and
   `x^(1/4)`. Call a window occupied if it contains a prime dividing
   `|f(n)|`.

2. Let `A` be any subset of the `J` windows and define the multiplicative
   function
   \[
      G_A(m)=\tau(m)\mathbf1_{\text{no prime in }\cup_{j\in A}I_j
                                  \text{ divides }m}.
   \]
   At each prime, `G_A(p)=0` if it is forbidden and `2` otherwise. All
   these functions, even though they depend on `x`, `epsilon`, and `A`,
   belong to one fixed admissible Henriot class: for coprime `a,b`,
   `G_A(ab)=G_A(a)G_A(b)` and `G_A(a)<=tau(a)<=min(2^Omega(a),B a^eta)`.
   Combining the cited corollary with the prime-root Mertens formula from
   Ford--Qian, lines 278--287, gives
   \[
      \limsup_{x\to\infty}\frac1{x\log x}
         \sum_{n\le x}G_A(|f(n)|)
        \le K_f\,16^{-2|A|}.                                \tag{AC2}
   \]
   The constant is independent of `epsilon` and `A`; the threshold in `x`
   may depend on `epsilon`. Indeed the two Euler products in Henriot have
   logarithm `sum_{p<=X}rho(p)/p - 2 sum_{p in union I_j}rho(p)/p + O_f(1)`.
   Each window contributes `log 16+o(1)` to the second sum. Apply the
   theorem on dyadic intervals in `[sqrt(x),x]`; every selected window is
   below the dyadic parameter. The contribution `n<=sqrt(x)` is
   `o(x log x)` by the elementary divisor bound. For each fixed `epsilon`,
   `J` and its subsets are finite; the Mertens errors can therefore be made
   uniformly small, without putting `J` into the implied constant.

3. If fewer than `J/2` windows are occupied, at least `ceil(J/2)` specific
   windows are empty. A union bound, without any independence assumption,
   and (AC2) show that the `tau(|f(n)|)`-weighted mass of these inputs is at
   most
   \[
       K_f\,2^J16^{-J}\,x\log x+o(x\log x)
       =K_f\,8^{-J}\,x\log x+o(x\log x).                    \tag{AC3}
   \]
   The little-oh is for fixed `epsilon`.

4. Inputs for which some prime `p` in any window has `p^2|f(n)` have total
   `tau`-weight `o(x log x)`. For fixed `epsilon`, all these primes avoid the
   finitely many bad primes when `x` is large. Hensel's lemma gives
   `rho(p^2)<=d`; the total number of such inputs is
   `O_f(x^{1-4epsilon}+x^{1/4})`. Multiplying by
   `max_{n<=x}tau(|f(n)|)<<_{f,epsilon}x^epsilon` gives
   `O_{f,epsilon}(x^{1-3epsilon}+x^{1/4+epsilon})=o(x)`.

5. For every remaining input with at least `J/2` occupied windows, choose
   one prime from each occupied window. Their exponents in `f(n)` are one.
   Their logarithms form a superincreasing sequence with gap
   `2 epsilon log x`: the lower endpoint in window `j` exceeds the sum of
   all previous upper endpoints plus that gap. Explicitly,
   \[
       2+64\sum_{i<j}64^i<4\cdot64^j.
   \]
   Thus distinct subset-products of the selected primes have logarithms
   more than `2 epsilon log x` apart. Once all other prime exponents in a
   divisor are fixed, at most one selected subset can fall into an
   interval of that length. Hence at most `2^{-J/2}tau(|f(n)|)` divisors
   of this input lie there, *uniformly in the interval's location*.

Combining (AC3), the square exception, the last bound, and
`sum_{n<=x}tau(|f(n)|)<<_f x log x` yields the right side of (AC1), since
`2^{-J/2}<<epsilon^{1/12}` and `8^{-J}<<epsilon^{1/2}`. By weak convergence
and open neighborhoods, every subsequential profile is atomless, indeed it
satisfies the same type of interval bound. Thus the unknown central mass is
`mu((1,d-1))` as well as `mu([1,d-1])`.

This refinement gives a concrete but still unresolved *interior* route. For
`0<epsilon<(d-2)/2`, set
\[
 T_\epsilon(x)=\sum_{x^{1+\epsilon}<q\le x^{d-1-\epsilon}}N(x;q).
\]
Since `f(x)/x=x^{d-1+o(1)}`, (AC1) implies
\[
 0\le\limsup_{x\to\infty}\frac{T(x)-T_\epsilon(x)}{x\log x}
       \ll_f\epsilon^{1/12}.                                \tag{AC4}
\]
Consequently, existence of the normalized limit for `T_epsilon` along any
sequence `epsilon -> 0` would be sufficient for the original problem, with
no prescribed value. It has **not** been proved: each interior band still
requires the growing-frequency, large-modulus cancellation described in
Section 3. Conversely, atomlessness alone does not give that limit. The
strong non-polynomial model in Section 5C also satisfies (AC1), by applying
the same proof to its stripped linear base; its normalized total oscillates.

`Erdos975Spread.lean` kernel-checks the geometric gap, the separation of
subset sums, and the bound that at most a `2^{-k}` fraction of the represented
base/subset pairs can lie in an interval of the stated width. The finite
factorization into such pairs is the elementary divisor bijection explained
above. `erdos975_spread_checks.py` tests 2,000 exact superincreasing
configurations, more than 10,000 exact multiplicative windows, and the
empty-window union inclusion. Neither the polynomial-sieve theorem nor the
asymptotic conclusions (AC1)--(AC4) are formalized in Lean.

### 2C. A completely explicit cubic norm/lattice target

This is a more concrete number-field route, specialized to the admissible
cubic `f(X)=X^3-X-1`. Let `alpha` be its real root and let
`K=Q(alpha)`. Its polynomial discriminant is `-23`, a Lean-checked identity.
Because this discriminant is squarefree, `O_K=Z[alpha]` and the field
discriminant is `-23`. The signature is `(1,1)`. Minkowski's class bound is

\[
 (4/\pi)\frac{3!}{3^3}\sqrt{23}=\frac{8\sqrt{23}}{9\pi}<2,
\]

so every ideal class contains an ideal of norm `1`, hence the class number is
one. Also the full unit group is `+/- alpha^Z`. A reproducible exact
certificate for this last claim is `erdos975_unit_certificate.py`; here is the
argument rather than reliance on a computer algebra guess. Clearly
`alpha*(alpha^2-1)=1`. If a unit has positive real embedding `t`, multiplying
by a power of `alpha` puts it into `[1,alpha)`. Write that unit as
`a+b alpha+c alpha^2`, and its complex embedding as `s+i v_u`; write the
complex root of the polynomial as `-alpha/2+i v`. Exact rational root
isolation gives

\[
 1.324717<\alpha<1.324718,\qquad v>0.562.
\]

Its norm is `+/-1`, hence `|s+i v_u|<=1`. With `h=v_u/v`, the embedding
equations give

\[
 b=h+c\alpha,\qquad
 c=\frac{t-s-3\alpha h/2}{2\alpha^2+1/\alpha},\qquad
 a=t-b\alpha-c\alpha^2.
\]

These imply `|c|<2`, `|b|<4`, `|a|<9`. Checking the finitely many integer
triples in that box with norm `+/-1`, using exact rational interval
arithmetic, leaves only `1` and `alpha` in `[1,alpha]`. Thus there is no
unit strictly between `1` and `alpha`, and every unit is `+/-alpha^k`.
The certificate carries out the finite check and verifies all rational
inequalities; PARI independently gives the same class number and unit.

For integers `a,b,c` let

\[
 \begin{aligned}
 Q(a,b,c)={}&a^3+2a^2c-ab^2-3abc+ac^2+b^3-bc^2+c^3,\\
 K_1={}&(a+c)^2-b(b+c),\quad K_2=c^2-ab,\quad
 K_3=b^2-c(a+c),\\
 L={}&(K_3,a^2+ac-bc,K_2).
 \end{aligned}
\]

`Q` is the field norm of `beta=a+b alpha+c alpha^2`. If `Q=q>0`, normalize
its unit orbit by

\[
 q^{1/3}\le a+b\alpha+c\alpha^2<\alpha q^{1/3}.              \tag{9}
\]

Every nonzero ideal has a **unique** generator satisfying (9), since the unit
group is `+/-alpha^Z`. A cyclic-index ideal corresponds bijectively to a
root `r mod q`: it is the kernel of evaluation `alpha -> r` in `Z/qZ`,
namely `(q,alpha-r)`. These are exactly the ideals counted by `rho(q)`;
see also Welsh, `/corpus/src/2008.00538/root_parameterization.tex`,
Theorem `correspondence`.

For this particular PID, `(beta)` has cyclic quotient **if and only if**
`gcd(K_1,K_2,K_3)=1`. Indeed, the two nonconstant rows of the multiplication
matrix of `beta` are

\[
 \begin{pmatrix}b&a+c&b+c\\c&b&a+c\end{pmatrix},
\]

and the `K_i` are their signed maximal minors. Their gcd is one exactly when
these rows map `Z^3` onto `Z^2`, equivalently `(beta)` contains an element
`alpha-r`. This in turn is equivalent to `(beta)=(q,alpha-r)`: the inclusion
`(q,alpha-r) subseteq (beta)` holds because `q=Norm(beta)` belongs to
`(beta)`. Moreover `q` divides `Norm(alpha-r)=-f(r)`, so the evaluation
kernel `(q,alpha-r)` has index `q`, the same as `(beta)`. In the other direction, an ideal
`(q,alpha-r)` projects onto all nonconstant coefficient pairs by using
`alpha-r` and `alpha^2-r^2`. This proves the gcd criterion.

When the gcd is one, choose **any** Bézout vector `z=(z_1,z_2,z_3)` with
`z.K=1`, and define

\[
 r_0=z.L,\qquad r(a,b,c)\equiv r_0\pmod q,\quad 0\le r(a,b,c)<q.
\]

This root is independent of the Bézout choice. More concretely, the product
of `beta` with the element whose coordinates are

\[
 (-z_2(a+c)+z_3b,\quad z_1(a+c)-z_3c,\quad -z_1b+z_2c)
\]

is `alpha-r_0`, so `q | r_0^3-r_0-1`. Any two such roots agree modulo `q`
because `(beta) intersect Z=q Z`. The finite polynomial identities,
including norm multiplicativity, both directions of the Bézout criterion,
the explicit root and independence of its residue, are kernel checked in `Erdos975Norm.lean`.

Therefore the normalized band in (6) is **exactly** the following lattice
count divided by `x log x`:

\[
 \#\left\{(a,b,c)\in\mathbb Z^3:\ 
 \begin{gathered}
 x<Q(a,b,c)\le x^2-2,\quad (9),\quad \gcd(K_1,K_2,K_3)=1,\\
 1\le r(a,b,c)\le x
 \end{gathered}\right\}.                                    \tag{10}
\]

The normalization makes all three embeddings of `beta` of size
`asymp q^{1/3}`, so `|a|,|b|,|c| << q^{1/3} << x^{2/3}`. One can also
count pairs of triples `beta, gamma=(u,v,w)` satisfying the two **bilinear**
equations

\[
 bu+(a+c)v+(b+c)w=1,\qquad cu+bv+(a+c)w=0,
\]

along with `1<=-(au+cv+bw)<=x`, the norm band, and (9). For `q>x` there is
at most one such `gamma` for each normalized `beta`. This formulates the
missing convergence as a highly explicit shrinking-target problem for
integer points on two bilinear quadrics, even in a class-number-one field.
The ideal parametrization and its class-number simplification do not
provide the required count; the root condition in (10) is the unresolved
large-modulus distribution. `erdos975_ideal_checks.py` verifies the complete
bijection against direct roots for all `2<=q<=500` with exact arithmetic.

For this cubic, one can also make the **known small-divisor constant**
explicit, without assuming a divisor asymptotic. Let `P_j` be the primes
`p != 23` for which the cubic has `j=0,1,3` roots modulo `p`. Comparison of
the root-count Euler factors with `zeta_K` and the class number formula give

\[
 C_f=\frac{2\pi\log\alpha}{\sqrt{23}}
 \left(1-\frac2{23^2}+\frac1{23^3}\right)
 \prod_{p\in P_0}(1-p^{-3})
 \prod_{p\in P_1}(1-p^{-2})
 \prod_{p\in P_3}(1-3p^{-2}+2p^{-3})>0.                  \tag{11}
\]

For `p=23`, `f(X)=(X-10)^2(X-3) mod 23`; the double root does not lift to
`23^2`, while the simple root lifts uniquely, hence `rho(23)=2` and
`rho(23^j)=1` for `j>=2`. The residue of `zeta_K` is
`2 pi log(alpha)/sqrt(23)` because the class number is one, the unit group
is `+/-alpha^Z`, and the signature is `(1,1)`. `erdos975_cubic_euler.gp`
checks the product numerically and suggests `0.28495134 < C_f < 0.28495178`.
The *Euler-product tail* is rigorously bounded, but the displayed floating-point
rounding is only a numerical check, so this is not a fully certified numerical
interval. This number is the small-divisor constant, not a proof of any
conjectured cubic divisor-sum constant.

## 3. What a root-distribution method actually needs

For `1+eta < v < d-1`, the usual sum of *absolute* residue errors is not just
unproved: it cannot be `o(x log x)` in the large-modulus range. Indeed
`rho(q)<<_epsilon q^epsilon` implies uniformly for `q>=x^{1+eta}` that
`lambda_q=x rho(q)/q <= 1/2` for sufficiently large `x`. Since `N(x;q)` is an
integer, `|N(x;q)-lambda_q|>=lambda_q`. Hence by (1),

\[
 \sum_{x^{1+\eta}<q\le x^v}
   \left|N(x;q)-\frac{x\rho(q)}q\right|
 \ge C_f(v-1-\eta)x\log x+O_f(x).                            \tag{7}
\]

The missing estimate is a **signed aggregate** or an equivalent structural
statement, not an impossible small sum of individual absolute errors. There
is an exact Fourier formulation for that aggregate. For integer `x<q`, put

\[
 R_f(h;q)=\sum_{\substack{r\bmod q\\ f(r)\equiv0\;(q)}}e^{2\pi ihr/q},\qquad
 D_x(h;q)=\sum_{n=1}^{x}e^{2\pi ihn/q}.
\]

Orthogonality gives the identity, not a heuristic,

\[
 N(x;q)-x\rho(q)/q=\frac1q\sum_{h=1}^{q-1}
                         R_f(h;q)D_x(-h;q).                    \tag{8}
\]

Thus proving convergence of the normalized sum of the right side over
`x<q<=f(x)/x` is another exact existence-only target. In a block `q~Q`,
a standard Fourier approximation of the interval of width `x/Q` needs
frequencies growing roughly as `Q/x` (up to `x` for the cubic's largest
moduli), with a `q`-dependent weight. Estimates only for each *fixed* frequency do not provide this.

Kowalski--Soundararajan, `/corpus/src/2003.12965/2003.12965.tex`,
Theorem 1, shows directly that CRT-created root sets are typically
macroscopically equidistributed, with average discrepancy bounded by a
negative power of `log Q` for the present cubic (Chebotarev supplies
positive density of primes with three roots). In the block `q~Q` here, the
normalized target interval has width `x/Q`; for `Q>=x^{1+eta}`, that width
is at most `x^{-eta}`. Even an inverse-logarithmic error for an aggregated
fixed interval is much larger than the expected strip count `asymp x` (the
theorem also averages discrepancy without the exact weights needed here).
The theorem therefore confirms macroscopic CRT mixing but does not supply the
shrinking-target convergence.

Hooley's classical equidistribution of normalized roots `r/q` is stated in
`/corpus/src/2003.13100/2003.13100.tex`, lines 11--32. It concerns fixed
intervals in `[0,1]`. In a dyadic range `q ~ Q >> x`, our interval has width
`x/Q -> 0` and expected count of order `x`; an `o(Q)` discrepancy from
macroscopic equidistribution can dwarf that. The parametrization and
multidimensional spacing results of Welsh,
`/corpus/src/2008.00538/root_parameterization.tex`, give useful structural
input but not the shrinking-strip signed asymptotic or existence in (6).
There is also a concrete large-sieve theorem in Welsh,
`/corpus/src/1809.05211/draft3.tex`, for the *different* cubic `X^3-2`.
Its dual form with the second frequency restricted to `1` and coefficients
twisted by `e(-r^2/q)` gives, for `H<=Q`,

\[
 \sum_{1\le h\le H}\left|
   \sum_{Q<q\le2Q}\sum_{r^3\equiv2\;(q)} e(hr/q)
 \right|^2\ll Q^3.
\]

But the trivial bound using `sum_{q~Q}rho(q)<<Q` is `O(H Q^2)`, which is
stronger when `H=o(Q)`. The frequencies relevant to our shrinking strip are
roughly `H=Q/x=o(Q)`. Thus even this particular two-dimensional cubic
large sieve gives no nontrivial estimate in the projected regime needed here;
it is not a theorem about `X^3-X-1` in any case.
Ford--Qian's `H_f` theorem counts whether *at least one* divisor is in an
interval and is restricted to lower endpoints `y<=x^{1-delta}`; it does not
count multiplicities in (6). The multivariable divisor theorems in Blomer,
`/corpus/src/1609.06588/1609.06588.tex`, average over `d-1` variables and do
not give a fixed one-dimensional slice.

As an additional logical test, coarse root statistics really do not force the
missing limit. There exists an artificial system with exactly one root
`r_q in {1,...,q}` for each modulus, `q<=r_q^3`, and `r_q/q` equidistributed,
for which

\[
 \frac1{x\log x}\sum_{x<q\le x^2-2}\mathbf1_{r_q\le x}
 =2+\tfrac12\sin\sqrt{\log x}+o(1).
\]

Construction: choose the baseline `r_q` independently and uniformly from
`ceil(q^{1/3}),...,q`. For every `q=k^2+j`, where
`1<=j<=floor((1+0.5 sin sqrt(log k)) log k)`, replace `r_q` by `k`. The
modified moduli have density zero, so equidistribution survives. The baseline
count has mean `x log x+O(x^{2/3})` and, by Chernoff bounds and
Borel--Cantelli, equals its mean plus `o(x log x)` almost surely. The new
moduli contribute `(1+0.5 sin sqrt(log x))x log x+o(x log x)`: this is
partial summation of the displayed bound on `j`. Baseline hits among them
have expectation `O(sqrt(x) log x)` and are `o(x log x)` almost surely, by
an exponential Markov bound and Borel--Cantelli. Finally `r_q>=q^{1/3}` also
holds for the inserted roots. This is a **model**, not a polynomial: it does
not satisfy the polynomial's CRT compatibility. It shows why root mean,
macroscopic equidistribution, and the elementary growth constraint alone do
not force existence; any successful proof must use more arithmetic structure.

### 3A. Selmer cubic reciprocity: a determinant-minus-one strip

The special identity `f(n)+1=n(n-1)(n+1)` gives another exact route, but it
also exposes a second shrinking-target obstruction. For `n>=2`, let
`q` be a middle divisor of `f(n)=n^3-n-1`, and put `k=f(n)/q`. Both
`q,k>n`. Euclidean division gives unique integers

\[
 q=an+r,\quad k=bn+s,\qquad a,b\ge1,\quad 0\le r,s<n.
\]

In fact `r,s>=1`, since `f(n)=-1 mod n`. Also `rs+1=nt` for a unique
integer `t` with `1<=t<n`. Thus

\[
 \det\!\begin{pmatrix}r&t\\ n&s\end{pmatrix}=rs-nt=-1.
\]

Expanding the product gives the second exact equation

\[
 n(n-ab)=as+br+t+1.                                           \tag{F1}
\]

Conversely, every integer tuple with `n>=2`, `a,b>=1`, `1<=r,s,t<n`,
`rs+1=nt`, and (F1) produces an ordered middle factor pair
`q=an+r`, `k=bn+s` with `qk=n^3-n-1`. Therefore

\[
 L_f(n)=\#\left\{(a,b,r,s,t):
 \begin{gathered}a,b\ge1,\ 1\le r,s,t<n,\\
 rs+1=nt,\quad n(n-ab)=as+br+t+1\end{gathered}\right\}.    \tag{F2}
\]

In particular `h=n-ab` obeys `1<=h<=a+b`, so `ab<n<=ab+a+b`.
`Erdos975Farey.lean` kernel-checks the key polynomial identity, its
factor-equivalence under `rs+1=nt`, the bound on `t`, and this quotient-cell
bound. `erdos975_checks.py` independently verifies the bijection in both
directions for every `n<70` and checks the forward identities for all
middle divisors at `n<500`.

This does not solve the count. If `u=r/n`, `v=s/n`, then for each
`a,b,h=n-ab` the determinant and factor equations force

\[
 av+bu+uv=h-\frac1n-\frac1{n^2}.                             \tag{F3}
\]

Among the modular inverse points `rs=-1 mod n`, the values of the left
side relative to (F3) are spaced in multiples of `1/n`: a strip of width
`1/(3n)` around the curve selects exactly the desired points. Its area is
`O(1/n)` (since `b+v>=1`), so a uniform-area heuristic predicts at most
`O(1)` points per cell. Standard per-modulus Kloosterman estimates for
rectangles have an error of order about `n^{1/2+epsilon}`; even before
approximating this curved strip, that error is much larger than the desired
cell count. An argument would have to exploit cancellation **across** the
moduli and quotient cells, or additional special structure in (F1). The
unimodular reformulation is exact, not an asymptotic or a solution.

## 4. Dilation and Tauberian tests

### 4A. An exact Hurwitz-zeta decomposition

For `d>=2`, irreducibility implies `f(n)!=0` for every integer `n`. Define
for real `s>1`

\[
 D_f(s)=\sum_{n\ge1}\frac{\tau(|f(n)|)}{n^s},\qquad
 R_f(s)=\sum_{q\ge1}\frac{\rho(q)}{q^s}.
\]

Absolute convergence follows from `tau(m)<<_epsilon m^epsilon`. Interchanging
sums over divisors and writing each solution as `n=r+kq`, `1<=r<=q`, gives

\[
 D_f(s)=\sum_{q\ge1}q^{-s}
   \sum_{\substack{1\le r\le q\\f(r)\equiv0\;(q)}}\zeta(s,r/q), \tag{H1}
\]

where `zeta(s,a)` is the Hurwitz zeta function. For real
`s=1+delta`, `0<delta<1`, uniformly for `0<a<=1`,

\[
 \zeta(1+\delta,a)=a^{-1-\delta}+\delta^{-1}+O(1).          \tag{H2}
\]

For (H2), separate the `k=0` term; the remaining sum differs from
`zeta(1+delta)` by `O(1)` uniformly, and the ordinary zeta function differs
from `delta^{-1}` by `O(1)`. Substitution into (H1) yields the **exact
asymptotic decomposition**

\[
 D_f(1+\delta)=\delta^{-1}R_f(1+\delta)+B_f(1+\delta)
                  +O(R_f(1+\delta)),                         \tag{H3}
\]
\[
 B_f(s)=\sum_{n\ge1}n^{-s}\#\{q\mid f(n):q\ge n\}.
\]

The first term is `C_f/delta^2+O_f(1/delta)` by the root mean. The second
is not a negligible regular part: the singular contribution `a^{-s}` in
(H2) singles out precisely roots `r/q` near zero. For `d>=3`, (D1) and
complementation give

\[
 B_f(1+\delta)=\frac{C_f}{\delta^2}
       +\sum_{n\ge1}\frac{L_f(n)}{n^{1+\delta}}+O_f(\delta^{-1}),
\]

and hence

\[
 \boxed{\ D_f(1+\delta)=\frac{2C_f}{\delta^2}+
       \sum_{n\ge1}\frac{L_f(n)}{n^{1+\delta}}
       +O_f(\delta^{-1}).\ }                                \tag{H4}
\]

For the displayed pairing, `q=n` occurs only finitely often because
`n | f(n)` if and only if `n | f(0)`, and `f(0)!=0`. The Dirichlet series of
the diagonal-small component is `C_f/delta^2+O_f(1/delta)` by partial
summation of (D1). Thus the known local pole does not even determine a
real-axis double-pole coefficient for `D_f`: the unknown contribution is
exactly the same diagonal middle range. Moreover, even establishing a
radial coefficient for it would not by itself prove the ordinary limit, as
the following counterexample shows. These zeta deductions are mathematical,
not Lean-checked analytic theorems.

### 4B. Fixed dilations and radial poles do not suffice

Henriot's short-interval upper bound also yields, uniformly for
`0<=h<=x`,

\[
 0\le S(x+h)-S(x)\ll_f (h+\sqrt{x})\log x.
\]

For `h>=sqrt(x)` this is the bound with `g=tau`; for smaller `h`, enlarge
the interval to length `sqrt(x)`. Consequently `S(x)/(x log x)` is
asymptotically Lipschitz in logarithmic scale. This is still not a Cauchy
property across arbitrarily many scales, as the following example shows.

Set `a_1=0` and, for `n>=2`,

\[
 a_n=\log n\bigl(1+\tfrac12\sin\sqrt{\log n}\bigr),\quad
 U(x)=\sum_{n\le x}a_n,\quad W(x)=\sum_{n\le x}a_n/n.
\]

The coefficients are nonnegative and `a_n<=1.5 log n`. Elementary
sum--integral comparison and integration by parts give

\[
 \frac{U(x)}{x\log x}=1+\tfrac12\sin\sqrt{\log x}
   +O((\log x)^{-1/2}),\qquad
 W(x)=\tfrac12(\log x)^2+O((\log x)^{3/2}).
\]

For the second formula substitute `u=log t` and then `v=sqrt(u)`; the
oscillatory integral is `integral v^3 sin(v) dv = O(v^3)`. Thus the ordinary
normalized mean does not converge, although it has the logarithmic average
`2 W(x)/(log x)^2 -> 1`. Partial summation also yields the exact radial
Tauberian test

\[
 \sum_{n\ge2}\frac{a_n}{n^{1+\delta}}
 =\delta^{-2}+O(\delta^{-3/2})\quad(\delta\downarrow0).
\]

Moreover `U(lambda x)/(lambda U(x))->1` for **every fixed** `lambda>0`, and
the coefficients even satisfy uniform short-interval upper bounds. Thus
positivity, order of magnitude, all fixed multiplicative dilations, the
logarithmic mean, and a real-axis double pole together do not imply the
ordinary limit. A complex boundary Tauberian theorem would require additional
hypotheses not supplied by the real-axis pole.

Smith--Andrade, `/corpus/src/1903.01566/1903.01566.tex`, Theorem `t3`
(lines 276--291), does state a conditional Tauberian result, but its
coefficients are the **additive correlations** `d_k(n+h)d_l(n)` for fixed
`h`, not `tau(f(n))` on a sparse polynomial sequence. It also assumes a
continuous limiting boundary function of truncated Dirichlet series at
every `1+it`, `t!=0`. We have not established an analogue of that complex
boundary hypothesis for the present polynomial series. Its fixed-cutoff
continuations and the radial relation (H4) alone do not supply the required
uniform boundary control, and the radial counterexample above is a direct
test against silently replacing that hypothesis by a real-axis pole.

A stronger (but unproved here for polynomial divisor sums) route is possible:
if `A(x)=U(x)/(x log x)` is bounded, if `A(x^t)-A(x)->0` for every fixed
`t in (0,1]`, and if `2W(x)/(log x)^2 -> b`, then `A(x)->b`. Indeed,
partial summation and `L=log x` give

\[
 \frac{2W(x)}{L^2}=\frac{2A(x)}L+
    2\int_0^1 t A(x^t)\,dt,
\]

and dominated convergence makes the integral differ from `A(x)/2` by `o(1)`.
The fixed-dilation counterexample above does not have this much stronger
power-scale invariance. Neither the required log mean nor power-scale
invariance is established for `tau(f(n))`; assuming either is not a proof.

## 5. Why typical multiplicative behavior is not enough

Henriot's Nair--Tenenbaum upper bound for sums of a nonnegative multiplicative
function on irreducible polynomial values is stated in
`/corpus/src/1102.1643/1102.1643.tex`, lines 490--500 (the multiplicative
corollary of the main theorem). Apply it to `g(m)=sqrt(tau(m))`, for which
`g(p)=sqrt(2)` and `g` satisfies the stated local and subpolynomial growth
hypotheses. Its prime products are bounded by a constant times
`exp((sqrt(2)-1) sum_{p<=x} rho(p)/p)`: the omitted small/bad primes and all
quadratic local errors contribute only a fixed factor. Together with the
root-prime Mertens formula from Ford--Qian it gives, after dyadic summation,

\[
 \sum_{n\le x, f(n)>0}\sqrt{\tau(f(n))}
 \ll_f x(\log x)^{\sqrt2-1}.
\]

For a uniformly sampled `n<=x`, write `Z_x=tau(f(n))/log x` (zero for
nonpositive `f(n)`). Then

\[
 \mathbb E\sqrt{Z_x}\ll_f (\log x)^{\sqrt2-3/2}\to0,
\]

so `Z_x -> 0` in probability. Yet for `d>=3`, (3) gives
`liminf E Z_x>=2C_f>0`. Hence the family is **not uniformly integrable**;
indeed for every fixed `K`, the contribution to its mean from `Z_x<=K` tends
to zero. More explicitly, take `alpha=3/2-sqrt(2)>0` and
\[
  B_x=\{n\le x:\tau(|f(n)|)>(\log x)^{1-\alpha}\}.
\]
Markov's inequality and the displayed fractional moment give
`#B_x << x (log x)^(-alpha/2)`, while the total divisor weight on its
complement is at most `x(log x)^(1-alpha)=o(x log x)`. Thus, unconditionally,
**all** of the main-order divisor weight lies on a density-zero set. A
positive-density statement about smooth polynomial values, without weighted
tail control, cannot by itself determine the mean. For example, the
Dartyge--Martin--Tenenbaum result quoted in
`/corpus/src/1710.01970/1710.01970.tex`, lines 185--196, is an unweighted
positive-proportion result at a much larger smoothness threshold; it does
not supply the missing divisor-weighted asymptotic. The conditional smooth
asymptotic in `/corpus/src/math_9909180` is likewise not an unconditional
result at the relevant threshold.

Normal-order or bounded-multiplicative-function results therefore cannot
recover the required mean without a separate tail estimate. The same argument
works in degrees one and two, replacing `2C_f` by `d C_f`.

### 5A. A single counterexample matching all moment upper bounds

The simple oscillating sequence in section 4 need not model the actual
fractional-moment sparsity. The following stronger construction does. Put

\[
 \gamma=2\log 2-1>0,\quad
 w(t)=1+\tfrac12\sin\sqrt{\log t},\quad
 H(t)=\int_{t_0}^{t}w(u)(\log u)^{-\gamma}\,du,
\]

where `t_0` is an integer large enough that `0<H'(t)<1`. For integers `n>t_0` define

\[
 e_n=\lfloor H(n)\rfloor-\lfloor H(n-1)\rfloor\in\{0,1\},\qquad
 b_n=1+\lfloor(\log n)^{1+\gamma}\rfloor e_n,
\]

and set the finitely many earlier `b_n=1`. The sequence is positive,
integer-valued, and `b_n<<1+(log n)^{1+gamma}`. Its count of spikes is
`sum_{n<=x}e_n=H(x)+O(1)<<x/(log x)^gamma`. Discrete partial summation gives

\[
 \sum_{n\le x}b_n=\int_{t_0}^x\log t\,w(t)\,dt+O\!\left(
 x+\frac{x}{(\log x)^\gamma}+(\log x)^{1+\gamma}\right),
\]

and therefore

\[
 \frac{\sum_{n\le x}b_n}{x\log x}
 =1+\tfrac12\sin\sqrt{\log x}+O((\log x)^{-1/2}).
\]

By the same partial-summation calculation as in section 4, this sequence
has the logarithmic mean `2 W(x)/(log x)^2 -> 1`, a radial Dirichlet series
`sum b_n/n^{1+delta}=delta^{-2}+O(delta^{-3/2})`, and the ratio
`U(lambda x)/(lambda U(x))->1` for every fixed `lambda>0`. It also obeys the
same short-interval upper bounds `sum_{x<n<=x+h}b_n<<h log x` whenever
`x^eta<=h<=x`, for any fixed `eta>0`.

More importantly, for **every fixed real theta>0** it satisfies

\[
 \sum_{n\le x}b_n^\theta
 \ll_\theta x(\log x)^{2^\theta-1}.                           \tag{12}
\]

Indeed the left side is at most a constant times
`x + (log x)^{theta(1+gamma)} sum e_n`, and

\[
 \theta(1+\gamma)-\gamma=1+2\log2\,(\theta-1)
 \le 2^\theta-1
\]

by tangency of the exponential at `theta=1` (the inequality is also
Lean-checked as `Erdos975Norm.moment_exponent_tangent`). The same bound (12)
for the actual `tau(f(n))` follows from Henriot with `g(m)=tau(m)^theta`.
Thus positivity, integrality, all these moment **upper** bounds, the
short-interval bound, logarithmic averaging, the radial pole, and every
fixed multiplicative dilation still do not force the desired ordinary
limit. The constructed `b_n` are not polynomial divisor values, so this is
an obstruction to those inputs *alone*, not a disproof of Erdős 975.

### 5B. A stronger model with exact cubic-size divisor pairing

There is an especially concrete logical obstruction: actual divisor values of
integers of cubic size can have *all* the known small-divisor asymptotics,
with the same `O(x)` aggregate error, and still have no normalized mean.
This does not disprove the conjecture: the sequence below is not polynomial
and fails the individual polynomial congruence bounds, as shown at the end.

Choose two distinct primes `p_n,q_n` in `(n,2n)` for every sufficiently
large `n`; their existence follows from the prime number theorem. Let

\[
 w(t)=\frac12+\frac14\sin\sqrt{\log t}\in[1/4,3/4].
\]

Choose `e_n in {0,1}` deterministically so that the weighted discrepancy

\[
 \sum_{n\le x} e_n\tau(n)-\sum_{n\le x}w(n)\tau(n)
 =O\bigl(\max_{n\le x}\tau(n)\bigr).                          \tag{M1}
\]

One greedy rule proves this: at step `n`, set `e_n=1` exactly when the
previous selected weight is below the current target
`sum_{j<=n}w(j)tau(j)`. Induction keeps the selected weight at least the
target and the overshoot no larger than the maximum summand. Now define

\[
 m_n=\begin{cases}np_n^2,&e_n=0,\\np_nq_n,&e_n=1.\end{cases}
\]

Then `n^3<m_n<4n^3` and, since both primes exceed `n`,

\[
 \tau(m_n)=(3+e_n)\tau(n),\quad
 \#\{d\mid m_n:d\le n\}=\tau(n),\quad
 \#\{d\mid m_n:n<d<m_n/n\}=(1+e_n)\tau(n).                 \tag{M2}
\]

The three identities are pointwise: the middle divisors are `p_n d` and,
when `e_n=1`, `q_n d`, with `d|n`. The Dirichlet divisor formula, (M1),
`max_{n<=x}tau(n)<<x^{1/2}`, and partial summation give

\[
 \frac1{x\log x}\sum_{n\le x}\tau(m_n)
 =3+w(x)+O((\log x)^{-1/2})
 =\frac72+\frac14\sin\sqrt{\log x}+O((\log x)^{-1/2}).      \tag{M3}
\]

Thus the normalized mean does not exist, although the diagonal small-divisor
sum is exactly `sum_{n<=x}tau(n)=x log x+O(x)`. In fact the **fixed**
small-divisor estimate has the same precision uniformly throughout the edge.
For any `1<=y<=x`, put

\[
 A_m(x,y)=\sum_{n\le x}\#\{d\mid m_n:d\le y\}.
\]

The divisors `d|n` contribute `sum_{d<=y}floor(x/d)`. Any other divisor
is one of at most three large-prime factors times a divisor `d|n`; if it is
at most `y`, then `nd<y`. Hence their total number is at most a constant times
`sum_{d<=sqrt(y)}floor(y/d^2)<<y`, so

\[
 A_m(x,y)=x\log y+\gamma_{\!E}x+O(x/y+y),\qquad 1\le y\le x. \tag{M4}
\]

In particular the `x^u` small-divisor edge has mass `u x log x+O(x)`
uniformly for `0<=u<=1`, exactly as for the root mean `rho(q)=1`; the
complementary edge follows by divisor pairing. The bounded profiles have
symmetric subsequential limits with these two forced edges, but their central
masses oscillate between `1+liminf w=5/4` and `1+limsup w=7/4` by (M2)--(M3).

This model also matches the other tests. Since
`3tau(n)<=tau(m_n)<=4tau(n)`, for every fixed `theta>0`

\[
 \sum_{n\le x}\tau(m_n)^\theta
 \ll_\theta x(\log x)^{2^\theta-1};
\]

the same elementary hyperbola estimate gives the short-interval bound
`sum_{x<n<=x+h}tau(m_n)<< (h+sqrt(x))log x`. By (M3) it has every fixed
dilation ratio, logarithmic mean `7/2`, and
`sum tau(m_n)n^{-1-delta}=(7/2)delta^{-2}+O(delta^{-3/2})`.
So even actual divisor-pair symmetry, cubic size, the uniform `O(x)`
small-divisor edge, all moment upper bounds, and these Tauberian properties do
not by themselves force the middle limit.

The model can even be made coprime to its index, as is the Selmer cubic.
Choose `p_n,q_n` in `(n+1,2n)`, greedily round with weights `tau(n+1)`,
and replace the factor `n` above by `n+1`. Then `gcd(n,m_n)=1` and, writing
`r=n+1`,

\[
 \tau(m_n)=(3+e_n)\tau(r),\qquad
 \#\{d\mid m_n:d\le n\}=\tau(r)-1,\qquad
 \#\{d\mid m_n:n<d<m_n/n\}=(1+e_n)\tau(r)+2.
\]

The same small-edge estimate and oscillating mean follow: replace the count
`d|n` by `d|n+1`, and bound the large-prime terms using `r d<y` exactly as
before. The shifted coprimality and all three identities are also checked in
`Erdos975Model.lean`.

For every **fixed** modulus `q`, once `n>=max(q,n_0)` the unshifted model has
`q|m_n` if and only if `q|n`; the shifted model has `q|m_n` if and only if
`q|n+1`. Thus all fixed-modulus divisibility densities, including simultaneous
conditions on any fixed coprime moduli, agree with a CRT-compatible root
function `rho(q)=1`. This is nevertheless only fixed-modulus information.

The missing polynomial arithmetic is visible quantitatively. Each `n` in
`[X,2X]` has a prime `p_n` in `(X,4X)` dividing `m_n`; the prime number
theorem and the pigeonhole principle give a prime `p` dividing at least
`c log X` of these `m_n`, all with `n<p`. For a cubic polynomial, by contrast,
there are at most three roots `n mod p` for all but finitely many `p`, hence
at most three such `n<p`. More directly, `p_n|m_n` but
`p_n` does not divide `m_{n+p_n}`: both large primes at index `n+p_n` exceed
`p_n`, while `p_n` does not divide the index. Thus divisibility by `p_n` is
not even periodic in the index. This model fails the uniform individual
congruence bound and the periodic CRT structure of polynomial values. The gap
is exactly the additional arithmetic that the genuine problem needs.

### 5C. A model with an actual cubic leading coefficient and eventual CRT rules

The preceding model can be strengthened substantially. It is possible to
have a *fixed cubic leading coefficient*, coprimality with three consecutive
integers, a uniform `O(x)` small-divisor edge, and eventual periodicity for
every fixed modulus, while the ordinary normalized divisor mean still fails.
This is a mathematical construction, **not** a polynomial and not a
counterexample to the conjecture.

Set

\[
 r_n=\frac{6n+1}{5^{v_5(6n+1)}7^{v_7(6n+1)}},\quad
 C=\prod_{p\mid210}(1-p^{-1})=\frac8{35},\quad
 w(n)=\frac{1+\sin\sqrt{\log n}}2.
\]

Then `r_n` is coprime to `210` and to `n(n-1)(n+1)`, and for every `d`
we have the **exact** CRT rule

\[
 d\mid r_n\quad\Longleftrightarrow\quad
 (d,210)=1\ \text{ and }\ d\mid6n+1.                         \tag{G1}
\]

Consequently, uniformly in `d` and `z`, the number of `n<=z` with `d|r_n`
is `z/d+O(1)` when `(d,210)=1`, and is zero otherwise. Moreover `r_n<=6n+1`;
if a divisor `d|r_n` exceeds `n`, its complement is one of `1,...,5`.
Thus at most five divisors of `r_n` exceed `n`. The exact small-divisor
count immediately implies

\[
 \sum_{n\le x}\tau(r_n)=C x\log x+O(x).                       \tag{G2}
\]

Choose bits `e_n` by the deterministic greedy rule in (M1), now with weights
`tau(r_n)` and target `w(n)`. The discrepancy is `O(sqrt(x))` because
`tau(r_n)<=2sqrt(6n+1)`.

Put `u_n=10n^3/r_n` and `t_n=sqrt(u_n)`. For all sufficiently large `n`,
`t_n>n+1`. Choose distinct primes `p_n,q_n` not dividing `r_n`, both greater
than `n+1`, with `p_n/t_n -> 1` and `q_n/t_n -> 1`. This is possible by the
prime number theorem: at most one prime greater than `n+1` divides `r_n`, and
there are arbitrarily many primes in `(t,(1+eps)t)` as `t -> infinity`.
Also choose a prime `P_n>n+1`, not dividing `r_n`, with `P_n/u_n -> 1`. An
explicit choice with additional properties is described below. Define

\[
 m_n=\begin{cases}r_nP_n,&e_n=0,\\r_np_nq_n,&e_n=1.\end{cases}
\]

Then `m_n/n^3 -> 10` and `gcd(m_n,n(n-1)(n+1))=1`. If
`D_n=#{d|r_n:d>n}<=5`, the following hold exactly for large `n`:

\[
 \tau(m_n)=2(1+e_n)\tau(r_n),\qquad
 \#\{d\mid m_n:d\le n\}=\tau(r_n)-D_n,
\]
\[
 \#\{d\mid m_n:n<d<m_n/n\}=2D_n+2e_n\tau(r_n).              \tag{G3}
\]

By (G2), greedy rounding, and partial summation,

\[
 \boxed{\quad
 \frac{\sum_{n\le x}\tau(m_n)}{x\log x}
   =C\bigl(3+\sin\sqrt{\log x}\bigr)
       +O((\log x)^{-1/2}).\quad}                             \tag{G4}
\]

Its `liminf` is `2C=16/35` and `limsup` is `4C=32/35`. Yet its logarithmic
average and real-axis double-pole coefficient are both the natural value
`3C=24/35`. For example,

\[
 \sum_{n\ge1}\frac{\tau(m_n)}{n^{1+\delta}}
   =\frac{3C}{\delta^2}+O(\delta^{-3/2})\quad(\delta\downarrow0).
\]

The normalized total also has all fixed-dilation ratios, the standard
short-interval upper bound, and all fixed Henriot moment upper bounds: indeed
`tau(m_n)<=4tau(r_n)<=4tau(6n+1)`. These statements follow from the
corresponding classical bounds for `tau` on ordinary integers. Its divisor
profiles also satisfy the atomlessness estimate (AC1): for `n>=sqrt(x)`, the
added primes exceed `n`, so the primes below `x^(1/4)` in the windows of
Section 2B.1 are exactly those of `6n+1`, once `x^(4epsilon)>7`. Their
multiplicities also agree. The proof of (AC1) applies to the linear polynomial
`6n+1`, using `tau(m_n)<=4tau(6n+1)` to control the exceptional inputs; the
remaining `n<sqrt(x)` have total weight `o(x log x)`. Thus even forced edge
density, reflection, and atomless (indeed Hölder-bounded) profiles do not
determine a unique central mass.

Even the whole fixed small-divisor edge has the expected precision. For
`1<=y<=x`, the divisors of `r_n` contribute

\[
 x\sum_{\substack{d\le y\\(d,210)=1}}\frac1d+O(y).
\]

Any other divisor at most `y` contains one of at most three extra prime
factors and has the form `t d`, where `d|r_n`, `t>n`, hence `nd<y`.
Since `d<=r_n<=7n`, we have `d<sqrt(7y)`; (G1) therefore bounds all such
extra divisors by

\[
 O\!\left(\sum_{d\le\sqrt{7y}}(y/d^2+1)\right)=O(y).
\]

Thus, with a fixed constant `B`,

\[
 \sum_{n\le x}\#\{d\mid m_n:d\le y\}
 =C x\log y+B x+O(x/y+y),\qquad 1\le y\le x.              \tag{G5}
\]

In fact, for every sufficiently large `n` and **every** `q<=n`, all added
primes exceed `q`, so `q|m_n` is exactly the CRT-compatible condition in
(G1); these triangular identities are Lean-checked. In particular, every
fixed modulus is eventually periodic, and finite sets of fixed moduli have
the corresponding periodic joint densities, not merely a matching aggregate.
It is still not periodic uniformly in `q`:
for an added prime `p>n+1` with `p>7` and `p` not dividing `r_n`, we have
`p|m_n` but `p` does not divide `m_{n+p}`. Indeed `p` does not divide
`6n+1`, hence does not divide `r_{n+p}`; all added primes at `n+p` are
larger than `p`.

The failure of the uniform polynomial root bound can be made quantitative.
For `j^2<=n<(j+1)^2` with `r_n=6n+1`, use the **same** prime `P_j`, the
first prime above

\[
 10(j+1)^6/\bigl(6(j+1)^2+1\bigr).
\]

For these indices `P_j/u_n -> 1` uniformly in the block; use the first
prime above `u_n` for the other indices. Choose arbitrarily large `X` for
which `w(n)` is uniformly close to zero on `[X,2X]`. By summing the divisors
`d<=sqrt(X)` coprime to `210` and using CRT,

\[
 \sum_{\substack{X\le n<2X\\(6n+1,35)=1}}\tau(r_n)
 \gg X\log X.
\]

Greedy rounding makes the selected `e_n=1` weight a sufficiently small
fraction of this, so there are `>>sqrt(X) log X` unselected indices in
this set. There are only `O(sqrt(X))` square blocks; one block therefore
contains `>>log X` of them. All corresponding `m_n` are divisible by its
common prime `P_j>2X`. A cubic polynomial has at most three roots modulo
such a prime. This shows precisely which uniform congruence property the
model lacks.

For comparison, the **actual** eligible cubic
`g(X)=10(X^3-X)-1` has leading coefficient `10`, is coprime to
`n(n-1)(n+1)`, and has no roots modulo `2,3,5,7`. Its admissibility and these
local exclusions are proved in `Erdos975CubicTen.lean`, without `sorryAx`.
The model does **not** have the same root function: for example, its CRT rule
has a root modulo `13`, while `g` has none, also kernel-checked. Nor does it
satisfy the stronger polynomial congruence `m_n=-1 mod n(n-1)(n+1)`. Indeed,
that congruence together with `m_n/n^3 -> 10` would force
`m_n=g(n)` eventually: `(m_n+1)/(n^3-n)` would be an integer tending to `10`.

`Erdos975StrongModel.lean` kernel-checks (G1), the neighboring-coprimality,
the general one- and two-prime small/middle identities and the bound
`D_n<=5`. The greedy discrepancy is kernel-checked in `Erdos975Model.lean`.
`erdos975_strong_model_checks.py` tests all finite identities and (G5)'s
explicit error majorant; the prime-number-theorem selections and the
asymptotic deductions above are mathematical, not Lean-checked theorems.

### 5D. Rigidity of *uniform* prime value-congruences

There is a useful, but much stronger, property that the models above cannot
satisfy. Suppose `F:N -> Z` obeys

\[
 p\mid F(n+p)-F(n)\quad\text{for every prime }p\text{ and every }n,
 \qquad |F(n)|\ll(1+n)^d,
\]

for a fixed nonnegative integer `d`. Then `F` is a rational polynomial of
degree at most `d`; if `d<=3`, its coefficients are integers. This is a
mathematical deduction from the prime number theorem, not a complete Lean
theorem. It is important that it assumes **value congruence at every index**,
not merely that the zero sets modulo fixed primes eventually agree.

Indeed, put `a_k=Delta^k F(0)`. For each prime `p`, the binomial expansion
gives

\[
 \Delta^p F(n)\equiv F(n+p)-F(n)\equiv0\pmod p,
\]

including `p=2`. Further differences preserve divisibility, so every prime
`p<=k` divides `a_k`; hence the primorial `P_k=product_{p<=k}p` divides it.
On the other hand,

\[
 |a_k|\le C 2^k(1+k)^d.
\]

The prime number theorem says `log P_k~k`. Since `log 2<1`, the primorial
exceeds this upper bound for all sufficiently large `k`, forcing `a_k=0`.
The Gregory--Newton identity then writes `F(n)=sum_k a_k binom(n,k)` as a
finite rational polynomial; growth gives degree at most `d`. For `d<=3`,
`2|a_2` and `6|a_3`, so the binomial-polynomial terms have integer
coefficients. This integer-coefficient conclusion need not persist in degree
four: `12 binom(n,4)` preserves values modulo every prime, but its polynomial
has a coefficient `1/2`.

`Erdos975Rigidity.lean` kernel-checks the prime-th-difference congruence,
the primorial divisibility, Newton interpolation, the rational polynomial
under an explicitly assumed eventual primorial bound, and the upgrade to an
integer cubic when the Newton coefficients past degree three vanish.
`Erdos975Growth.lean` kernel-checks the elementary `C 2^k(1+k)^d`
coefficient bound and combines it with the primorial hypothesis. Their
printed axioms contain no `sorryAx`. The PNT comparison and deduction of the
degree bound from growth are not formalized there. Related congruence-
preserving Newton-series results are discussed in
`/corpus/src/1506.00133/1506.00133.tex`.

### 5E. An oscillating model with the *actual cubic's* eventual local values

The preceding rigidity statement cannot be weakened to eventual congruences
for each fixed modulus, even when one also knows a growing power range of
exact divisor tests. The following stronger no-go construction is independent
of any unknown asymptotic for the Selmer cubic. It gives **two explicit types
of non-polynomial sequences**, at least one of which has no normalized
divisor mean. Unlike Section 5C, their eventual local data are those of the
actual eligible polynomial `f(n)=n^3-n-1`, including its prime-power root
counts and all fixed joint CRT data. It still does not disprove Erdős 975.

Fix `eta=1/2` and choose a sufficiently small fixed `theta>0`, as justified
below. For `n>=2` define

\[
 B_n=\lfloor n^\theta\rfloor,\quad
 r_n=\prod_{p\le B_n}p^{v_p(f(n))},\quad h_n=f(n)/r_n.
\]

Call `n` good if `r_n<=n^eta`, and put
`a_n=tau(r_n) 1_{n good}`, `U(x)=sum_{n<=x}a_n`. First,

\[
 0<c_{f,\theta}\le\liminf_{x\to\infty}\frac{U(x)}{x\log x}
 \le\limsup_{x\to\infty}\frac{U(x)}{x\log x}<\infty.       \tag{L1}
\]

Here is the weighted-sieve proof, including the uniformity needed to choose
`theta`. For `x` large, define the multiplicative function

\[
 G_x(m)=\tau(m)\prod_{\substack{p\le x^\theta\\p^v\Vert m}}
                   p^{v/(\theta\log x)}.
\]

For every prime power, `G_x(p^v)<=(2e)^v`. Fix a sufficiently small
Henriot growth exponent `eta_0>0`; for each fixed `theta` and all large `x`,
`G_x(m)<=tau(m)m^{1/(theta log x)}<=B m^{eta_0}`, with the same `B`
independent of `theta`. Thus all `G_x` lie in one fixed admissible class in
Henriot's Corollary `cor:Fmultbound`. The finite discriminant factor is
uniformly bounded, as are the omitted small-prime factors. Its Euler products
have logarithm at most

\[
 \sum_{p\le x/2}\frac{\rho(p)}p+
 \frac{2e}{\theta\log x}\sum_{p\le x^\theta}
           \frac{\rho(p)\log p}{p}+O_f(1).
\]

The first sum is `log log x+O_f(1)` by the prime-root Mertens formula;
the second sum is `O_f(theta log x)` by `rho(p)<=3` and Chebyshev's prime
bound. Therefore there is a constant `K_f`, independent of `theta`, such that
for each fixed `theta` and all sufficiently large `x`,

\[
 \sum_{x/2<n\le x}G_x(f(n))\le K_f x\log x.                \tag{L2}
\]

If `x/2<n<=x` is bad, its `x^theta`-smooth part is at least `r_n>n^eta`;
thus its factor in `G_x` is at least `exp(eta/(2 theta))` for large `x`.
It follows that the `tau(f(n))`-weight of bad inputs in the dyadic interval
is at most `K_f exp(-eta/(2 theta)) x log x`. Choose `theta` so small that
this is less than `C_f theta x log x/8`.

On the other hand, every divisor `q<= (x/2)^theta` of `f(n)` for
`x/2<n<=x` divides `r_n`. The root mean and complete residue classes give

\[
 \sum_{x/2<n\le x}\tau(r_n)
 \ge \frac{C_f\theta}{2}x\log x+O_f(x).
\]

Since `tau(r_n)<=tau(f(n))`, subtracting the weighted bad set gives the
positive lower bound in (L1), e.g. `c_{f,theta}=C_f theta/4` for all
sufficiently large `x`. The upper bound follows from Erdős's divisor bound.
In particular there are infinitely many good inputs.

Now also preserve the **values** modulo all small fixed moduli. Set
`b_n=floor(log log n)` and `M_n=lcm(1,...,b_n)` for large `n`. The elementary
Chebyshev bound `log lcm(1,...,b)<<b` makes `M_n` a fixed power of `log n`;
and `b_n<=B_n`, so `(h_n,M_n)=1`. If `n` is good, put `t_n=sqrt(h_n)`.
Since `h_n>>n^(3-eta)`, both `t_n>>n^(5/4)` and `h_n>>n^(5/2)`.
Siegel--Walfisz, as stated for example in
`/corpus/src/2107.04348/2107.04348.tex`, lines 182--190, supplies for every
large `n` distinct primes

\[
 P_n\equiv h_n\pmod {M_n},\quad P_n>h_n,\quad P_n/h_n\to1,
\]
\[
 p_n\equiv1\pmod {M_n},\quad q_n\equiv h_n\pmod {M_n},\quad
 p_n,q_n>t_n,\quad p_n/t_n,q_n/t_n\to1.
\]

Indeed the intervals `(t,t(1+1/log n)]` contain arbitrarily many primes in
each required reduced class uniformly for these polylogarithmic moduli.
Choose all three primes not dividing `f(n)`; only finitely many primes above
`n` can divide `f(n)`, while the available count tends to infinity. They all
exceed `n+1` for large `n`.

Let `w(n)=(1+sin(sqrt(log n)))/2` and choose bits `e_n` by the weighted greedy
rounding of Section 5B, with weights `a_n`. Its discrepancy is
`O(max_{n<=x}a_n)=O_f(x^epsilon)` for any fixed `epsilon>0`. Define the two
sequences, changing finitely many early terms arbitrarily, by

\[
 m_n^{(0)}=\begin{cases}r_nP_n,&n\text{ good},\\f(n),&n\text{ bad},\end{cases}
\quad
 m_n^{(*)}=\begin{cases}r_nP_n,&n\text{ good},\ e_n=0,\\
                         r_np_nq_n,&n\text{ good},\ e_n=1,\\
                         f(n),&n\text{ bad}.\end{cases}
\]

Both are positive integers, `m_n^(i)/n^3->1`, and
`gcd(m_n^(i),n(n-1)(n+1))=1`. For **every** `d<=B_n`,

\[
 d\mid m_n^{(i)}\quad\Longleftrightarrow\quad d\mid f(n);      \tag{L3}
\]

and `m_n^(i)=f(n) (mod M_n)`. Thus for each fixed modulus `q`, their **full
values**, not merely zero sets, eventually agree with `f(n) mod q`; all fixed
modulus root functions and joint CRT densities coincide with the actual
cubic's. The divisor-count identities are exact on good inputs:
`tau(r_n P_n)=2 tau(r_n)` and `tau(r_n p_n q_n)=4 tau(r_n)`. On bad inputs
both values equal `f(n)`. In particular, pointwise
`tau(m_n^(i))<=4 tau(f(n))`, so the known short-interval and all fixed
Henriot moment upper bounds carry over.

Let `A_i(x)=sum_{n<=x}tau(m_n^(i))`. By greedy rounding and partial summation,
using `U(t)<<t log t` and `w'(t)<<1/(t sqrt(log t))`,

\[
 A_*(x)-A_0(x)=2w(x)U(x)+o(x\log x).                         \tag{L4}
\]

If `A_0(x)/(x log x)` does not converge, the first model is already the
claimed no-go example. If it does converge, (L1), (L4), and subsequences with
`w(x)->0` and `w(x)->1` show that the second cannot converge. Both normalized
sums are bounded above and have positive liminf. Hence **at least one** of
these two non-polynomial sequences fails the existence-only conclusion; no
knowledge of the cubic divisor asymptotic was used. The abstract statement
that the two limits cannot both exist is kernel-checked as
`Erdos975LocalModel.not_both_converge`.

The construction even yields the true cubic's small-divisor asymptotic in a
fixed power range: for every fixed `delta>0`, (L3) and the pointwise divisor
bound give, uniformly for `1<=y<=x^(theta(1-delta))`,

\[
 \sum_{n\le x}\#\{d\mid m_n^{(i)}:d\le y\}
 =x\sum_{d\le y}\rho(d)/d+O_{f,theta,delta}(y+x^{1-delta/2}).
\]

Here `0<delta<1`; for a chosen `delta`, take the elementary divisor-bound
exponent sufficiently small. The profile anti-concentration argument of
Section 2B.1 also applies, with a constant depending on `theta`: for
`n>=sqrt(x)`, all its selected prime windows can be placed below
`x^(theta/4)`, so the selected factors and their exponents agree with
`f(n)`, while `tau(m_n^(i))<=4tau(f(n))`. Thus both profiles have no atoms
and satisfy a Hölder-type interval bound. We do **not** claim that either
model has the cubic's full small-divisor edge up to `x`, or the logarithmic
and radial Tauberian properties of Section 5C.

The missing property is exact polynomial periodicity **uniformly in growing
moduli**. On any good `n`, an added prime `p>n+1` was chosen not to divide
`f(n)`, so `p|m_n^(i)`. But `p` does not divide `m_{n+p}^(i)`: it does not
divide `f(n+p)` by polynomial periodicity, it cannot divide the smooth part
of that value, and every added prime at index `n+p` exceeds `n+p`. Thus the
model's root-zero test itself fails to be periodic modulo this growing `p`.
The model is not any integer polynomial: eventual equality of its values with
`f(n)` modulo every fixed `q` would force any polynomial representing it to
be exactly `f` (use each residue class and let `q` vary), yet the selected
primes were chosen above their targets, so its values exceed `f(n)` at every
good input, infinitely often. This also shows why the uniform hypothesis of
Section 5D is not met.

`Erdos975LocalModel.lean` kernel-checks the smooth/rough factorization,
small-divisor equivalences, the lcm coprimality, value congruences, exact
`2`/`4` divisor multipliers, and the abstract two-limit obstruction, without
`sorryAx`. `erdos975_local_model_checks.py` checks the finite arithmetic and
rational greedy rounding independently, including explicit growing-prime
periodicity failures. The uniform polynomial sieve, Siegel--Walfisz prime
selection, and asymptotic deductions in (L1)--(L4) are mathematical
arguments, **not** Lean theorems.

### 5F. A sharper model: uniform root-count bounds, but not periodicity

The models in Section 5E can be strengthened substantially without changing
(L1)--(L4). In particular, one can arrange that **every prime modulus** has
at most three observed root residue classes, as a cubic polynomial does, and
that for every positive modulus `q` there are at most `omega(q)` occurrences
of `q|m_n` that are not occurrences of `q|f(n)`. At least one model still
has no normalized divisor mean. This remains a non-polynomial no-go model,
not a counterexample to the conjecture.

The additional prime selection is an application of the fixed-field
Chebotarev prime number theorem, with a slow diagonalization so that no
uniform Chebotarev theorem for growing fields is assumed. Let `L` be the
splitting field of `X^3-X-1`. Its irreducibility and discriminant `-23` imply
`Gal(L/Q)=S_3`, whose only nontrivial abelian quotient is the sign quotient.
For a fixed `M` and a reduced residue class `a mod M`, the intersection
`L intersect Q(zeta_M)` is therefore either `Q` or the quadratic subfield of
`L`. The automorphism `zeta_M -> zeta_M^a` acts on this intersection either
trivially or nontrivially. In the first case choose a 3-cycle in `S_3`; in
the second choose a transposition. The chosen element has the same
restriction to the intersection, so it and the cyclotomic automorphism
combine to an element of `Gal(L Q(zeta_M)/Q)`. Chebotarev gives a positive
density of primes in its conjugacy class. All these primes satisfy
`p=a (mod M)` and, apart from the finite ramified set, have respectively
zero or one root of `f mod p`. This uses the standard Frobenius/factorization
correspondence. The fixed-extension Chebotarev prime number theorem is stated
in `/corpus/src/1705.00531/normforms.tex`, Theorem `cdensitytheorem`.

Make this quantitative only for each *fixed* integer `b`. Put
`M(b)=lcm(1,...,b)`. There are only finitely many reduced classes modulo
`M(b)`, so for each `b` there are constants `c_b,T_b>0` such that every such
class contains at least `c_b t/log t` primes `p` with `rho_f(p)<=1` in
`(t,t(1+1/b)]`, whenever `t>=T_b`. This follows by subtracting the two
Chebotarev prime-counting asymptotics; `b` is fixed when taking the limit.
Choose increasing thresholds `N_b` so large that, for all `n>=N_b`:

* `b<=floor(n^theta)` and `b<=floor(log log n)`;
* for every `t>=c n^(5/4)` in the range of the targets `h_n` and `sqrt(h_n)`,
  the above interval has more than `3n+3` candidates in every reduced class.

Now take `b_n=max{b:n>=N_b}` and `M_n=M(b_n)`. Then `b_n->infinity`,
`M_n` is still polylogarithmic, and `(h_n,M_n)=1`. For each good `n`, choose
`P_n,p_n,q_n` in the same residue classes as in Section 5E, now in the
intervals of relative width `1/b_n`, with `rho_f` at each chosen prime at
most one. Avoid every prime selected at an earlier index and the at most
three primes above `n` dividing `f(n)`; the candidate lower bound makes this
possible. Also choose the three primes at one index distinct. Thus all
replacement primes are globally distinct across different indices, they are
all `>n+1`, and their ratios to the relevant targets still tend to one.
The weighted estimate, greedy argument, and all asymptotic and local
properties established in Section 5E persist, though the particular relative
interval width `1/log n` is replaced by `1/b_n`. Redefine finitely many early
indices as bad, so `a_n=0` and `m_n=|f(n)|` there; (L1)--(L4) are unaffected.

For either resulting model write `m_n=r'_n s_n`, where `r'_n|f(n)` and
`s_n=1` for bad inputs; the `s_n` are pairwise coprime across distinct
indices. If `q|m_n` but `q` does not divide `f(n)`, then
`gcd(q,s_n)>1`. A prime dividing this gcd determines `n` uniquely, because
of the pairwise coprimality. Hence, for every positive `q`,

\[
 \#\{n\ge1:q\mid m_n,\ q\nmid f(n)\}\le\omega(q).           \tag{SE1}
\]

In particular this also holds on **every** finite index interval. If
`Z_m(q)` denotes the set of residue classes modulo `q` in which at least one
model value is divisible by `q`, then eventual agreement with `f` for every
fixed `q`, (SE1), and polynomial periodicity give

\[
 \rho_f(q)\le |Z_m(q)|\le\rho_f(q)+\omega(q)\ll_{f,\epsilon}q^\epsilon.
                                                                    \tag{SE2}
\]

For an unselected prime `p`, `Z_m(p)` is contained in the polynomial root
set and so has at most three elements. For a selected prime,
`rho_f(p)<=1` and there is at most one new occurrence, so `|Z_m(p)|<=2`.
Thus **all** prime moduli satisfy the usual cubic root bound `|Z_m(p)|<=3`,
and all intervals of length at most `q` contain at most the right side of
(SE2) model zeros modulo `q`. More precisely, on any finite interval `I`,

\[
 \#\{n\in I:q\mid m_n\}
 \le\#\{n\in I:q\mid f(n)\}+\omega(q).                       \tag{SE3}
\]

The two models also have exactly the same complete diagonal small-divisor
sets, for **every** `n`:

\[
 \{d\le n:d\mid m_n^{(0)}\}=\{d\le n:d\mid m_n^{(*)}\}.
                                                                    \tag{SE4}
\]

On good inputs this common set is the set of divisors of `r_n`, since all
replacement primes exceed `n`; on bad inputs the values coincide. In fact,
on good inputs `r_n<=sqrt(n)` and the one-prime model has no middle
divisors at the cutoff `n`, while the two-prime model has exactly
`2 tau(r_n)`. Thus the difference of the two middle-divisor sums is exactly
`2 sum_{n<=x} e_n a_n`, and by (L1)--(L4) their normalized middle sums
cannot both converge. Their entire fixed small-divisor edges also agree to
`o(x log x)` uniformly in the endpoint `y<=x`: replacement primes exceed
`c n^(5/4)`, so only `n<<x^(4/5)` can contribute a difference, and the
ordinary divisor bound controls those early inputs. This common edge is
**not** known to equal the actual cubic's full edge; equality with the
actual cubic is proved only in the smaller fixed power range in Section 5E.

The remaining missing structure is still exact zero periodicity. At a good
index `n`, every replacement prime `p` actually used by that model was
chosen not to divide `f(n)`, so `p|m_n` but `p` does not divide `m_{n+p}`. Indeed
`f(n+p)=f(n) (mod p)`, and global uniqueness forbids reusing `p` in a
later replacement. Thus (SE1)--(SE4), including the uniform cubic prime
root-count bound, do not recover polynomial periodicity at the growing
moduli that occur in the middle band. Summing the one-sided `omega(q)`
allowance over `q` in that band is much too large to force the signed
aggregate in (5) to converge.

`Erdos975SparseExceptions.lean` kernel-checks the prime-witness injection,
the arbitrary-finite-set version of (SE1)/(SE3), the observed-residue bound
(SE2), the abstract cubic prime bound, the common small-divisor set, and the
one-versus-two-prime middle counts, all without `sorryAx`. The
Chebotarev selection and limiting statements are ordinary mathematical
arguments, not Lean theorems. `erdos975_sparse_model_checks.py` independently
checks finite-field root counts, globally distinct selected primes, the
all-modulus sparse-exceptions bound and prime root bound, and explicit
periodicity failures; it does not prove the analytic selection.

## 6. Formal checks and scope

* `lake build Submission.Erdos975Pairing Submission.Erdos975Norm Submission.Erdos975Cubic Submission.Erdos975Model Submission.Erdos975StrongModel Submission.Erdos975CubicTen Submission.Erdos975Farey Submission.Erdos975Spread Submission.Erdos975Rigidity Submission.Erdos975Growth Submission.Erdos975LocalModel Submission.Erdos975SparseExceptions` succeeds.
  The printed dependencies for all new theorems are only `propext`,
  `Classical.choice`, and `Quot.sound`, not `sorryAx`. Replaying the untouched
  `Spec.lean` reports its two pre-existing `sorry` warnings.
* `Erdos975Pairing.divisor_pair_partition` proves the exact finite partition;
  `finite_fixed_band_identity` kernel-checks the complete summatory identity
  with its small-value and complementary-divisor exceptions; and
  `positive_limit_iff_middle` proves the abstract existence-only limit
  equivalence. The analytic estimates and asymptotic identities (1)--(8)
  are mathematical deductions, not Lean theorems.
* `Erdos975Norm.lean` kernel-checks the cubic norm, its product and adjugate
  identities, the explicit Bézout root and its independence modulo the norm,
  and the tangent inequality used in the moment test. `cubic_discriminant`
  kernel-checks the polynomial discriminant `-23`. The PID, unit, root-mean,
  Euler-product, and limiting claims are not Lean theorems.
* `Erdos975Model.lean` kernel-checks the finite weighted-greedy rounding
  discrepancy and the pointwise divisor identities (M2), in both the equal-
  and distinct-prime cases. `erdos975_model_checks.py` independently checks
  these and the finite small-divisor bounds through selected cutoffs. The
  asymptotic counterexample and its prime selection are not Lean theorems.
* `Erdos975Farey.lean` proves the determinant identity, the exact factor
  equivalence and the quotient-cell bounds; it does not prove a counting
  asymptotic. `Erdos975StrongModel.lean` checks the stripped-base CRT and
  coprimality claims and the finite divisor identities of the stronger model.
  `Erdos975CubicTen.lean` checks the eligibility and stated local exclusions
  of the comparison cubic. The model's prime selection and asymptotics remain
  ordinary mathematical arguments, not Lean theorems.
* `Erdos975Spread.lean` proves the superincreasing-gap and finite
  anti-concentration lemmas. The uniform polynomial-sieve application and
  profile limit consequences (AC1)--(AC4) are not Lean theorems.
* `Erdos975Rigidity.lean` checks the finite-difference primorial chain and
  polynomial interpolation with explicit hypotheses; `Erdos975Growth.lean`
  checks the elementary Newton-coefficient growth bound. `Erdos975LocalModel.lean`
  checks the smooth/rough factorization, congruences, divisor multipliers,
  and abstract two-limit obstruction. `Erdos975SparseExceptions.lean` checks
  the sparse-exception and observed-root-cardinality bounds. Their analytic
  PNT, sieve, Siegel--Walfisz and Chebotarev applications are not formalized.
* `Erdos975Cubic.admissible` proves eligibility of `X^3-X-1` using Selmer's
  theorem in mathlib; `cubic_limit_iff` identifies the real and natural
  formulations; `cubic_fixed_band_exact` proves the fixed-cutoff identity;
  and `cubic_sum_diagonal_partition` together with
  `cubic_diagonal_middle_range` proves the simpler diagonal-cutoff identity.
  Its necessary-condition theorem takes the complete conjecture as an explicit
  hypothesis; it does not prove it.
* `Spec.lean` SHA-256 before and after: 
  `da4dfe02e9dcc63b39f7148a83024b91410547b0051e3ee8b727e0d9d1f1ebb3`.
