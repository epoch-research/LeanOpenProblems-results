# Deterministic factorial deficit: signed roots, parity, and the missing estimate

## Status and conventions

For an odd prime `p` let `q=p-1`,

\[
 f_n=n!\pmod p\quad(0\le n\le q),\qquad
 A_p=\{f_n:1\le n\le q\},\qquad D_p=q-|A_p|.
\]

The requested bound `D_p >= c p`, for all large primes or for infinitely many
primes with one fixed `c>0`, is **not proved** here.  The sufficient arithmetic
estimates in Sections 1 and 3 are explicitly open in this investigation.  The
results in Sections 2, 4 and 5 are unconditional but do not imply a linear
`D_p`.  A linear lower bound with a sufficiently small constant would be
compatible with the `1-1/e` image-density conjecture in `Spec.lean`.

The proof below uses the true numeric order `1,2,...,p-1` except for Section 6,
which is explicitly a nonfactorial countermodel.  No change was made to
`Submission/Spec.lean`.  External DNS was unavailable; the literature check
was limited to the local corpus, including Klurman--Munsch,
`/corpus/src/1505.01198/factorialsfinal.tex`, and
Grebennikov--Sagdeev--Semchankau--Vasilevskii,
`/corpus/src/2204.01153/2204.01153.tex`.  In particular, no claim of an
exhaustive current literature search is made.

## 1. An exact marked-root and overlap certificate

Put

\[
 P_d(X)=\prod_{j=1}^{d}(X+j),\quad
 R_d=\{x\in\mathbb F_p:P_d(x)=1\}\quad(1\le d\le q).
\]

Every root has its least representative `0 <= x <= q-d`: otherwise one of
the factors is zero.  In that range `P_d(x)=f_(x+d)/f_x`, so

\[
 x\in R_d\quad\Longleftrightarrow\quad f_x=f_{x+d}.
\]

The extended list `f_0,...,f_q` has `p` entries but the same image as
`f_1,...,f_q`, since `f_0=f_1=1`.  The union of the `R_d` is exactly the set
of nonfinal indices in the extended list.  Thus

\[
 \left|\bigcup_{d=1}^{q}R_d\right|=p-|A_p|=D_p+1.          \tag{1}
\]

Define the root sum and common-start overlap by

\[
 S_p=\sum_{d=1}^{q}|R_d|,\qquad
 T_p=\sum_{1\le d<e\le q}|R_d\cap R_e|.
\]

Writing `t_x=#{d:x in R_d}`, Cauchy--Schwarz and (1) give the unconditional
inequality

\[
 \boxed{\quad D_p+1\ge \frac{S_p^2}{S_p+2T_p}.\quad}      \tag{2}
\]

Consequently the following **missing theorem** would imply the requested
linear bound on whichever infinite prime family it covers:

> There are fixed `alpha>0` and `B<infinity` such that
> `S_p >= alpha p` and `T_p <= B p` on that family.

Indeed (2) would give

\[
 D_p\ge\frac{\alpha^2}{\alpha+2B}\,p-1.                   \tag{3}
\]

Neither hypothesis is asserted.  The lower bound by itself does not control
concentration in a small number of starting indices, and the upper bound by
itself provides no collisions.

For reference, if `r(a)=#{1<=n<=q:f_n=a}`, `r_1=r(1)`, and
`C_j=sum_a binom(r(a),j)`, then

\[
 S_p=C_2+r_1,\qquad T_p=C_3+\binom{r_1}{2}.              \tag{4}
\]

The second formula counts triples of equal entries in the extended list.
Overlaps really can occur: `18! = 21! = 23! = 26 (mod 101)`, so `18` is a
common root of `P_3-1` and `P_5-1`.  A Poisson(1) *moment heuristic* would
predict `S_p~p/2` and `T_p~p/6`, giving `D_p >= (3/10+o(1))p` from (2);
that heuristic is not a theorem and the image-density Spec alone does not
imply those two moment asymptotics.

Also `|R_d|<=d`.  Thus all gaps `d<=H` together contribute at most
`H(H+1)/2` roots.  With `H=o(sqrt(p))` they cannot by themselves certify a
linear deficit through (1), regardless of how the fixed-gap estimates are
combined.

## 2. A sharp linear count for the *combined* targets `+1` and `-1`

For `a != 0` write

\[
 \rho_d(a)=\#\{x\in\mathbb F_p:P_d(x)=a\}.
\]

There is a genuine linear bound, but it includes the wrong sign:

\[
 \boxed{\quad
 \sum_{d=1}^{q}\bigl(\rho_d(1)+\rho_d(-1)\bigr)
 \ge\frac{p+7}{2}\qquad(p\ge5).\quad}                    \tag{5}
\]

**Proof.** The left side counts pairs `0<=i<j<=q` with `f_i=+/-f_j`.
There are `m=q/2` sign classes `{a,-a}`.  If `r_C` is the number of the
`p` extended-list entries in a sign class `C`, then the count is
`sum_C binom(r_C,2)`.  The four distinct indices `0,1,q-1,q` lie in the
class `C_0={1,-1}` by Wilson, so `r_(C_0)>=4`.  For every integer `r>=0`,
`binom(r,2)>=r-1`; hence

\[
 \sum_C\binom{r_C}{2}
 \ge\binom{r_{C_0}}2+(p-r_{C_0})-(m-1)
 \ge m+4=\frac{p+7}{2}.
\]

This proof is independent of any randomness.  It does **not** prove (3):
the roots may overwhelmingly have target `-1`.  Wilson reflection gives

\[
 P_d(q-d-x)=(-1)^d P_d(x),
\]

so for odd `d` the counts at `+1` and `-1` agree, while even gaps can contain
many more `-1` than `+1` roots.  A stronger actual-order bound proved in
Section 6 gives `rho_d(a)<=2p^(2/3)` for every nonzero target.  Hence (5)
also implies at least `p^(1/3)/8` different gaps with a `+/-1` root.  More
specifically, if `S_p<=p/8`, then at least `p^(1/3)/8` *even* gaps have a
`-1` root: reflection makes the odd `-1` total at most `S_p`, so the even
`-1` total is at least `(p+7)/2-2S_p>=p/4`.  This still gives no linear
lower bound on equal factorial values.

Section 6 gives an infinite explicit model where the analogue of (5), with
its interval quotients in place of `P_d`, is an equality, the `+1` total is
just `3`, all the fixed-gap `+/-1` degree caps hold, and `D=1`.  That model
fails even lag-one Costas, as well as the stronger all-target bound, and is
not an actual factorial counterexample.

The signed Pascal-row identity also retains a marked target: for
`k=q-d` and `0<=x<=k`,

\[
 P_d(x)=\frac{(-1)^x\binom{k}{x}}{(-1)^{k+1}k!}\pmod p. \tag{6}
\]

For example, when `p=13`, `k=4`, the signed row is `(1,9,6,9,1)` but the
actual target `(-1)^(k+1)k!` is `2`.  The repeated row entries do not yield
a target-`1` factorial collision.

## 3. A one-estimate parity certificate

Let `E_p` and `O_p` be the sets of sign classes `{a,-a}` hit by `f_n` at
even and odd indices, respectively, in the original range `1<=n<=q`.  Put

\[
 M_p=|E_p\cap O_p|.
\]

For every prime `p>=5`,

\[
 \boxed{\quad D_p\ge\frac{M_p+1}{2}.\quad}                \tag{7}
\]

**Proof.** The sign class `{1,-1}` is mixed: the odd index `1` gives `1`
and the even index `q` gives `-1`.  Also `f_1=f_(q-1)=1` at distinct
indices, contributing one unit to `D_p`.

Take any other mixed sign class `C`, with witnesses `i,j` of opposite
parities.  If `f_i=f_j`, its class already contains a repeated value.  If
`f_i=-f_j`, Wilson's identity

\[
 f_n f_{q-n}=(-1)^{n+1}                                    \tag{8}
\]

makes `f_(q-i)=f_(q-j)` because `i-j` is odd.  Neither witness is `q`, so
these reflected indices remain in the original range.  The repeated value
belongs to the inverse sign class `C^(-1)`.  Either way, each mixed class
other than `{1,-1}` produces a repeated value in `C` or `C^(-1)`.
A target sign class can arise from at most the two source classes `C` and
`C^(-1)`, and none of these targets is `{1,-1}`.  Thus the `M_p-1` remaining
mixed classes require at least `(M_p-1)/2` further units of deficit, proving
(7).  The two-to-one accounting is needed: one four-orbit can make both of
its sign classes mixed while supplying only one repeated residue.  □

A particularly simple **missing arithmetic theorem** is therefore

> For some fixed `delta>0`, `M_p >= delta p` for all sufficiently large
> primes, or for infinitely many primes.

It would give `D_p >= (delta/2)p+1/2` on the same family.  This is a
sufficient condition, not claimed equivalent to the desired deficit.  It is
about distinct sign classes hit by *both parity subsequences of the actual
ordered factorials*, not about a random word.

One still stronger sufficient target is
`|E_p|+|O_p| >= (p-1)/2+delta p`, because
`M_p>=|E_p|+|O_p|-(p-1)/2`.  Current sublinear image lower bounds do not
establish this linear excess.

## 4. Exact Wilson-orbit frustration and a character barrier

Let `[a]={a,-a,a^(-1),-a^(-1)}` and build the full multigraph with edges
`[f_n]--[f_(n+1)]`, `0<=n<q`.  Let `tau` be the minimum number of vertices
whose deletion makes it bipartite, and let `beta` be the minimum number of
uncut edges, counting loops and multiplicity.  The actual sequence satisfies

\[
 \boxed{\quad D_p\ge\tau-2,\qquad D_p\ge(\beta-8)/8.\quad} \tag{9}
\]

To see the constants, there are at most `2D_p` residues of multiplicity
other than one.  Wilson implies
`r(a)+r(-a)=r(a^(-1))+r(-a^(-1))`, so a bad generic four-orbit contains
at least two such residues; there are at most `D_p` bad generic orbits and
at most two exceptional orbits.  Every good generic orbit is parity
homogeneous by (8).  Deleting the other orbits makes the graph bipartite.
They contain at most `4D_p+4` indices in either endpoint list, so coloring
good orbits by parity leaves at most `8D_p+8` uncut full edges.  See
`Submission/FactorialGraphFrustration478.md` for the detailed proof.
A linear lower bound on the unrestricted `beta` or `tau` would prove the
requested result, but neither has been established.

There is substantial actual-order character regularity.  For multiplicative
characters `chi,psi`, uniformly in both,

\[
 \sum_{n=0}^{q-1}\chi(f_n)\psi(f_{n+1})=
 \begin{cases}
 q,&\chi=\psi=1,\\
 0,&\chi\psi=1,\ \chi\ne1,\\
 O(p^{7/8}),&\chi\psi\ne1.
 \end{cases}                                               \tag{10}
\]

The inverse-character case is exact because
`f_(n+1)/f_n=n+1` runs once through `F_p^*`.  For the third case, averaging
`K=floor(p^(1/4))` shifts, applying Cauchy and Weil to the distinct linear
factors in the off-diagonal product, gives
`O(p/sqrt(K)+p^(3/4)sqrt(K)+K)=O(p^(7/8))`.

For a Boolean function `h` on `F_p^*`, let `beta(h)` count indices with
`h(f_n)=h(f_(n+1))`; it is a graph cut count when `h` is orbit-invariant.
If its multiplicative Fourier coefficients are `hhat(chi)`, with mean `mu`
and `L=sum_chi |hhat(chi)|`, (10) gives

\[
 \beta(h)=\tfrac q2(1+\mu^2)+O(p^{7/8}L^2).             \tag{11}
\]

Thus any coloring supported on `K=o(p^(1/8))` characters has linearly many
uncut edges.  This is not a bound for `beta`: its optimizing parity coloring
is selected from the whole factorial word and may have `L^2` of order `p`.
Entrywise small Fourier correlations do not control such an adaptive cut.
Ordinary edge expansion alone also does not rule out near-bipartiteness.

### Incidence points in the opposite direction

For any interval `I` of `N` indices, let `B={f_n:n in I}`.  At every
interior index put `b=f_n`, `x=f_(n-1)^(-1)`; then `bx=n` and
`b^2 x+b=f_(n+1)`.  The pairs `(b,x) in B x B^(-1)` are distinct.  A
Cartesian point-line incidence estimate applied to these triples gives
`|B| >> N^(8/15)`; see the explicit proof and hypotheses in
`Submission/IndependentIncidenceResultants.md`.  This genuinely uses the
numeric order, but it is a **lower** bound on the image, not an upper bound
or the parity-overlap estimate needed for a linear deficit.

## 5. Genuine unconditional prime families, still sublinear

### An explicit arithmetic progression

Every prime `p>89` with `p=1391 (mod 6440)` has `D_p>=7`, and Dirichlet's
theorem gives infinitely many such primes.  Indeed the class forces

\[
 p\equiv7\pmod8,\quad p\equiv1\pmod5,\quad
 p\equiv11\pmod{23},\quad p\equiv5\pmod7.
\]

Set `F_d=P_d-1`.  The following give five distinct roots:

* `F_2=X^2+3X+1` has two roots because `5` is a square.
* `F_3=(X+2)^3-(X+2)-1` has discriminant `-23`, a nonsquare, so it has
  exactly one root.
* `F_4=(X^2+5X+5)^2-2` has exactly two roots: `2` is a square and the
  two relevant quadratic discriminants `5 +/- 4 sqrt(2)` multiply to `-7`,
  a nonsquare.

Consecutive `F_d` have no common root.  A common root of `F_2,F_4` would
force `x=-5/2` and then `P_2(x)=3/4 != 1`.  The five roots avoid `0,1`
and `m=q/2` for `p>89`; each is therefore a distinct nonfinal index.
Index `1` is nonfinal since `1!=(p-2)!=1`.  Since `p=3 (mod 4)`, (8)
gives `(m!)^2=1`, so `m!` repeats at `q-1` or `q`.  These are seven
independent nonfinal starts.  Full details are also in
`Submission/DisproofFamiliesCharacters.md`.

### Chebotarev and density one

For each fixed `H>=2`, a positive-density set of primes satisfies

\[
 D_p\ge\frac{H(H+1)}2.                                     \tag{12}
\]

Indeed each `F_d` is irreducible over `Q`: if its monic integer factors
`G,H` were nonconstant, `G(-j)H(-j)=-1` would force `G+H` to vanish at
`d` distinct points despite having degree `<d`.  Distinct `F_d` therefore
have nonzero resultants.  Primes splitting their joint splitting field
have all `2+3+...+H` distinct roots, outside finitely many boundary and
resultant primes; add the Wilson start `1`.  The cutoff is **fixed** before
`p` varies, so (12) is not a linear bound.

In fact `D_p -> infinity` in prime density.  A concise proof uses only
coprime prime degrees.  Let `rho_l(p)=|R_l|` for prime degrees `l`.  By
irreducibility, Burnside and Chebotarev,

\[
 \mathbb E_p\rho_l=1,\qquad
 \mathbb E_p(\rho_l\rho_m)=1\quad(l\ne m\text{ prime}).      \tag{13}
\]

For the second identity the joint Galois action on the two root sets is
transitive: each orbit projects onto both, so its size is divisible by the
coprime degrees `l,m` and cannot exceed `lm`.  No independence of splitting
fields is assumed.  For fixed `H`, set

\[
 Z_H=\sum_{l\le H\atop l\ \mathrm{prime}}\rho_l/l,\qquad
 \mu_H=\sum_{l\le H\atop l\ \mathrm{prime}}1/l.
\]

From (13) and `rho_l^2<=l rho_l`,
`E Z_H=mu_H` and `Var(Z_H)<=mu_H`.  Outside finitely many primes the
relevant root sets are disjoint and have nonzero starts, so `D_p>=Z_H`.
Chebyshev yields, for fixed `M<mu_H`,

\[
 \overline{\operatorname{dens}}\{p:D_p\le M\}
 \le\frac{\mu_H}{(\mu_H-M)^2}\longrightarrow0
 \quad(H\to\infty).
\]

A quantitative strengthening, using an explicit 2-transitive prime-degree
subfamily plus uniform effective prime-ideal estimates and Stark's bound
for exceptional zeros, is proved in `Submission/DensityOneDeficit.md`:
with

\[
 G(x)=\frac{\sqrt{\log\log x}}{(\log\log\log x)^{3/2}},
\]

for each fixed `epsilon>0`, all but `O_epsilon(pi(X)/G(X))` primes `p<=X`
satisfy `D_p >= (1-epsilon)G(p)`.  This is a slowly growing **sublinear**
bound, not a fixed fraction of `p`.  No GRH is used in that statement.
The same local corpus includes an unconditional mean lower bound on the
larger scale `log log X / log log log X`, also still sublinear.

## 6. An explicit model sharp for (5), but not Costas

The following illustrates why (5), Wilson reflection, multiplier
permutation, and the fixed-gap caps at *both* `+1` and `-1` are insufficient
without the actual numeric order.

Let `p=4h+1=5 (mod 8)` be prime with `h>=3` odd, `q=4h`, `t=2h`, and let
`g` be a primitive root.  Let `c(k)` represent `k mod h` in
`[-(h-1)/2,(h-1)/2]`.  Define exponents modulo `q` by `s_0=0`,

\[
 s_{2k+1}=[c(k)]_{2h},\qquad
 s_{2k+2}=h-c(k+1)+2h\,1_{c(k+1)<0}\quad(0\le k<h),
\]

`s_q=2h`, and `s_(q-n)=(n+1)2h-s_n` for `1<=n<2h`.  Put `u_n=g^(s_n)`.
Then `u_0=u_1=1`, `u_q=-1`, and `u_n u_(q-n)=(-1)^(n+1)`.

The first-half prefixes modulo `2h` form a permutation: odd indices give
`{c(k)}`, even indices the complementary translate `h-{c(k)}`.  Inspection
of their lifts and mirrors shows that in `s_1,...,s_q`, exponent `0` occurs
twice, exponent `3h` is absent, and all others occur once.  Hence `D=1`.
First-half increments modulo `2h` are also a permutation: the odd-position
increments after the first are `2c(k)-h`, all odd residues except `h`; the
even-position increments are `h-c(k)-c(k+1)`, the nonzero even residues
plus `h`; the first increment is `0`.  Wilson reflects the second-half
increments to their translates by `2h`, giving a permutation of all `q`
multiplier exponents.

For `N_d^+ = #{0<=n<=q-d:u_(n+d)=u_n}` and
`N_d^- = #{0<=n<=q-d:u_(n+d)=-u_n}`, direct inspection of these pairs gives

\[
 N_d^+=\begin{cases}1,&d\in\{1,4h-2,4h-1\},\\0,&\text{otherwise},\end{cases}
\]

\[
 N_d^-=\begin{cases}
 1,&d\in\{1,4h-1,4h\},\\
 h-1,&d\in\{2h-2,2h\},\\
 0,&\text{otherwise}.
 \end{cases}                                               \tag{14}
\]

The `h-1` odd-index nonexceptional opposite-sign pairs have gap `2h-2`,
and the `h-1` even-index pairs have gap `2h`; the three remaining pairs
come from `u_0=u_1=u_(q-1)=1`, `u_q=-1`.  Therefore both
`N_d^+<=d` and `N_d^-<=d` hold, `sum_d N_d^+=3`,
`sum_d N_d^-=2h+1`, and equality holds in the interval-quotient analogue of
(5).  Its only mixed parity sign class is `{1,-1}`.

Nevertheless, writing `v_i=s_i-s_(i-1)`,

\[
 v_h=-1,\quad v_{h+1}=-h,\quad v_{h+2}=2h+1\pmod{4h},
\]

so `v_(h+1)-v_h = v_(h+2)-v_(h+1)`.  Actual factorial multipliers satisfy
`(i+1)/i=1+1/i`, which is injective in `i`.  Thus this construction fails
lag-one Costas and cannot refute any assertion about actual factorials.
It also fails a stronger *all-target* root-spacing constraint: for actual
ordered products, `P_d(x)=P_d(x+2)!=0` implies `2x+d+3=0 (mod p)`, so
there is at most one such starting pair for each `d`.  More generally,
`P_d(x)=P_d(x+r)!=0` implies `P_r(x+d)=P_r(x)`, a nonzero polynomial equation
of degree `r-1`.  Counting consecutive root gaps at most `K` and greater
than `K` gives an actual nonzero-target root count at most
`1+p/(K+1)+K(K-1)/2=O(p^(2/3))` on taking `K` of order `p^(1/3)`.
In the model at `d=2h-2`, the `h-1` negative-target starts are
`3,5,...,2h-1`, giving `h-2` pairs at spacing two and a linear root count.
Only the weaker degree caps `N_d^+<=d` and `N_d^-<=d` were claimed above.
Dirichlet supplies infinitely many primes `p=5 (mod 8)`.

## 7. Reproducible finite checks

`python3 Submission/check_deterministic_deficit_478.py` independently checks
(1)--(8), the reflection and graph certificates, the exact signed-root
model (14), the progression roots, and representative finite Galois-table
polynomial congruences.  Use `--large` to include a prime near one million.
These are consistency checks, not proofs of an asymptotic statement.

For example, direct computations for actual factorials give:

| `p` | `D_p` | `S_p` | `T_p` | `M_p` |
|---:|---:|---:|---:|---:|
| 101 | 36 | 49 | 16 | 18 |
| 1009 | 393 | 538 | 174 | 180 |
| 10007 | 3658 | 4946 | 1617 | 1985 |
| 100003 | 36759 | 50250 | 17151 | 20037 |
| 1000003 | 367719 | 500147 | 167437 | 199209 |

The observed ratios are compatible with a linear deficit and with the
Poisson moment heuristic, but do not establish either.
