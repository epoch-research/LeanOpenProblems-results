# Erdős 478: interpolation, reflection, and a monodromy obstruction

## Scope and conclusions

Let `p` be an odd prime, `q=p-1`, `m=q/2`, and put
`f(n)=n! mod p` for `0<=n<=q`. The image of these `p` values is the
Erdős 478 image `A_p`, because `f(0)=f(1)=1`.

**The limit `|A_p|/p -> 1-1/e` is neither proved nor disproved here.**
The results below are exact finite-field statements and obstructions to
several proposed routes. In particular:

* The factorial interpolant has degree **either `p-1` or `p-2`**, not
  sublinear degree. The exceptional alternative is equivalent to failure
  of Kurepa's left-factorial conjecture at `p`.
* Even degree `p-1`, two leading coefficients, nonvanishing, and full
  symmetric geometric **and** arithmetic monodromy do not force any
  fixed-proportion image estimate when the degree grows with `p`: explicit
  Morse examples below have image sizes `3` and `p-1`.
* For every fixed number of coefficients and initial factorial values,
  there are artificial reflected maps with those same coefficients, the
  exact global quotient property `A/A=F_p^*`, and image sizes
  `O(sqrt(p))`, `p-O(1)`, and `(1-1/e+o(1))p`, respectively. The last
  can also have Poisson marginal occupancies. These artificial maps do
  **not** satisfy the complete factorial recurrence.
* The true factorial image obeys a rigid four-element-orbit symmetry
  incompatible with independent occupancies at all residue labels. This
  does not contradict Poisson *marginals* or the `1-1/e` support limit.

No file named `Spec.lean` was modified. I do not claim literature novelty
for the lemmas.

## 1. Interpolation and the full difference equation

Let `D_k` be the derangement number (`D_0=1`,
`D_k=k D_(k-1)+(-1)^k`). The unique degree-`<p` polynomial `P_p(X)`
interpolating `f(0),...,f(p-1)` is

\[
 P_p(X)=\sum_{k=0}^{p-1}D_k{X\choose k}\in\mathbb F_p[X].       \tag{1}
\]

Indeed, `Delta^k f(0)=sum_j (-1)^(k-j) binom(k,j) j! = D_k`;
all denominators `k!` in (1) are invertible. Put

\[
 K_p=\sum_{n=0}^{p-1}n!\pmod p,\qquad c_p=[X^{p-1}]P_p=-K_p.    \tag{2}
\]

The second equality follows from the Lagrange formula

\[
 P_p(X)=\sum_{n=0}^{p-1} n!\,[1-(X-n)^{p-1}],                  \tag{3}
\]

whose leading coefficient is `-K_p`. It also follows from (1), because
Wilson's theorem gives `D_(p-1)=K_p` and `(p-1)!=-1` in `F_p`.
Explicitly, `(p-1)! sum_j (-1)^j/j!` becomes `sum_j (p-1-j)!`.
More generally, for any map `g:F_p -> F_p` with interpolant `P_g`,

\[
 [X^{p-1-j}]P_g=-\sum_{n=0}^{p-1} n^j g(n),
 \qquad 0\le j\le p-2,                                      \tag{4}
\]

with `0^0=1`. Here `binom(p-1,r)=(-1)^r` in `F_p`.

At every field element except `-1`, the factorial recurrence gives
`P_p(x+1)=(x+1)P_p(x)`; at `x=-1` the left side is `1`. Thus, as an
**ordinary polynomial identity**, not just a pointwise identity,

\[
 P_p(X+1)-(X+1)P_p(X)
 =1-(X+1)^{p-1}+K_p(X^p-X).                                  \tag{5}
\]

The extra `K_p(X^p-X)` term is essential when the left side is not
reduced modulo `X^p-X`. Comparing coefficients of `X^(p-1)` in (5)
gives

\[
 [X^{p-2}]P_p=1,\qquad
 \deg P_p=\begin{cases}p-1,&K_p\ne0,\\p-2,&K_p=0.\end{cases}   \tag{6}
\]

The same coefficient also follows from `sum n n! = -1` by (4).
Kurepa's left-factorial hypothesis asserts `K_p != 0` for all odd
primes; see `/corpus/src/1312.7037/1312.7037.tex`, especially its
introduction and Remark 1. The possible `p-2` case must not be silently
excluded. Equation (5) with `P_p(0)=1` determines all values by the
recurrence, so exploiting the *entire* equation remains as hard as the
original image problem.

### Generating function and p-curvature

The ordinary generating polynomial `F_p(t)=sum_(n=0)^(p-1) n! t^n`
satisfies the exact differential equation

\[
 t^2F_p'(t)+(t-1)F_p(t)+1=0.                               \tag{7}
\]

The nominal coefficient of `t^p` vanishes in characteristic `p`. Put
`delta=t^2 d/dt` and `L=delta+(t-1)` on `F_p(t)`. The characteristic-`p`
operator identity `(delta+a)^p=delta^p+delta^(p-1)(a)+a^p` gives

\[
 \delta^p=0,\quad \delta^{p-1}(t-1)=-t^p,\quad L^p=-1.      \tag{8}
\]

For example, `delta^p(t^j)=j(j+1)...(j+p-1)t^(j+p)=0`;
`delta^p` is a derivation and kills `t`. Consequently `L` is invertible
with inverse `-L^(p-1)`, the homogeneous equation `LH=0` has no nonzero
rational solution, and `F_p=L^(p-1)(1)` is the unique rational solution
of `LF=-1`. Equivalently, this rank-one connection has nonzero
p-curvature `-1` relative to `delta`. This is an exact differential
statement about the **coefficient generating function**. Its values
`F_p(t)` are not the factorial values `P_p(n)`; (7)--(8) alone give no
factorial-image distribution.

## 2. Wilson reflection constrains the joint occupancy, not the marginal

Wilson gives, for every `0<=n<=q`,

\[
 f(n)f(q-n)=(-1)^{n+1}.                                      \tag{9}
\]

Let `r(a)=#{0<=n<=q:f(n)=a}`. Squaring (9) and reflecting the index
shows, for all nonzero `a`,

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                            \tag{10}
\]

For a generic four-element orbit `{a,-a,a^-1,-a^-1}`, it is therefore
impossible that exactly one of the four values is in `A_p`. This is a
true obstruction to a fully iid model of the residue-label occupancies:
independent Bernoulli occupancies of parameter `1-1/e` would assign such
an orbit asymptotic probability `4(1-1/e)e^-3>0`. It is **not** an
obstruction to the marginal Poisson law: section 4 constructs one.

As a finite application, reflection recovers the classical necessary
condition for a *socialist prime*. Suppose `p>=7` and `|A_p|=p-2`.
Among the `p` inputs the value 1 occurs at least at `0,1,q-1`, so the
entire excess multiplicity 2 is at 1. Exactly one nonzero value `a` is
missing, and every other nonzero value except 1 occurs once. Because
`-1` occurs at `q`, (10) rules out a generic four-orbit for the missing
value. Thus `a^2=-1`, necessarily `p=4t+1`, and the actual midpoint
`i=m!` satisfies `i^2=-1`; the missed value is `a=-i`.

There are `t` even and `t` odd left indices among the `m=2t` reflected
pairs. The pair at 0 accounts for `{1,-1}`, the pair at 1 accounts for
the other two 1s, and the midpoint accounts for `i`. The remaining
`t-1` even pairs and `t-1` odd pairs cover each generic four-orbit
exactly once. On such an orbit the involutions `x -> -x^-1` and
`x -> x^-1` are the two perfect matchings of a four-cycle; a perfect
cover uses two pairs of one parity, not one of each. Hence `t-1` is even
and `p==5 (mod 8)`. Consequently, for every `p>=7` outside that
congruence class, `|A_p|<=p-3`. This is a **constant** deficit, not a
linear one. Rokowska--Schinzel's condition and further restrictions are
reported in `/corpus/src/1310.6403/SocialistPrimes.tex`.

One can express the reflection through an actual lower-degree auxiliary
polynomial. Reduce `P_p(X)^2+P_p(-1-X)^2` modulo `X^p-X` to its
representative `U_p` of degree `<p`. It satisfies the polynomial identity
`U_p(X)=U_p(-1-X)`, hence

\[
 U_p(X)=G_p((X+1/2)^2),\qquad \deg G_p\le(p-1)/2,            \tag{11}
\]

and its value at `n` is `f(n)^2+f(n)^(-2)`. Its values encode the
four-element orbits, not the individual factorial fibers. A degree
bound of about `p/2` for this auxiliary polynomial does not by itself
control its image on the quadratic residues, nor does it give a
linear deficit for `A_p`.

## 3. Full symmetric monodromy does not imply the occupancy constant

We first prove a useful two-spike lemma.

**Lemma.** Let `p` be odd, `a!=b`, and `A,B` in `F_p^*` with
`A!=B` and `A!=-B`. For any `C` the polynomial

\[
 Q(X)=C-A(X-a)^{p-1}-B(X-b)^{p-1}                            \tag{12}
\]

has `p-2` simple critical points with pairwise different critical
values over `Fbar_p`: it is Morse of degree `p-1`.

*Proof.* An affine change of variable reduces to `a=0,b=1` (the
nonzero scaling has `(p-1)`st power 1). Set `n=p-2` and
`lambda=-B/A`. A critical point `x` is neither 0 nor 1 and satisfies

\[
 z^n=\lambda,\quad z=x/(x-1),\qquad
 Q(x)=C+\frac{B}{(z-1)^n}.                                    \tag{13}
\]

Conversely each of the `n` distinct roots of `z^n=lambda` gives a
critical point: `lambda!=1` rules out `z=1`. Now suppose distinct
critical points correspond to `z!=w` and have the same critical value.
Since `z^p=lambda z^2` and `w^p=lambda w^2`, equality in (13) gives

\[
 2\lambda zw-(\lambda+1)(z+w)+2=0.                            \tag{14}
\]

For example, this follows by factoring
`(lambda*z^2-1)(w-1)^2-(lambda*w^2-1)(z-1)^2`.
Put `u=z+w`, `v=zw`. Frobenius in (14), using
`u^p=lambda(u^2-2v)` and `v^p=lambda^2 v^2`, and eliminating `v`, gives

\[
 u(\lambda-1)(\lambda+1)(\lambda u-2)=0.                      \tag{15}
\]

The assumptions imply `lambda!=0,+1,-1`. If `u=0`, then `w=-z`,
contradicting `w^n=z^n=lambda` because `n` is odd. If `lambda*u=2`,
(14) gives `v=1/lambda^2`, so `(z-w)^2=u^2-4v=0`, again a
contradiction. Thus the critical values are distinct. The critical
points are simple since `n` is prime to `p`. □

A separable Morse polynomial of degree `d<p` has geometric monodromy
`S_d` over `Fbar_p(T)`: `Q(X)-T` is irreducible, each finite critical
value supplies a transposition, and these transpositions generate a
transitive group. One justification for generation is to quotient by
their normal closure: the resulting tame cover of `P^1` would be
ramified only at infinity, which is impossible nontrivially by
Riemann--Hurwitz. Thus the group is generated by transpositions and is
transitive. The arithmetic group is also `S_d`, as it lies between the
geometric group and `S_d`. More generally, for **any** nonconstant
polynomial of degree `d<p`, its splitting group embeds in `S_d`, so its
order is prime to `p` and the splitting cover is tame at every place.
This applies to the actual factorial interpolant in both alternatives of
(6): it has no nontrivial Artin--Schreier degree-`p` subextension in its
intrinsic splitting field over `F_p(T)`. The degree is large and varying,
but its intrinsic polynomial cover is not wildly ramified; this does
not exclude auxiliary Artin--Schreier constructions.

For the explicit Morse examples below, `d=p-1`, and the geometric genus
of the splitting cover is exactly

\[
 g=1+\frac{d!}{2}\left(\frac{d-3}{2}-\frac1d\right).          \tag{16}
\]

This explains one source of nonuniformity in a direct splitting-cover
Chebotarev estimate. For fixed `d` one expects the fixed-point fraction
`sum_(j=1)^d (-1)^(j-1)/j!`, but constants depending on `d` cannot be
suppressed when `d=p-1`.

**Explicit comparison with two matching top coefficients.** For every
prime `p>=11`, define

\[
 L_p(X)=2-4(X-2)^{p-1}+3(X-3)^{p-1},\qquad
 H_p(X)=\frac{X+1}{2}+1-(X+1)^{p-1}.                           \tag{17}
\]

Both have degree `p-1`, coefficients `-1` at `X^(p-1)` and `1` at
`X^(p-2)`, `Q(1)=1`, no zero in `F_p`, and geometric and arithmetic
monodromy `S_(p-1)`. The lemma applies to `L_p`, with `A=4,B=-3`.
For `H_p`, a critical point has `z=X+1` with `z^(p-2)=-1/2`, and
its critical value is `1+z`; these points and values are all distinct.
Nevertheless

\[
 L_p(F_p)=\{1,5,-2\},\qquad H_p(F_p)=F_p^*.                  \tag{18}
\]

On the original domain `1,...,p-1`, their image sizes are `3` and
`p-2`, respectively. The leading two coefficients in (17) equal the
factorial coefficients when `K_p=1`, but the examples are **not**
claimed to obey (5). In particular, the full symmetric group does not
control even the collision scale uniformly: `L_p` has `(p-2)(p-3)`
ordered off-diagonal equal-value pairs on `F_p`, whereas `H_p` has only
2.

The comparison can also match the **actual** leading two factorial
coefficients for any `K_p` outside `{0,-1}`, not merely `K_p=1`.
For `p>=13` and any `K in F_p^*` with `K!=-1`, put

\[
 a_0=-K^{-1},\quad \alpha=K/(K+1),\quad
 H_K(X)=\alpha(X-a_0)+K\,[1-(X-a_0)^{p-1}].                 \tag{19a}
\]

It has image `F_p^*`, `H_K(1)=1`, top coefficients `-K,1`, and is
Morse: at a critical point `z=X-a_0` satisfies
`z^(p-2)=-alpha/K`, and the critical value is `K+2 alpha z`. To get a
three-value comparison with the same top coefficients and `L_K(0)=
L_K(1)=1`, choose

\[
 A\notin\{0,K,K/2,-1,K+1\},\quad B=K-A,
\]

then choose `a` outside the at most five values
`0,1,-1/K,-1/A,(-1-B)/A`, and put `b=(-1-Aa)/B` and

\[
 L_K(X)=1+K-A(X-a)^{p-1}-B(X-b)^{p-1}.                      \tag{19b}
\]

These choices exist for `p>=13`; they ensure `a,b` are distinct and
outside `{0,1}`, `A,B` are nonzero and unequal, and `1+A,1+B` are
nonzero. The two-spike lemma applies, `L_K` has value set
`{1,1+A,1+B}`, and its coefficients at degrees `p-1,p-2` are `-K,1`.
Thus for every actual `K_p` outside `{0,-1}`, even its exact top two
coefficients, nonvanishing, the value at 1, and full `S_(p-1)` monodromy
are compatible with both images `3` and at least `p-2` on the positive
indices. The excluded cases are **not** ruled out by this statement;
section 4 handles their degree and coefficient jets without claiming
monodromy. `H_K(0)` need not equal the factorial value.

There is a second comparison preserving the two initial values and the
last Wilson value. For every `p>=7`,

\[
 L^*_p=2-3(X-2)^{p-1}+2(X+1)^{p-1},\quad
 H^*_p=X+1-X^{p-1}                                           \tag{19}
\]

are zero-free Morse degree-`p-1` polynomials with the same leading
coefficient `-1`, the same values `Q(0)=Q(1)=1`, `Q(-1)=-1`, and
images of sizes `3` and `p-1`. Moreover `L^*_p(-2)=1`. The value
`H^*_p(-2)` is generally *not* the factorial value, and the two
polynomials do not match the next coefficient. Section 4 shows how to
match arbitrarily many fixed boundary coefficients and values, at the
cost of not asserting any monodromy.

## 4. Same reflection, fixed coefficient jets, and quotient set; opposite images

**Theorem.** Fix integers `k>=2` and `b>=2`. For all sufficiently large
odd primes `p` there are maps `g_low,g_high:F_p -> F_p^*` with the
following properties. Write `P_g` for the degree-`<p` interpolant.

1. `g(n)=n!` for `0<=n<b`, at their reflected indices, and at `n=m`;
   and `g(n)g(q-n)=(-1)^(n+1)` for all `0<=n<=q`.
2. The first `b` Newton coefficients and the last `k` Newton coefficients
   of `P_g` are the corresponding derangement coefficients `D_j` in
   (1). The last-`k` condition is equivalent to the top `k` **monomial**
   coefficients matching `P_p`. In particular `deg P_g=deg P_p` even if
   `K_p=0`.
3. Their image sets `A(g)` satisfy `A(g)/A(g)=F_p^*`, while

\[
 |A(g_{\rm low})|\ll_{b,k}\sqrt p,\qquad
 |A(g_{\rm high})|=p-O_{b,k}(1).                             \tag{20}
\]

There also exists a sequence of such maps with
`|A(g)|/p -> 1-1/e` and, for every fixed `j>=0`,

\[
 \frac1p\#\{a\in F_p:\#g^{-1}(a)=j\}\longrightarrow\frac{e^{-1}}{j!}.
                                                                  \tag{21}
\]

The last two Newton statements are not additional assumptions: matching
the top `k` monomial coefficients makes the interpolants differ by a
polynomial of degree at most `p-k-1`; the Newton basis is triangular.
The first `b` Newton coefficients depend only on `g(0),...,g(b-1)`.

### 4a. A uniform moment-adjustment lemma

Reserve `L=3k` distinct pairs `(n_i,q-n_i)` with `b<=n_i<m`. On each
reserved pair, put `g(n_i)=u_i`, `g(q-n_i)=s_i/u_i`, where
`s_i=(-1)^(n_i+1)` and `u_i` ranges over `F_p^*`. All nonreserved
values, including the fixed midpoint, may be prescribed arbitrarily
subject to reflection. By (4), matching the top `k` monomial
coefficients amounts to solving, for arbitrary target `T in F_p^k`,

\[
 \sum_{i=1}^{L}\left(n_i^j u_i+(q-n_i)^j s_i/u_i\right)=T_j,
 \qquad 0\le j<k.                                           \tag{22}
\]

For all sufficiently large `p`, this system has a solution **for every
choice of `T`**. To prove it, use additive-character orthogonality.
For a nonzero Fourier vector `t=(t_0,...,t_(k-1))`, let
`h(X)=sum_j t_j X^j`. It is a nonzero polynomial of degree at most
`k-1`, so at most `h0=floor((k-1)/2)` of the disjoint pairs have both
`h(n_i)=h(q-n_i)=0`. Every other pair contributes a Kloosterman sum

\[
 \sum_{u\ne0}e_p(h(n_i)u+s_i h(q-n_i)/u),
\]

of magnitude at most `2 sqrt(p)` (if exactly one coefficient is zero,
the sum is `-1`). Thus the number of solutions of (22) is

\[
 \frac{(p-1)^L}{p^k}\left(1+O_k\left(p^k
 \left(\frac{2\sqrt p}{p-1}\right)^{L-h0}\right)\right)
 =\frac{(p-1)^L}{p^k}(1+O_k(p^{-1/2})),                     \tag{23}
\]

uniformly in the target. This is positive for sufficiently large `p`.
We use the standard Weil bound for Kloosterman sums; the finite examples
in the accompanying Python script search directly and do not prove (23).

### 4b. Small image despite `A/A=F_p^*`

Let `g` be a primitive root of `F_p^*`, and `h=ceil(sqrt(q))`. Define
`B_0` using exponents

\[
 \{0,1,...,h-1\}\ \cup\ \{0,h,2h,...,\lceil(q-1)/h\rceil h\}
 \pmod q.
\]

Then `|B_0|=O(sqrt(p))` and `B_0/B_0=F_p^*`: for every
`0<=r<q`, write `r=jh-i` with `j=ceil(r/h)` and `0<=i<h`.
Choose separate nonreserved pairs and put each element of `B_0` in one
of them. Put `1` in all remaining free left-hand positions, with the
right-hand values forced by reflection. Add the fixed factorial pairs
and the actual midpoint. The image still has size `O(sqrt(p)+b)` and
contains `B_0`. Finally solve (22) on the reserved pairs; this adds at
most `2L` image values without removing any of `B_0`. This proves the
first bound in (20), together with the quotient property.

### 4c. Almost full image

The group generated by `a -> -a` and `a -> a^-1` partitions `F_p^*`
into four-element orbits except for at most four exceptional elements.
On any generic orbit, either of the two involutions `a -> -a^-1` and
`a -> a^-1` gives a perfect matching of the orbit into two pairs. The
former is the reflection rule for even left indices, the latter for odd
ones. After excluding the `b` fixed and `L` reserved pairs, let `E,O`
be the numbers of remaining even and odd left indices. We can cover at
least `min(g,floor(E/2)+floor(O/2))` of the `g` generic orbits by
assigning their two edges to available indices of the corresponding
parity. Since `E+O=m-b-L` and `g<=m/2`, only `O(b+L+1)` orbits
are lost. Complete all other free pairs arbitrarily and solve (22) on
the reserves. The already covered labels remain covered, so the image
has `p-O(b+k)` elements. Any subset of `F_p^*` larger than `(p-1)/2`
has quotient set all of `F_p^*`, by intersecting it with each of its
multiplicative translates. This proves the second part of (20).

### 4d. Reflected Poisson model

Instead let each nonfixed, nonreserved left value be an independent
uniform `u in F_p^*`, and force its reflected partner. For every label
`a` except the `O(b+k)` fixed labels and at most four labels satisfying
`a^2=+1` or `-1`, its multiplicity is
`Binomial(m-b-L,2/(p-1))`: each pair hits `a` with probability
`2/(p-1)` and cannot hit it twice. Thus the expected number `N_j` of
labels of multiplicity `j` satisfies `E N_j/p -> e^-1/j!`. Changing one
independent pair affects at most four labels, so Efron--Stein gives
`Var(N_j)=O(p)` for each `j`. Chebyshev yields convergence in
probability. Solving (22) afterwards changes only the `2L` reserved
inputs, hence changes every `N_j` by at most `4L`. The same convergence
therefore holds after exact moment matching. A diagonal choice produces
one deterministic sequence satisfying (21) for all fixed `j`; its
support density is `1-1/e`, and eventually it is larger than `q/2`, so
its quotient set is all of `F_p^*`.

These constructions satisfy Wilson reflection and the listed coefficient
and quotient constraints. They do **not** in general satisfy
`g(n+1)=(n+1)g(n)` for every `0<=n<p-1`, nor all the short-gap
factorial constraints. Hence they are not counterexamples to the Erdős
claim. They prove only that the listed partial information, even with
Poisson-compatible examples, does not decide that claim.

## 5. What degree bounds actually imply

The complete factorial recurrence does imply `A_p/A_p=F_p^*`, because
`f(n)/f(n-1)=n` for `1<=n<p`. Thus `|A_p|>=sqrt(p-1)`; this is a
**sublinear lower bound on the support**, not a linear deficit.

Also, for each gap `1<=h<p`, the equality `f(n+h)=f(n)` is
`prod_(i=1)^h(n+i)=1`, a degree-`h` equation. It implies every single
fiber has size `O(p^(2/3))`: for a cutoff `H`, at most
`ceil(p/(H+1))` fiber indices have no other fiber index within distance
`H`, and at most `H(H+1)` are nonisolated, since there are at most
`sum_(h<=H)h` short-gap pairs. Take `H~p^(1/3)`. This is a
**sublinear upper bound on one multiplicity**, not a proof that a
positive fraction of field elements is missed.

For comparison, the general Wan value-set bound quoted in
`/corpus/src/1210.8119/1210.8119.tex`, equation `Wan's bound`, says that
a nonpermutation of degree `d` over `F_p` misses at least
`ceil((p-1)/d)` values. When `1<<d=o(p)` this lower bound can grow but
is still `o(p)`; for the actual degree `p-1` it guarantees only one
missing value (two if `d=p-2`). Neither degree bounds nor maximal
monodromy give a Poisson or linear-deficit claim without further uniform
arithmetic information.

## 6. Corpus, finite checks, and limits

* `/corpus/src/2011.07582/OnFactorialsModp.tex` states the stronger
  factorial Poisson-occupancy conjecture and distinguishes it from the
  random-map average. `/corpus/src/2204.01153/2204.01153.tex` gives the
  cited factorial lower bounds and explains the `1-1/e` question.
* `/corpus/src/1306.1744/1306.1744.tex` proves an **average over
  polynomial families**, with degree dependence explicitly retained; it
  is not a theorem for this single degree-`p-1` interpolant.
* SageMath 10.9 and PARI/GP are installed. Running
  `sage Submission/check_interpolation_monodromy_478.sage 1000` checks
  interpolation, the difference and reflection identities, and both
  pairs of explicit Morse examples for all 167 odd primes below 1000;
  it checks the Newton, generating-function and operator identities for
  `p<80`, and 235 variable-leading-coefficient examples. The factorial interpolant is
  non-Morse only at `p=7` in that finite range. At `p=7`,
  `P_7=X^6+X^5+5X^4+1` and
  `P_7'=6X^3(X+1)^2`. Finite data do not establish a general Morse or
  symmetric-monodromy theorem for the factorial polynomial.
* `python Submission/check_interpolation_models_478.py` constructs
  explicit sample models at `p=1009`, matching the first three factorial
  values, reflection, the top two coefficients and the full quotient set.
  It reports support sizes 130 and 991 for the low/high constructions;
  20 reflected, coefficient-matched random samples have mean support
  632.15, compared with `(1-1/e)*1009≈637.81`. These finite samples are
  consistency checks, not evidence sufficient to prove a limit.
