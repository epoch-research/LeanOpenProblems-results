# Ordinary-carry resonance for masked reciprocal-slope graphs

## Conclusions

The assertions below are proofs of limitations of particular graph-template
arguments, not a solution or disproof of Erdős 66.  Representations are
ordered.  There are three distinct conclusions.

* The reciprocal-slope field convolution and the triangular carry smoothing
  have the estimates stated below, but the latter is automatically an
  estimate for a **labeled multiset** of translated graphs.  Distinct
  translated graphs can intersect.  It is a separate problem to transfer
  the uniform estimate to their Boolean union.
* Even when the translated graph **labels** satisfy the triangular carry
  estimate, a smooth high-digit mask of their Boolean union can have the
  correct square-root prefix profile but order-`log p` variations in its
  ordinary convolution.  This is an asymptotic construction, not merely a
  failure to prove an estimate.  The nonzero Fourier frequency can be the
  fixed frequency 2; for the unshifted graphs it can be 1.
* A Boolean prefix contained in only polylogarithmically many quadratic
  graphs cannot be nested to form an Erdős-66 set, even with arbitrary
  graph masks.  The obstruction occurs already in the first `p` integers
  of a length-`p²` template.  Patching the old prefix separately is not
  excluded, but requires new old/new cross-convolution estimates.

The construction below is for every sufficiently large odd prime `p` and
for any fixed `c>0`.  Thus it covers the requested regime
`s² ~ (c/π) log(p²)`; allowing the field to be still larger does not make
the claimed nonzero-frequency cancellation valid.  Section 1 separately
states the field calculation over arbitrary odd prime powers.  Nothing here
identifies additive characters of a non-prime field with ordinary cyclic
characters of `Z/qZ`.

## 1. Field formula and the actual size condition

Let `q` be odd, `I ⊂ F_q`, `|I|=s`, and `D=|I+I|`.  Suppose
`d_i=α+i` and `H_h=2α+h` are nonzero for `i∈I, h∈I+I`.  Write
`χ` for the quadratic character, `χ(0)=0`, and set

\[
 f_i=\chi(d_i),\qquad C_h=\sum_{i+j=h}f_if_j,
 \qquad G_i=\{(x,x^2/d_i):x\in F_q^*\}.
\]

The `G_i` are disjoint.  Let `R(u,v)` count ordered field sums from their
union.  For `(u,v) ≠ (0,0)`, exactly,

\[
 R(u,v)=s^2+\sum_{h\in I+I}C_h\chi(H_hv-u^2)
 -2s\,{\bf1}_{u\ne0,\,v\ne0,\,u^2/v\in\alpha+I},       \tag{1}
\]

whereas `R(0,0)=0`.  To see this, the full-domain graph-pair equation has
leading coefficient `d_i+d_j` and discriminant
`4 d_i d_j ((d_i+d_j)v-u²)`.  Each removed root `x=0` or `u-x=0`, when it
exists at a nonzero target, fixes one label and leaves the other free;
there are `s` of each.  In particular

\[
 |R(u,v)-s^2|\le \|C\|_1+2s \quad((u,v)\ne0).        \tag{2}
\]

For independent random signs indexed by `I`,
`E sum_h C_h² = 2s²-s` in odd characteristic.  Hence some signs satisfy

\[
 \|C\|_1\le\sqrt{D(2s^2-s)}.                            \tag{3}
\]

Every prescribed sign pattern can be realized by a suitable `α` whenever

\[
 \frac q{2^s}-\frac{s}{2}\sqrt q-s-D>0.                 \tag{4}
\]

Indeed, expand `2^{-s} prod_i (1+f_i χ(α+i))`.  Nonempty products are
characters of squarefree products of distinct linear factors; the Weil
bound gives the displayed error.  Remove the roots and the `D` forbidden
values with `H_h=0`.  In particular (4) holds whenever `s²` is a fixed
positive multiple of `log q`, for all sufficiently large `q`.  It does
**not** require an upper bound on `q` in terms of `s`.

For any odd prime power `q=p^d`, one can take an additive small-doubling
set `I` of any prescribed size `s=Θ(sqrt(log q))` with `D≤3s`: use an
`F_p`-subspace plus an initial segment, and possibly part of the next
coset, in one further basis direction.  Thus (2)--(4) really do apply to
arbitrary large odd fields.  In small characteristic, the symbols
`0,1,...,s-1` are not necessarily distinct field elements; a small-doubling
set, not an illicit long arithmetic progression, is needed.

Odd characteristic is essential here.  In `F_{2^d}`, the graph
`y=x²/d` is additive: for any `u≠0`, its self-convolution at
`(u,u²/d)` has `q-2` representations after excluding zero abscissas.
Thus a union of such graphs has a spike `≥q-2≫s²` when `s²=Θ(log q)`;
there is no analogue of the claimed flatness for this graph family in
characteristic two.

## 2. Fourier completion: the `b ≠ 0` term

Let `ψ` be a nontrivial additive character of `F_q`.  For `b∈F_q`, define

\[
 S_b(u,v)=\sum_{i,j\in I}\ \sum_{\substack{x,\,u-x\ne0\\
 x^2/d_i+(u-x)^2/d_j=v}}\psi(bx^2/d_i).                 \tag{5}
\]

This is the Fourier transform of the distribution of the **first high
coordinate** among the graph-pair representations, not the Fourier
transform of the already-aggregated count `R`.  Let `S_b^full` include
zero abscissas.  Completing the equation gives the exact identity

\[
 S_b^{\rm full}(u,v)=\frac1q\sum_{i,j}\sum_{t\in F_q}
 \psi\!\left(t\left(\frac{u^2}{d_j}-v\right)\right)
 \mathcal G\!\left(\frac{t+b}{d_i}+\frac t{d_j},
                   -\frac{2tu}{d_j}\right),             \tag{6}
\]

where

\[
 \mathcal G(A,B)=\sum_{x\in F_q}\psi(Ax^2+Bx)=
 \begin{cases}
  \chi(A)\mathcal G(1,0)\psi(-B^2/(4A)),&A\ne0,\\
  q,&A=B=0,\\
  0,&A=0,\ B\ne0,
 \end{cases}\qquad |\mathcal G(1,0)|=\sqrt q.           \tag{7}
\]

For a nonzero target, omitting the zero abscissas changes (6) by at most
`2s`; in fact the correction is
`-s(1+ψ(bv))` exactly when `u,v≠0` and `u²/v∈α+I`, and zero otherwise.
At the origin, subtract `s²`.

The degenerate value in (6) is

\[
 t_*=-\frac{b d_j}{d_i+d_j}.                             \tag{8}
\]

For `b≠0` and `u=0`, **both** coefficients `A` and `B` vanish at `t_*`,
so the inner sum is `q`, not `O(sqrt(q))`.  Its contribution is
`ψ(bv d_j/(d_i+d_j))`.  When `u≠0`, the same degenerate quadratic has a
nonzero linear coefficient and contributes zero.  Applying the quadratic
Gauss bound to every term of (6), or treating `b≠0` as the `b=0` sign
convolution, is therefore invalid.  Even the triangle inequality applied
correctly to the nondegenerate terms gives only `O(s² sqrt(q))`, worse
than the trivial `2s²` root bound.

For the prime-field interval `I={0,...,s-1}` and `v=2w≠0`, (5) has the
more explicit exact expression

\[
 \begin{aligned}
 S_b(0,2w)=e_p(bw)\sum_{h=0}^{2s-2}\Big[&
   \sum_{i+j=h}e_p\!\left(\frac{b(j-i)w}{H_h}\right)\\[-2pt]
  &+\chi(2w)\chi(H_h)
   \sum_{i+j=h} f_if_j
      e_p\!\left(\frac{b(j-i)w}{H_h}\right)\Big].          \tag{9}
 \end{aligned}
\]

At `b=0` the second line is controlled by `||C||_1`.  At `b≠0` it is a
*twisted* autocorrelation, and the first line is also present.  The
untwisted bound gives no uniform saving for these sums.

For example, if `g` is a high-digit mask over `F_p` and an ordinary carry
restriction is imposed, write its corresponding function of the first high
coordinate as `h_v`.  Fourier completion is exactly

\[
 \sum_{\text{graph-pair roots}}h_v(y_1)
 =\frac1p\sum_{b\in F_p}\widehat h_v(b)S_b(u,v).        \tag{10}
\]

The `b=0` term alone cannot be substituted for the right side.  Sections
4--5 construct nonzero `b` with `|S_b|=(1-o(1))s²`, including a fixed low
frequency and `s² ≍ log p`.

## 3. What the triangular carry estimate actually proves

Now take `q=p` prime, `I={0,...,s-1}`, and let `R_0,R_1` split the base
field count by whether the integer low digits sum to `u` or `u+p`.
Translate the high digit by each `β=0,...,K-1`, and count graph labels with
multiplicity.  With `w(d)=#{(β,γ):β+γ=d}`,

\[
 Q^{\rm lab}(u,v)=\sum_d w(d)R_0(u,v-d)
                 +\sum_d w(d)R_1(u,v-d-1).              \tag{11}
\]

The kernel is triangular, `sum_d w(d)=K²`, `max w=K`, and
`TV(w)=2K`.  For each base graph pair and each fixed carry there are at
most two roots, so `max R_1≤2s²`.  Combining (2), summation by parts, and
the possible exceptional field origin gives, when `2K<p`,

\[
 \boxed{\max_{u,v}|Q^{\rm lab}(u,v)-K^2s^2|
 \le K^2(\|C\|_1+2s)+5Ks^2.}                            \tag{12}
\]

Thus the labeled cyclic count is `(1+o(1))K²s²` if `s,K→∞` and
`||C||_1=O(s^{3/2})`.  Equation (12) really includes the ordinary low
carry.  It does **not** automatically hold for the set union: graphs of
unequal curvatures and different translations can meet in up to two
points.  Summing labels counts an intersection more than once.  For the
concrete choices `p=101`, `s=5`, `K=3`, `α=3`, the 1,500 labeled points
contain only 1,432 distinct points; at cyclic target 5983 the labeled
count is 264 and the Boolean-union count is 210.  The counterexample below
avoids all such collisions at its two specified targets, so its Boolean
counts are nevertheless exact there.  No global cyclic flatness of that
Boolean union is asserted.

## 4. A simultaneous resonance lemma

Fix `c>0`, let `p` tend through odd primes, and put

\[
 s=\left\lfloor\sqrt{(c/\pi)\log(p^2)}\right\rfloor,\quad
 K=\max(2,\lfloor s^{1/4}\rfloor),\quad D=2s-1.          \tag{13}
\]

There are signs `f_i`, an `α∈F_p`, and `H_h=2α+h≠0` with
`χ(α+i)=f_i`, `||C||_1≤2s^{3/2}`, having the following additional
property.  Put

\[
 \lambda_h=(2H_h)^{-1},\qquad
 \eta=\frac1{20s^2(K+1)}.                                \tag{14}
\]

For every fixed `a>0` and every `t∈[a,1/2-a]`, there are
`p^{1-o(1)}` integers `w∈[0,p)` such that

\[
 |w/p-t|\le 1/s,\qquad
 \|\lambda_h/p\|\le\eta,\quad
 \|w\lambda_h/p\|\le\eta \quad(0\le h<D).               \tag{15}
\]

Here field elements in the norms are represented by integers modulo `p`,
`||x||` is distance to the nearest integer, and the `o(1)` is uniform in
`t`.  In addition, any specified `p^{o(1)}` forbidden `w`'s may be avoided.
The same `α` works for all `t`.

### Proof

First choose signs satisfying (3), which here gives `||C||_1≤2s^{3/2}`.
Let

\[
 N=\left\lceil20(D+1)\eta^{-2}\right\rceil,\quad
 F_N(z)=\frac1N\left|\sum_{j=0}^{N-1}e^{2\pi ijz}\right|^2.
\]

Then `F_N≥0`, its mean is 1, its Fourier frequencies have absolute value
less than `N`, its Fourier coefficients have `l1` norm `N`, and
`F_N(z)≤1/(4N||z||²)` away from zero.  Under (13),
`N=s^{O(1)}` and `2^s N^D=p^{o(1)}`.

Let `I_f(α)=2^{-s} prod_i(1+f_i χ(α+i))`, excluding all poles
`H_h=0`.  For every subset `J⊂{0,...,D-1}`,

\[
 \sum_{\alpha\notin\{H_h=0\}}I_f(\alpha)
       \prod_{h\in J}F_N(\lambda_h(\alpha)/p)
 =\frac p{2^s}+O\!\left(s\sqrt p\,N^{|J|}\right).      \tag{16}
\]

For (16), expand the signs and the Fejér kernels.  A nonzero Fourier
combination of the `λ_h(α)` is a rational function with a nonzero simple
pole, so it is not an Artin--Schreier function.  The Weil bound for the
resulting mixed multiplicative/additive character sum is `O(s sqrt(p))`;
for zero Fourier frequency use the usual squarefree character-sum bound.
The `N^{|J|}` factor is the product of the Fourier `l1` norms.  Excluding
poles costs at most the same error.

The total Fejér weight of sign-correct `α` is `p/2^s+o(p/2^s)`.  If a
particular `||λ_h/p||>η`, its weight is at most `(4Nη²)^{-1}` times the
product with that factor omitted.  Using (16), the total weight of such
bad `α` is less than half the total.  Since each weight is at most
`N^D`, there are at least `p/(C 2^s N^D)=p^{1-o(1)}` good `α`.

Discard also every `α` satisfying a nontrivial relation

\[
 \ell_0+\sum_{h=0}^{D-1}\ell_h\lambda_h(\alpha)=0,
 \qquad |\ell_h|\le N.                                  \tag{17}
\]

For a fixed nonzero integer vector, multiplication by `prod_h H_h`
produces a nonzero polynomial of degree at most `D`: use its leading
coefficient if `ℓ_0≠0`, or evaluate at a pole with `ℓ_h≠0` otherwise.
There are at most `D(2N+1)^{D+1}=p^{o(1)}` discarded values.  Also
discard the `p^{o(1)}` exceptional values specified in the next section,
which guarantee that a single binary mask of the high digit suffices.
Hence one `α` remains.

For this `α`, expand the Fourier series of

\[
 F_N(w/p-t)\prod_hF_N(w\lambda_h/p).
\]

Summing over `w∈F_p` gives exactly `p`, because (17) excludes every
nonconstant frequency.  The same is true if any one factor is omitted.
The contribution of `|w/p-t|>1/s` or any `||wλ_h/p||>η` is at most

\[
 p\left(\frac{s^2}{4N}+\frac D{4N\eta^2}\right)<p/2.
\]

Every remaining summand is at most `N^{D+1}`.  Consequently there are at
least `p/(2N^{D+1})=p^{1-o(1)}` good `w`, and removing `p^{o(1)}`
additional values still leaves one.  This proves the lemma.

## 5. Smooth square-root masks and actual ordinary counts

For the `α` above, let

\[
 B=\bigcup_{0\le i<s,\ 0\le\beta<K}
 \{x+p\langle x^2/d_i+\beta\rangle_p:1\le x<p\}.         \tag{18}
\]

Set `a_i=d_i^{-1}`.  Exclude from the choices of `w` in (15) the at most
`s³K³` values

\[
 2w=(a_i+a_k)\frac{\gamma-\beta}{a_i-a_j}+\beta+\delta,
 \quad i\ne j,\quad 0\le\beta,\gamma,\delta<K.          \tag{19}
\]

If a graph point in a field representation of `(0,2w)` had two labels,
then their intersection would fix `x²=(γ-β)/(a_i-a_j)`, and its partner
at `-x` would force (19).  Therefore, outside (19), **every graph point
participating at this target has exactly one label**, even though other
points of the union may overlap.

We also arrange that no high ordinate participates too often.  For a
label pair `L=(i,j,β,γ)`, its first ordinate is the affine function

\[
 Y_L(w)=\frac{2d_j}{d_i+d_j}w+
        \frac{d_i\beta-d_j\gamma}{d_i+d_j}.               \tag{19a}
\]

Exclude `O(s^4+s^2K^4)=p^{o(1)}` values of `α` as follows.  For distinct
ordered pairs `i≠j`, the slopes `2d_j/(d_i+d_j)` are distinct: equality
of two slopes is a nonzero linear polynomial condition in `α`, unless
the ordered pairs coincide.  For a fixed off-diagonal `(i,j)`, distinct
`(β,γ)` have distinct intercepts, again apart from the roots of nonzero
linear polynomials.  These exclusions can be included when choosing `α`
in Section 4.  The diagonal slopes all equal 1, and for `i=j` the
intercept is `(β-γ)/2`; each such affine function is repeated at most
`sK` times.

For the chosen `α`, exclude the at most `s^4K^4=p^{o(1)}` values of `w`
at which two *different* affine functions in (19a) agree.  Thus, at each
remaining `w`, any fixed first high ordinate is realized by at most `sK`
label pairs and hence by at most `2sK` ordered graph-pair roots.  This
extra exclusion is compatible with the `p^{1-o(1)}` good choices in (15).

For a labeled pair `(i,β),(j,γ)`, its field equation at `(0,2w)` is

\[
 x^2=(2w-\beta-\gamma)\frac{d_i d_j}{H_{i+j}}.           \tag{20}
\]

It has `1+χ(2w-β-γ)f_i f_j χ(H_{i+j})` nonzero roots.  Hence, uniformly
in `β,γ`,

\[
 \sum_{i,j}\#\text{roots of (20)}
 =s^2+O(s^{3/2}).                                        \tag{21}
\]

Moreover every such root has high coordinates

\[
 \begin{aligned}
 y_1&=w+(\beta-\gamma)/2
        +(j-i)(2w-\beta-\gamma)\lambda_{i+j},\\
 y_2&=w+(\gamma-\beta)/2
        -(j-i)(2w-\beta-\gamma)\lambda_{i+j},            \tag{22}
 \end{aligned}
\]

as field elements.  By (15), the last term has centered absolute value
`O(p/s)`.  Since `w/p` lies away from 0 and `1/2`, (22) has an important
ordinary-integer consequence:

* if `β≡γ (mod 2)`, both `y_i/p=t+O(1/s)` and their **integer** sum is
  `2w`;
* if `β` and `γ` have opposite parity, both `y_i/p=t+1/2+O(1/s)` and
  their integer sum is `2w+p`.

The integer low digits are `x` and `p-x`, whose sum is `p`.  Thus at

\[
 n=p(2w+1)<p^2,                                         \tag{23}
\]

exactly the equal-parity translation pairs contribute.  Their number is

\[
 m_K=\lceil K/2\rceil^2+\lfloor K/2\rfloor^2
     =(K^2+O(1))/2.                                     \tag{24}
\]

This proves the following quantitative statement.  For any nonnegative
high-digit weight `g` continuous near `t`, the weighted ordinary
convolution at (23), with the Boolean union (18), is

\[
 r_{B,g}(n)=m_K\bigl(s^2+O(s^{3/2})\bigr)
             \bigl(g(t)^2+o(1)\bigr),                    \tag{25}
\]

where for a sequence of weights the `o(1)` is replaced by their modulus of
continuity on an `O(1/s)` neighborhood.  All graph intersections at this
particular target have already been excluded by (19).  For `K=1`, (15)
and (9) additionally give

\[
 S_1(0,2w)=e_p(w)\bigl(s^2+O(s^{3/2})\bigr).             \tag{26}
\]

For the translated family, let `S_2^tr` denote the analogous field sum
weighted by `e_p(2y_1)`.  The equal- and opposite-parity branches have
the same phase after doubling, so

\[
 S_2^{\rm tr}(0,2w)=e_p(2w)K^2\bigl(s^2+O(s^{3/2})\bigr). \tag{26a}
\]

By (19), this is both the labeled and the actual Boolean-union sum at
this target.  Thus neither the carry kernel nor the sign autocorrelation
supplies an `o(main)` bound for all nonzero modes.

### Boolean example with the required macroscopic density

Independently for each high digit `y∈{0,...,p-1}`, choose a Bernoulli
variable `Z_y` with success probability

\[
 g_K(y/p)=\frac1{\sqrt{1+K^2y/p}}.                       \tag{27}
\]

Retain **all** points of (18) with high digit `y` exactly when `Z_y=1`.
Thus each realization is a Boolean mask depending only on the high
coordinate, not an independently thinned set of graph points.  There are
realizations `A_p⊂B` such that

\[
 \sup_{0\le\theta\le1}\left|
 \frac{|A_p\cap[0,\theta p^2)|}{sp}-2\sqrt\theta\right|\longrightarrow0,
                                                                  \tag{28}
\]

and for two integers

\[
 \frac{n_1}{p^2}\to\frac14,\quad \frac{n_2}{p^2}\to\frac34,\qquad
 \frac{r_{A_p}(n_1)}{s^2}\to4,\quad
 \frac{r_{A_p}(n_2)}{s^2}\to\frac43.                    \tag{29}
\]

Thus the mass in (28) is the necessary Erdős-66 square-root mass for
coefficient `c`, while

\[
 \frac{r_{A_p}(n_1)}{c\log n_1}\to\frac4\pi,\qquad
 \frac{r_{A_p}(n_2)}{c\log n_2}\to\frac4{3\pi}.         \tag{30}
\]

In particular the mask does **not** yield ordinary near-flat convolution.
This shows failure for a natural smoothly varying mask and suitable
flat-sign dictionaries, not impossibility of all adaptive masks.

Proof of (28)--(29).  Choose the two `w`'s using (15), (19), and the
additional exclusions below (19a), with `t=1/8,3/8`.  On either compact
high-digit neighborhood, `g'_K(t)/g_K(t)=-K²/(2(1+K²t))=O(1)` uniformly
in `K`.  Therefore the weighted count (25) has relative error
`O(s^{-1/2})`.  The Bernoulli expectation agrees with that weighted count
except when the two high digits coincide; there are at most `2sK=o(s²)`
such ordered representations.  Consequently

\[
 \mathbb E r_{A_p}(n_t)
 =\frac{m_Ks^2}{1+K^2t}(1+O(s^{-1/2}))
 \sim\frac{s^2}{2t}.                                   \tag{31}
\]

For a fixed target, the possible high-digit pairs form the matching
`y ↔ 2w-y`.  Distinct unordered high-digit pairs use disjoint Bernoulli
variables.  By the exclusion below (19a), each such pair carries at most
`4sK` ordered representations.  Hence

\[
 \operatorname{Var}r_{A_p}(n_t)
 \le4sK\,\mathbb E r_{A_p}(n_t)=O(s^3K)=o(s^4).          \tag{31a}
\]

Chebyshev gives (29) simultaneously with probability tending to one.

For the mass, one graph has `Y+O(sqrt(p) log p)` points with high digit
below `Y`, uniformly in its slope and offset, by completion of a quadratic
character interval sum.  Two distinct translated graphs intersect in at
most two points, so the total collision correction is `O(s²K²)`.
Summation by parts for the monotone weight (27) gives, uniformly in `θ`,

\[
 \mathbb E|A_p\cap[0,\theta p^2)|
 =sKp\int_0^\theta\frac{dt}{\sqrt{1+K^2t}}
  +O(sK\sqrt p\log p+s^2K^2+sK)
 =2sp\sqrt\theta+o(sp).                                \tag{32}
\]

Let `m_y` be the number of distinct points of `B` in the high-digit
fiber `y`.  Every quadratic graph contributes at most two, so
`m_y≤2sK`.  At whole high-digit boundaries, the centered prefix counts are
a martingale in the independent `Z_y`, with total variance at most
`(2sK) E|A_p|=O(s²Kp)`.  Kolmogorov's maximal inequality gives a maximum
error `o(sp)` with probability tending to one because `K/p→0`.  Stopping
inside one fiber costs at most `2sK=o(sp)`.  Intersecting this event with
the two Chebyshev events proves the existence of `A_p`.  The choices can
be made deterministic by finite search: choose the signs, `α`, and the
two `w`'s lexicographically subject to the displayed conditions, then
choose the first binary high-digit mask whose errors in (28) and (29) are
at most `s^{-1/8}`.  The above bounds make such a mask available for all
large `p`.  This search is not claimed to be efficient or all-scale
compatible.

A hard high-digit interval restriction can fail even more visibly.  In
the same construction let `B_J` retain only `1/4≤y/p≤3/4`.  At the two
resonant targets,

\[
 r_{B_J}(n_1)=0,\qquad
 r_{B_J}(n_2)=m_K\bigl(s^2+O(s^{3/2})\bigr).             \tag{33}
\]

The opposite-parity roots are irrelevant to these ordinary targets: they
sum to `n_i+p²`, not `n_i`.

## 6. Exact graph-template nesting is impossible at these sizes

Let `q` be any prime power, encode field coordinates by arbitrary
bijections as `code(x)+q code(y)`, and let `S_q` be a union of `T_q`
graphs `y=P_h(x)` with nonconstant degree at most `d`.  The first `q`
integers have one fixed high coordinate, so

\[
 |S_q\cap[0,q)|\le dT_q.                                \tag{34}
\]

For genuine quadratic graphs, the same bound with `d=2` survives any
invertible affine `F_q`-linear mixing of the two coordinates before
encoding: the inverse image of the first high-digit fiber is an affine
line, and substituting `y=P_h(x)` gives a nonconstant polynomial of
degree at most two.

If a single set `A` satisfied `r_A(n)∼c log n` and, along unbounded
`q`, its entire prefix `A∩[0,q²)` were contained in `S_q`, then

\[
 (c+o(1))q\log q=\sum_{n<q}r_A(n)
 \le |A\cap[0,q)|^2\le d^2T_q^2.                       \tag{35}
\]

Consequently `T_q≥(sqrt(c)/d+o(1)) sqrt(q log q)`.  For quadratic
graphs and the proposed `T_q=sK=polylog(q)`, this is impossible.  In
fact if `T_q=o(sqrt(q))`, all but `o(q)` integers below `q` have zero
representations, regardless of the masks.  This proves an all-scale
obstruction for **any exact nested prefix made from these sparse graph
families**, not only the particular signs or the masks in Section 5.

The uniform error in (28) is measured relative to `sp`; it is far too
large to control the shrinking fraction `θ=1/p`, where (34) applies.
Adding an old prefix outside the graphs can fix this microscopic mass at
an edit cost `O(sqrt(p log p))=o(sp)`, so (34) alone does not exclude
patched constructions.  Such points are not governed by (1), (12), or
(25).  For a frozen prefix `C=A∩[0,M)` and next-block digits `D`, the
missing simultaneous Boolean extension constraint is exactly

\[
 r_A(M+t)=r_C(M+t)+2\sum_{\substack{b\in C\\b\le t}}1_D(t-b)
 \qquad(0\le t<M).                                      \tag{36}
\]

Even an old patch small relative to a full graph block can have a large
cross-count: if `G⊂[1,M)` and `C` contains `{M-g:g∈G}`, then appending
`iM+G`, for any `i≥1`, forces `r_A((i+1)M)≥2|G|`.  The more robust
construction in `PrefixResonance.md` also preserves the necessary coarse
old-prefix mass while producing such a spike.  In particular, none of
these results is a general nonexistence theorem for Erdős 66.

## 7. Finite check

A concrete interval-mask example is
`p=1000003`, `s=K=2`, `α=565255`, `w_1=134340`, `w_2=365661`.
The two curvatures are `3632` and `50648`.  The sign sequence is `(1,-1)`
with `||C||_1=4`, and neither `w_i` is a collision value (19).  For the
Boolean union (18) restricted to
`1/4≤y/p≤3/4`, direct root enumeration gives

\[
 r(p(2w_1+1))=0,\qquad r(p(2w_2+1))=4.
\]

`check_high_digit_resonance.py` verifies this example, the discriminant and
zero-root formula, the carry identity and bound, the nonzero-frequency
formula, and the collision exclusion on small finite fields.  These checks
are sanity checks; the asymptotic proof is Sections 1--6.
