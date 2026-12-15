# Erdős 478: Costas structure, an unconditional bound, and obstructions

## Scope and notation

The original limit is **not proved or disproved** here. In particular, none
of the countermodels below satisfies *all* of the properties of the actual
factorial word. They show exactly which proposed reductions are insufficient.

For an odd prime `p`, put `m=p-1=2t`, choose a primitive root `g`, and write

\[
 v_i=\log_g i\in\mathbb Z/m\mathbb Z,\qquad
 S_n=\sum_{i=1}^n v_i=\log_g(n!),\qquad S_0=0.
\]

Let `r(a)=#{1<=n<=m : S_n=a}` and `C_j=\sum_a binom(r(a),j)`.
The index set has `m` points, and normalization by `p` or by `m` gives the
same limiting proportion. In the real factorial case:

* `v` is a permutation, `v_1=0`, and `v_{m+1-i}=v_i+t`.
* `S_m=t` and the exact Wilson relation is
  `S_{m-n}+S_n=(n+1)t (mod 2t)`, for `0<=n<=m`.
* At every `h=1,...,m-1`, the differences
  `Delta_h(i)=v_{i+h}-v_i` (`1<=i<=m-h`) are distinct.

Indeed, `g^Delta_h(i)=(i+h)/i=1+h/i` in `F_p`, and `h` and `i` are nonzero.
More strongly, on the **entire** field, the ratio for `i != 0,-h` is a
bijection onto `F_p^* \ {1}`. Consequently, for every nontrivial multiplicative
character, extended by `chi(0)=0`,

\[
 \sum_{i\in\mathbb F_p}\chi(i+h)\overline{\chi(i)}=-1\quad(h\ne0).
\]

This is exact two-point information, not a bound for the longer products
needed to study factorial occupancy.

An exact consequence of Wilson, even before using Costas, is

\[
 r(a)+r(a+t)=r(-a)+r(t-a)\qquad(a\in\mathbb Z/2t\mathbb Z). \tag{1}
\]

To prove (1), reduce `S_n` modulo `t` and use reflection, which maps the
multiset indexed by `0,...,m-1` to its negative. Replacing `S_0` by `S_m`
does not change this multiset modulo `t`. Thus the count of a quotient
residue is the count of its negative. For a generic orbit
`{a,-a,a+t,t-a}`, the four occupancy counts therefore satisfy a deterministic
linear relation. They cannot be four independent Poisson variables, even
though each *individual marginal* could be Poisson. Section 6 constructs a
model in which precisely that happens.

## 1. Full Costas plus reflection: an exact equivalence

Let `G` be any abelian group, and let `v_1,...,v_m` satisfy
`v_{m+1-i}=v_i+e`. Write `FullLag` for injectivity of every `Delta_h` as
above.

**Rigidity theorem.** `FullLag` is equivalent to the following statement,
which includes `d=0`: for every `d>=0` and `1<=i<j` with `j+d<=m`,

\[
 v_i+v_{i+d}=v_j+v_{j+d}
 \quad\Longrightarrow\quad j=m+1-d-i. \tag{2}
\]

If `2e=0`, reflection also gives the converse equality at the reflected
index. Thus in that case

\[
 v_i+v_{i+d}=v_j+v_{j+d}
 \iff j=i\ \text{or}\ j=m+1-d-i,                       \tag{3}
\]

for all admissible `i,j`. In particular every fiber has size at most two,
and the two-point sums at fixed spacing `d` have exactly
`ceil((m-d)/2)` distinct values.

*Proof.* For the forward direction set `h=j-i`. Equality in (2) says
`Delta_h(i+d)=-Delta_h(i)`. Reflection says
`Delta_h(m+1-h-i)=-Delta_h(i)`, so full-lag injectivity yields
`i+d=m+1-h-i`, or the asserted `j=m+1-d-i`.

For the reverse direction, suppose `Delta_h(i)=Delta_h(j)` and put
`k=m+1-h-j`. Reflection gives `Delta_h(k)=-Delta_h(j)`. Put
`x=min(i,k)` and `d=|i-k|`. Then the two sums at starts `x` and `x+h` are
equal. Apply (2): `x+h=m+1-d-x`, i.e. `i+k+h=m+1`, hence `i=j`.
Reflection itself proves equality at the reflected pair if `2e=0`.  □

A second consequence, also valid in any abelian group, is that **FullLag plus
reflection with `e!=0` already forces `v` to be injective**. If `v_i=v_j`,
then their reflected pair has the same lag and zero difference; FullLag
forces it to be the same pair. The remaining possibility that `i,j` are
mirrors contradicts `e!=0`. On `Z/mZ`, this implies a permutation.

For the actual factorial word, (3) also follows directly from
`i(i+d)=j(j+d)` in `F_p`: the nontrivial solution is `i+j+d=p`. The theorem
shows that, *given reflection*, the entire full-lag property is exactly the
collection of these two-point-sum identities. It does **not** yield the
analogous rigidity for long consecutive sums.

There is a further obstruction to constructing a perturbed full-Costas model.
If `v` is a Costas permutation of `Z/mZ`, its `m-1` adjacent differences are
all the nonzero residues. For a unit `u`, the affine shear

\[
 \widetilde v_i=u v_i+ai+b
\]

preserves FullLag. If `a!=0`, exactly one adjacent difference of
`tilde v` is zero, so it is not a permutation and cannot also satisfy a
nontrivial reflection. If `a=0` and both first terms are normalized to zero,
then `b=0`, and multiplication by `u` merely permutes all prefix values;
occupancy is unchanged. This is a precise reason this natural shear cannot
produce a different normalized full-Costas/Wilson example.

## 2. An unconditional global collision estimate for factorials

Let

\[
 c_d=\#\{1\le n<n+d\le m:S_n=S_{n+d}\}.
\]

The monic degree-`d` polynomial
`prod_{j=1}^d(X+j)-1` gives `c_d<=d`. For every integer `1<=H<=m`,

\[
 H^2(m+2C_2)\le(m+H-1)
   \left(mH+\frac{H^3-H}{3}\right).                     \tag{4}
\]

Proof: take all windows of `H` consecutive integers with starts
`2-H,...,m`, intersected with `1,...,m`. Each index is in exactly `H`
windows, and each pair at gap `d<H` is in `H-d` windows. If `x_{W,a}` is
the number of occurrences of `a` in window `W`, Cauchy--Schwarz gives

\[
 H^2\sum_a r(a)^2
 \le (m+H-1)\sum_{W,a}x_{W,a}^2
 =(m+H-1)\left(mH+2\sum_{d<H}(H-d)c_d\right),
\]

and `2 sum_{d<H}(H-d)d=(H^3-H)/3`. Since
`sum_a r(a)^2=m+2C_2`, this is (4). Equivalently,

\[
 C_2\le\frac12\left[
 \frac{m+H-1}{H}\left(m+\frac{H^2-1}{3}\right)-m\right]. \tag{5}
\]

Taking `H~sqrt(3m)` yields

\[
 C_2\le (1/\sqrt3+o(1))m^{3/2}.                         \tag{6}
\]

This exponent is **not a new literature result**: Garaev, Luca and
Shparlinski already prove `O(N^{3/2})` for the relevant second moment on an
interval; see `/corpus/src/math_0403422/math0403422.tex`, Theorem
`thm:AverValues` with `ell=1`. The displayed derivation gives a convenient
explicit global bound from the verified fixed-gap reduction. It falls far
short of `O(p)`. A Poisson *moment* heuristic predicts `C_2~m/2`, but the
image-density limit alone does not logically imply that moment asymptotic.

## 3. Permutation + exact Wilson + all collision-degree bounds can give 3/4

For **every** `m=4r` (`r>=2`) set `t=2r`, work in `Z/mZ`, and define
`S_0=0` and

\[
 S_{2k+1}=k\quad(0\le k<r),\qquad
 S_{2k}=t-k\quad(1\le k\le r).                          \tag{7}
\]

Set `S_m=t` and, for `1<=i<t`,
`S_{m-i}=(i+1)t-S_i`. Put `v_i=S_i-S_{i-1}`.
The midpoint satisfies `2S_t=t`, so the Wilson relation holds at **every**
index, including the endpoints and midpoint. In the first half the residues
of the increments modulo `t` are

\[
 0,\ t-1,\ 2,\ t-3,\ 4,\ldots,1.
\]

They form a transversal modulo `t`. Wilson gives
`v_{m+1-i}=v_i+t`, so `v` is a permutation of `Z/mZ`, with `v_1=0`.

The first half prefixes are precisely `0,1,...,t-1`. The additional second
half values are `-k` for `0<=k<r`, `k` for `1<=k<r`, and the endpoint `t`.
Thus the image size is exactly `t+r=3m/4`. The only repetitions are:

* `S_1=S_{m-1}=0`, at gap `m-2`;
* `S_{2k+1}=S_{m-2k}=k`, at gap `m-4k-1`, `1<=k<r`.

All these gaps are distinct and at least three. Hence

\[
 c_d\le1\le d\quad\text{for every }d,\qquad C_2=r=m/4,
 \qquad |\{S_1,\ldots,S_m\}|=3m/4.                    \tag{8}
\]

This applies along all primes `p=4r+1`, of which there are infinitely many.
The limiting `3/4` differs from `1-1/e` by `1/e-1/4>0`. This model even
has linear collision energy, with the wrong constant. It is **not** the
factorial word: at lag one, positions `2` and `t-1` both give difference
`3` (for `t>=4`), violating FullLag. Also, (8) controls only zero block sums;
it does not claim the degree bound for *all* possible block-sum targets.

## 4. All odd lags Costas, Wilson, and quadratic collision energy

This independent model obeys much more of Costas, but not all fixed-gap
bounds. Let `m=2t`, `t=2r>=6`, and let `F(k)=0` for `k<=r` and `F(k)=1`
for `k>r`. Define, modulo `2t`,

\[
 v_{2k-1}=k-1+tF(k),\qquad
 v_{2k}=t-k+tF(k),\qquad 1\le k\le t.                  \tag{9}
\]

It is a permutation, has `v_1=0`, and has Wilson increment-reflection. In
fact `F(t-k+1)=1-F(k)`. For an odd lag `h=2s+1`, the differences at odd
and even starting positions respectively are

\[
\begin{aligned}
 D^o_k&=t-2k-s+1+t\bigl(F(k+s)-F(k)\bigr), &&1\le k\le t-s,\\
 D^e_k&=2k+s-t+t\bigl(F(k+s+1)-F(k)\bigr), &&1\le k\le t-s-1.
\end{aligned}                                             \tag{10}
\]

The two families have opposite parity. Within either family, equality of
terms at `k<l` would require `l-k=r`, because all corrections in (10) are
multiples of `t`. But the admissible ranges then force both correction
differences to be zero: for the odd family `k<=r-s`, and for the even
family `k<=r-s-1`; in both cases `l>r`. The basic terms differ by `t`, not
zero modulo `2t`. Thus **every odd lag** is Costas. Lag two already fails:
`v_3-v_1=v_5-v_3=1`.

Each consecutive pair has sum `t-1`, so

\[
 S_{2k}=k(t-1),\qquad S_{2k-1}=t(k-1+F(k)).
\]

Because `gcd(t-1,2t)=1`, the even prefixes are `t` distinct residues and
include `t` but not `0`; the odd prefixes use only `0,t`, both occurring.
An elementary count gives

\[
 |\{S_n:1\le n\le m\}|=t+1,\quad C_2=(t/2)^2=m^2/16,
 \quad c_1=0,\ c_2=c_3=1,\ c_4=t-4.                 \tag{11}
\]

In particular, even permutation, exact Wilson, **all odd Costas lags** and
the degree bounds for gaps 1, 2, 3 do not imply linear collision energy or
the conjectural image density. For large `t` this model violates the degree
bound at gap 4, and it does not satisfy full Costas.

## 5. Two further, complementary obstructions

### 5a. Full cyclic Costas and two Poisson moments, but density 2/3

For an odd prime `q>=5`, in the group `Z/qZ` take `m=q` and

\[
 v_i=3i(i-1),\quad 1\le i\le q,\qquad S_n=n^3-n.
\]

For every `h!=0`, `v_{i+h}-v_i=6hi+3h(h-1)` is a bijection as `i` runs
cyclically through `F_q`. Thus this word has even **cyclic** full-lag
Costas, and for every nontrivial additive character its cyclic autocorrelation
is exactly zero. Moreover `v_1=0` and `S_{q-n}=-S_n`.

Let `chi` be the quadratic character. Set
`N=q-chi(-3)` and `D=1+chi(3)`. The number of ordered pairs on
`x^2+xy+y^2=1` is `N`: the discriminant is `4-3x^2`, and
`sum_x chi(x^2-c)=-1` for `c!=0`. The diagonal contributes `D`. If
`x!=y` and `x^3-x=y^3-y`, the third root is `z=-x-y`; it coincides with
one of `x,y` in exactly `2D` further ordered pairs. Therefore

\[
 C_2=(N-D)/2,\qquad C_3=(N-3D)/6,\qquad C_j=0\ (j\ge4),
\]

and inclusion--exclusion gives the **exact** image size

\[
 |\{S_1,\ldots,S_q\}|=q-C_2+C_3=(2q+\chi(-3))/3.       \tag{12}
\]

Thus `C_2/q -> 1/2` and `C_3/q -> 1/6`, exactly the first two nontrivial
Poisson binomial-moment predictions, but the density tends to `2/3`, not
`1-1/e`; in fact the fraction of double fibers tends to zero. This is an
unambiguous obstruction to deriving Poisson occupancy from full-lag
injectivity, perfect two-point correlation, and only these moments. It is
**not** a counterexample to the actual problem: `m` is odd, `v` is not a
permutation (`v_1=v_q=0`), and its reflection has `e=0`, not the nonzero
Wilson increment `t`.

### 5b. Fixed-gap degree bounds plus Wilson alone have sharp `m^(3/2)` energy

The exponent in (6) cannot be improved using only `c_d<=d`, normalization,
and Wilson reflection, without an additional input such as permutation or
full Costas. Here is an explicit family, for all sufficiently large even
`m=2t`.

Let `q` be the largest odd prime at most `sqrt(t-2)`, and put
`L=t-q^2-2`. The prime number theorem gives `q^2/t -> 1` and `L=o(t)`, so
`2q+L<t/2` eventually. Set `S_0=S_1=0`. For `0<=a,b<q`, define

\[
 S_{2+aq+b}=1+q(a\bmod2)+(b+a^2\bmod q).                \tag{13}
\]

Fill the remaining `L` positions before `t` with distinct values
`2q+1,...,2q+L`. Put `S_t=0` if `t` is odd and `S_t=t/2` if `t` is even;
set `S_m=t` and impose `S_{m-i}=(i+1)t-S_i` for `1<=i<t`. This is the
exact Wilson relation at every index. All nonzero values before `t` are
strictly between `0` and `t/2`, while their reflected values lie in
`(t/2,t)` or `(3t/2,2t)`. Thus no nonzero cross-half collision occurs.

Let `c_d^B` be the collisions entirely within the `q`-by-`q` block (13).
Write `d=uq+v`, `0<=v<q`. Two equal block values must have equal row
parity. Only one of the no-wrap and wrap row shifts can have that parity.
For a nonzero even row shift `s<q`, equality requires
`2sa+s^2+v=0 (mod q)`, which fixes at most one `a`, and then there are at
most `q` choices of `b`. Consequently

\[
 c_d^B=0\ (d<q),\qquad c_{q+v}^B\le v,\qquad
 c_d^B\le q\ (d\ge2q),
\]

so `2c_d^B<=d` in all cases. Reflected block collisions contribute at
most another `c_d^B`; filler values are unique. The only remaining repeated
zero positions are `{1,m-1}` when `t` is even, and `{1,t,m-1}` when `t` is
odd. Their gaps are `m-2`, or `t-1` twice and `m-2` once, and these do not
interfere with a block collision. Therefore **every** `c_d<=d`.

The `q` even-row colors each occur `(q+1)/2` times and the `q` odd-row
colors each occur `(q-1)/2` times in the first block. Hence

\[
 C_2\ge\frac{q(q-1)^2}{4}
  \sim\frac{m^{3/2}}{8\sqrt2},\qquad
 |\{S_1,\ldots,S_m\}|\le6q+3L+O(1)=o(m).               \tag{14}
\]

This model is **not** a factorial or full-Costas model: already
`v_2=v_3=v_4=1`, so its increments are not a permutation. The construction
is a sharp-exponent obstruction to the *fixed-gap/Wilson-only* argument,
not to an argument that genuinely uses permutation and FullLag.

## 6. A Wilson-symmetric Poisson model, and why conditioning is hard

Choose uniformly a permutation `u_2,...,u_t` of `1,...,t-1` and independent
fair bits `epsilon_2,...,epsilon_t`. Define

\[
 v_1=0,\quad v_i=u_i+t\epsilon_i\ (2\le i\le t),\quad
 v_{m+1-i}=v_i+t.
\]

This is a uniform normalized permutation with exact Wilson reflection.
The following are rigorous statements as `t -> infinity`:

1. For every fixed `k>=0`, the fraction of group elements with multiplicity
   `k` among `S_1,...,S_m` tends in probability to `e^{-1}/k!`. In
   particular the image density tends in probability to `1-1/e`.
2. `E C_2=m/2+O(log^2 m)`, and `C_2/m -> 1/2` in `L^1`.
3. For a generic orbit `{a,-a,a+t,t-a}`, its four counts converge jointly
   to `(X+Z,X+W,Y+W,Y+Z)`, where `X,Y,Z,W` are independent
   `Poisson(1/2)`. This is compatible with (1), but not four independent
   Poisson variables.
4. Nevertheless

\[
 \Pr(\text{lag-one Costas})
 \le \exp[-K(K-1)/(4m)]
 \le \exp(-m/1024+3/64),\qquad K=\lfloor m/16\rfloor. \tag{15}
\]

So full-lag Costas is exponentially rare in the very model that yields
Poisson occupancy. Unconditional random-model behavior cannot simply be
transferred to factorials by conditioning on a typical event; (15) does
not, by itself, determine what happens after conditioning.

### Proof of the random-model assertions

We record the details because the signs and Wilson pairing matter.

**Mixing lemma.** Fix `r`, and let `A_1,...,A_r` and `R` be disjoint sets
of random first-half positions, each of size at least `L`, where
`L=O(log t)`. The sums of the `u_i` over the `A_j` are jointly uniform
modulo `t`, with relative pointwise error at most `2 t^r (3/4)^L` for all
large `t`. To see this,
consider any nontrivial joint Fourier coefficient and choose a nonzero
frequency block. Pair `L` of its positions with `L` positions in `R`, and
average over independently swapping each pair. For independent uniform
`X,Y` from `Z/tZ \ {0}` and nontrivial `chi`,

\[
 E\left|\frac{1+\chi(X-Y)}2\right|
 \le \sqrt{\frac{1+(t-1)^{-2}}2}\le 3/4.
\]

Conditioning these `2L` independent draws to be distinct costs at most a
factor two when `L=O(log t)`. Each nontrivial Fourier coefficient is
therefore at most `2(3/4)^L`; Fourier inversion proves the lemma. The
independent fair sign bits make the lifts of these block sums to `Z/2tZ`
independently uniform, conditional on the quotient sums. Taking
`L=ceil(20(r+2) log t)` makes the relative error `o(1)`, uniformly in
the targets.

We also use the following uniform subset-sum bound: for a random `d`-subset
of `N` distinct residues, `1<=d<=N-1`,

\[
 \Pr(\text{subset sum}=a)
 \le \min\{1/(N-d+1),\ 1/(d+1)\}\le 2/(N+2).        \tag{16}
\]

Expose all but one member for the first bound, and apply that argument to
the complement for the second.

Fix a target `a` with `2a` neither `0` nor `t`; there are at most four
exceptions. For each anchor `1<=n<t`, reflection pairs `n` with `m-n`,
and this pair contributes exactly one hit to `a` iff

\[
 S_n\in\{a,(n+1)t-a\}.                                  \tag{17}
\]

The two candidates are distinct; the midpoint and endpoint hit only
exceptional targets. Fix `alpha=1-epsilon<1` and count (17) for
`n<=alpha t`. For `r` well-separated anchors, with each intervening block
and the unused tail of size at least `L`, the mixing lemma makes the
probability of all `r` events `t^{-r}(1+o(1))`. There are
`(alpha t)^r+O_r(L t^{r-1})` ordered good tuples. For a bad tuple, exposing
one fresh random quotient in each successive block bounds the event by
`(2/(epsilon t))^r`; tuples containing anchor 1 have zero probability for
these targets. The bad contribution is `o(1)`. Therefore every fixed
falling factorial moment of the truncated count tends to `alpha^r`.
By (16), the expected number of hits after `alpha t` is `O(epsilon)`,
uniformly in the target. Letting `epsilon -> 0` proves the Poisson marginal,
uniformly in all nonexceptional `a`.

For nonexceptional targets `a,b` with `b` outside `{a,-a,t-a}`, their candidate sets in
(17) are disjoint at each anchor. The same mixed-factorial-moment argument
gives independent Poisson limits. Only `O(m)` of the `m^2` target pairs are
exceptional, which makes the variance of every empirical occupancy fraction
`tend to zero`. Refining the same argument by anchor parity gives the four
independent `Poisson(1/2)` components in item 3.

For the stated estimate on `E C_2`, take `L=C log t` with a sufficiently
large absolute constant. For `1<=i<j<t` with `i-1`, `j-i`, and `t-j` at
least `L`, the mixing lemma makes the pair `(S_i,S_j)` uniform to an error
`O(t^{-10})` in each of the four collision equations between
`S_i,S_{m-i}` and `S_j,S_{m-j}`. Thus each has probability `1/m+O(t^{-10})`.
The good pairs contribute `m/2+O(L)` in total.

For bad pairs, a same-side collision has probability at most `1/(t+1)` by
(16) and a fair sign. A cross-side collision has conditional probability
at most `1/(t-i+2)`: condition on the first `i` values, use (16) in the
remaining quotient population, and expose a fair sign. Summing over
`i<L`, `j-i<L`, or `t-j<L` gives `O(L log t)`. Same-anchor collisions and
collisions involving `S_t` or `S_m` contribute `O(1)` by the same bound;
for the midpoint use `2S_t=(t+1)t`. This proves item 2's expectation bound.
Empirical Poisson convergence gives convergence for truncated versions of
`C_2/m`; their limits increase to `1/2`. Since `C_2/m>=0` and its
expectation tends to `1/2`, the remaining tail vanishes in `L^1`.

Finally, prove (15). Consider the `K` disjoint adjacent differences
`D_j=v_{2j+1}-v_{2j}`. Immediately before choosing the `j`th pair,
`s=2j-1` quotient cosets have been used. Each earlier `D_l` is neither
`0` nor `t`. For a fixed such difference, at least `m-4s>=m/2` of the `m`
ordered pairs `(x,x+D_l)` use only unused cosets; the classes for distinct
previous differences are disjoint. The number of possible next ordered
pairs is at most `m^2`. Conditional on the previous differences being
distinct, the probability of a repeat is therefore at least `(j-1)/(2m)`.
Multiplying and using `1-x<=e^{-x}` gives the first bound in (15); the
second follows from `K>=m/16-1`.

## 7. Verification and literature context

* `Submission/CostasStructure.lean` proves the abstract injection result,
  (3), the two-point fiber bound, the equivalence of FullLag and (2), the
  field identities for the ratio map, and the quadratic/cubic identities
  used in model 5a. `lake env lean
  Submission/CostasStructure.lean` succeeds, with no `sorry`/`admit`; the
  principal theorems have no `sorryAx` dependency. These are abstract
  finite theorems, not a Lean proof of the open limit.
* `Submission/check_costas_models.py` independently checks sample finite
  instances of all four constructions, (4), and (1). These checks are
  sanity checks, not substitutes for the proofs above.
* Grebennikov--Sagdeev--Semchankau--Vasilevskii give the unconditional
  lower bound `|A_p| >= (sqrt(2)+o(1)) sqrt(p)` in
  `/corpus/src/2204.01153/2204.01153.tex`; it does not give positive density.
  The survey `/corpus/src/1102.5727/1102.5727.tex` records (as of 2011) the
  difficult inverse question whether every singly periodic Costas array is
  a Welch array. This is historical context, not a claim about its present
  status. No full-Costas-plus-nontrivial-Wilson countermodel with a different
  asymptotic occupancy has been produced here.
* `Submission/Spec.lean` was not modified.
