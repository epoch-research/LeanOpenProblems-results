# Special-prime duplication and character constraints: an occupancy obstruction

## Result and limitation

No disproof of Erdős 478 is obtained. The following is a rigorously
constructible **synthetic sequence**, not the sequence of factorials. It
shows that even exact Wilson reflection, the full field-valued duplication
identity with the actual constant, pointwise agreement with an arbitrarily
large collection of actual multiplicative characters, and all global
factorial-scale character-sum bounds do not alone force the factorial-image
constant.

Let `p=3 mod 4` be prime, put `q=p-1`, `m=q/2`, `f_n=n! mod p`, and
let `d|q`, `H=(F_p^*)^d`, `h=q/d`. Suppose, along a sequence of primes,

\[
 d p^{-1/8}\longrightarrow0.                                   \tag{1}
\]

There are words `x_0,...,x_q in F_p^*` for which

1. `x_0=x_1=1`, `x_m=f_m`, and `x_q=-1`;
2. `x_n x_(q-n)=(-1)^(n+1)` for every `0<=n<=q`;
3. `x_n x_(m+n)=f_m 4^(-n) x_(2n)` for every `0<=n<=m`;
4. `x_n/f_n in H` for every `n`, hence `chi(x_n)=chi(f_n)` at **every**
   index for every character of order dividing `d`;
5. all nonprincipal characters obey the factorial-scale interval estimate
   `sup_I |sum_(n in I) chi(x_n)| << p^(7/8)`; and
6. their support satisfies

\[
 \frac{|\{x_1,\ldots,x_q\}|}{p}\longrightarrow
 \alpha:=1-\frac9{16}e^{-1/2}
 =0.6588265039116\ldots,                                     \tag{2}
\]

whereas `1-1/e=0.6321205588286...`. One can additionally arrange
`max_(chi != 1) |sum_(a in support) chi(a)|=o(p)`.

The construction below is randomized but the desired properties hold
simultaneously with probability tending to one, so deterministic words
exist. These words are **not** asserted to have the true numerical
multipliers, their permutation, the `c_h<=h` factorial collision bounds,
or full Costas. In the numerical example below the multiplier permutation
fails badly. Thus (2) is an obstruction to an insufficient collection of
hypotheses, not a counterexample to the Spec.

## 1. A flexible exact-duplication parameterization

`m` is odd. Set `r=(m-1)/2`; Wilson gives `f_m^2=1`. Choose
`y_i in f_(2i)H` for `1<=i<=r`, fixing the two endpoint anchors

\[
 y_1=f_2=2,\qquad y_r=f_{m-1}=-2f_m.                         \tag{3}
\]

For each coset, all the other `y_i` in that coset are sampled uniformly
without replacement, omitting the fixed anchor values. The two fixed
anchors themselves may coincide. The character balance proved in section 2
ensures that the sampling is possible for all sufficiently large `p` under
(1).

Define the first half by `x_0=x_1=1`, `x_m=f_m`, `x_(2i)=y_i`, and,
for `1<=n<=r`,

\[
\begin{cases}
 x_n=-f_m4^{-n}y_n y_{(m-n)/2}, &n\text{ odd},\\
 x_{m-n}=4^n f_m^{-1}y_{n/2}/y_n, &n\text{ even}.
\end{cases}                                                   \tag{4}
\]

The first formula for `n=1` indeed equals 1 by (3). These formulas define
each first-half odd index exactly once. Set `x_q=-1` and

\[
 x_{q-n}=(-1)^{n+1}/x_n\qquad(1\le n<m).                    \tag{5}
\]

Wilson and the endpoints are now exact. Equations (4) are precisely the
duplication identity for `1<=n<=r`: (5) gives
`x_(m+n)=(-1)^n/x_(m-n)`. The remaining `r` indices follow by replacing
`n` with `m-n` and applying (5); the endpoints `n=0,m` are immediate.
Every `x_n/f_n` belongs to `H` because (4) is the corresponding actual
factorial identity and `y_i/f_(2i) in H`. Reflection preserves that fact.
In particular, every field-valued multiplicative identity of the actual
word remains valid after projection to `F_p^*/H`, not merely duplication.

The dependency graph in (4) has vertices `1,...,r` and the `r` edges
`n -- phi(n)`, where

\[
 \phi(n)=\begin{cases}n/2,&n\text{ even},\\(m-n)/2,&n\text{ odd}.\end{cases}                                    \tag{6}
\]

`phi` is a permutation. Thus each `y_i` affects its own even value, at most
two odd first-half values, and their reflections: at most six word entries.
For each fixed `j`, the graph has at most `O(2^j)` vertices on cycles of
length at most `j`. Indeed `phi^j(n)=n` implies
`m | (2^j-1)n` or `m | (2^j+1)n`.

## 2. Uniform factorial coset balance

For every nonprincipal multiplicative character, every index interval `I`,
and every real `theta`, the standard shift-and-Weil estimate gives

\[
 \left|\sum_{n\in I}\chi(f_n)e^{2\pi i\theta n}\right|
 \ll p^{7/8},                                                  \tag{7}
\]

with an absolute constant, uniform in the character. For completeness,
average shifts `0<=j<K`, `K=floor(p^(1/4))`, and write
`P_j(X)=prod_(a=1)^j(X+a)`. Cauchy and a complete sum give a diagonal
`Kp` and off-diagonal terms at most `O(K sqrt(p)+K)` each. The latter
follow from the Weil bound for the squarefree product of the `j-i` distinct
linear factors, with `O(K)` excluded zeros. The resulting bound is
`K+p/sqrt(K)+p^(3/4)sqrt(K)`, up to a smaller term.

Character orthogonality in `F_p^*/H`, with the parity weight in (7), now
shows that in each coset the numbers of actual first-half even and odd
factorials are both

\[
 h/4+O(p^{7/8}+1),                                             \tag{8}
\]

uniformly in the coset. In particular the anchor demand is `<h` under (1).

## 3. Why the synthetic image has density `alpha`

Fix a target `a` outside a set of `o(p)` exceptional targets. For even
indices the available values are `y_i` and `-1/y_i`. Thus an even index
misses `a` exactly when the sample avoids the two distinct labels
`a,-1/a`. By (8), a proportion `1/4+O(d p^(-1/8))` of each coset is
sampled. Whether the two labels are in the same coset or different cosets,

\[
 \Pr(a\text{ is missed by all even indices})
 =\frac9{16}+O(d p^{-1/8}+h^{-1}).                            \tag{9}
\]

Condition on this avoidance. An odd first-half value in (4) is a fixed
scalar times either `y_i y_j` or `y_i/y_j`; its reflected value is the
inverse. The number of odd-hit alternatives whose prescribed coset agrees
with `a` or `1/a`, divided by `h`, is

\[
 \lambda_a=\frac12+O(d p^{-1/8}).                            \tag{10}
\]

The only extra defect for a ratio edge is a target forcing `y_i=y_j`,
which injection makes impossible. Each edge has at most two such targets,
so the total number of bad edge--target incidences is `O(p)`. Excluding
`O(p/sqrt(h))` targets leaves at most `sqrt(h)` bad edges per target; their
combined hit probability is `O(h^(-1/2))`.

For a fixed `j`, remove the `O(2^j)` short-cycle edges and the `O(1)` edges
incident to fixed anchors. The eligible-edge graph has bounded degree and
no cycle of length at most `j`. For each ordered collection of `j`
vertex-disjoint edges, the required equations each have probability
`1/h+O_j(1/h^2)` per eligible alternative, even after conditioning on
(9) and on all within-coset injections. Overlapping collections contribute
`O_j(1/h)`: they form forests, so one free value per component determines
all other values, and there are only `O_j(h^(j-1))` such collections.
Consequently the `j`th factorial moment of the odd-hit count is

\[
 \lambda_a^j+O_j(h^{-1/2})
 =2^{-j}+O_j(d p^{-1/8}+h^{-1/2}).                            \tag{11}
\]

Finite Bonferroni inequalities and then `j->infinity` show that,
uniformly outside `o(p)` targets, the conditional probability of no odd hit
is `e^(-1/2)+o(1)`. Together with (9),

\[
 \sum_{a\ne0}\left|\Pr(a\in\{x_1,...,x_q\})-\alpha\right|=o(p).
                                                                    \tag{12}
\]

For an explicit finite form, for every fixed integer `J>=1` there is a
constant `C_J` such that, whenever the smallness condition in (1) holds
with a sufficiently small absolute bound,

\[
 \left|\frac{\mathbb E|\{x_1,...,x_q\}|}{q}-\alpha\right|
 \le C_J(d p^{-1/8}+h^{-1/2})
       +\frac{2^{-(2J+1)}}{(2J+1)!}.                          \tag{13}
\]

Here `C_J` is independent of `p,d`; the last term is the exponential
Bonferroni tail. This inequality is about the synthetic word only.

Finally, a transposition in one coset sample changes at most two `y_i`,
hence at most 12 word entries. Revealing the samples one by one and using
Azuma--Hoeffding gives

\[
 \Pr\!\left(\big||\{x_1,...,x_q\}|-\mathbb E|\{x_1,...,x_q\}|\big|
             \ge t\right)
 \le 2\exp\!\left(-\frac{t^2}{288r}\right).                  \tag{14}
\]

Equations (12)--(14) establish (2) with high probability.

## 4. All-character bounds also survive

If `chi` is trivial on `H`, the entire character word of `x` equals that of
`f`, and (7) applies. Otherwise, each nonexceptional term has expectation
`O(1/h)`: a sampled anchor is uniform in its coset up to two exclusions;
for a product/ratio of two distinct anchors, sampling without replacement
changes the independent-coset expectation by `O(1/h)`. There are only
`O(1)` fixed-anchor or loop exceptions. Uniformly over all characters and
intervals, the expected character sum is therefore `O(d+1)`. A sample
transposition changes an interval character sum by at most 24 in each real
coordinate. Azuma plus a union bound over fewer than `p^3` interval/character
pairs yields, with probability tending to one,

\[
 \sup_{\chi|_H\ne1}\sup_I
 \left|\sum_{n\in I}\chi(x_n)\right|
 \ll d+\sqrt{p\log p}.                                         \tag{15}
\]

Combining (7) and (15) proves property 5 simultaneously. Equation (12)
also gives `sup_(chi != 1) |E sum_(a in support) chi(a)|=o(p)`; a
transposition changes that support sum by at most 24, so the analogous
union bound gives the stated `o(p)` support character sums as well.

## 5. Unconditional low-order prime family

For `B>=1`, let `D` be the odd part of `lcm(1,...,B)` and put `d=2D`.
There are infinitely many primes `p=7 mod 8` such that `2 in H` for this
`d`. Indeed, let `K=Q(zeta_D,2^(1/D))`. Its degree over `Q(zeta_D)` is
odd. Every quadratic subfield of `K` is therefore contained in
`Q(zeta_D)`, which is unramified at 2. All three quadratic subfields of
`Q(zeta_8)` ramify at 2, so `K intersect Q(zeta_8)=Q`. Chebotarev gives
arbitrarily large primes splitting in `K` and congruent to 7 modulo 8.
For each fixed `B` this Chebotarev set has prime density
`1/(4 [K:Q])`, because the prescribed Frobenius element is the singleton
`(1,7)` in the direct-product Galois group. For these primes, `2` is both a
`D`th power and a square, hence a `2D`th power, and

\[
 \operatorname{ord}_p(2)\mid h=(p-1)/d.                         \tag{16}
\]

All character orders at most `B` that actually occur divide `d`, because
`v_2(p-1)=1`. Choose the prime after fixing each `B`, large enough for
`d p^(-1/8)<1/B`, and diagonalize. This produces an unconditional infinite
sequence with `ord_p(2)/p->0`, exact agreement at every index with all
characters of order at most `B->infinity`, and the synthetic density (2).
No Mersenne-prime infinitude or uniform Chebotarev in a growing field is
assumed.

## 6. Check

`python Submission/check_special_prime_duplication_barrier.py` verifies
Wilson, duplication at every index, quotient equality, and actual support
for several small Mersenne primes. For `p=131071=2^17-1`, `d=6`, seed 0,
the actual factorial support ratio is `0.632290896`, the synthetic ratio is
`0.658963463`, and the synthetic multiplier sequence has only 82,766
individual values out of 131,070. Thus it explicitly fails the true
multiplier permutation. Numerical checks are not the proof of (2).
`Submission/Spec.lean` was not modified.
