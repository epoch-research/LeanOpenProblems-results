# Multi-color complementary digit families for Erdős 66

## Status and main findings

The specification asks for **one** set `A ⊆ ℕ` and **one** `c ≠ 0` with
`r_A(n)/log n → c` for all ordinary integers `n → ∞`, where

\[
 r_A(n)=\#\{(a,b)\in A^2:a+b=n\}
\]

counts ordered representations. Necessarily `c > 0`. This note does **not**
construct such a set or disprove its existence; `Submission/Spec.lean` is
unchanged. It gives the following results about the proposed approach.

* There really are Boolean **local** line-union gadgets with all cyclic
  ordinary-digit sums nearly flat. One nearly disjoint version has
  `q ~ (log N)^(3/4)`. A simpler constant-density version works for any
  encoding and has `q ~ sqrt(log N)`, with the **total** same-line
  contribution `o(log N)`. Overlaps change its leading constant. Neither
  finite gadget alone is an infinite witness.
* For each `c > 0` there is a **single** infinite set with the necessary
  all-scale mass and fixed-residue profiles, no superlogarithmic spikes at
  any target, and line-gadget windows with coefficient `c`. It is computable
  when `c` is computable. It also has infinitely many prescribed holes, so
  it emphatically does **not** meet the all-`n` specification.
* A flat cyclic gadget cannot be an actual growing **complete prefix** of
  any solution: its mean and last-digit counts would differ by a factor
  `4/π`. A constant-density digit gadget can occur as a translated subset
  only at an offset exponential in its block size if global `O(log n)` holds.
* A calibrated local gadget tensorized with **one** macro set fails even on
  a dyadic interval of block endpoints, with an error of order `log N`.
  This holds for changing factors and a changing radix, assuming only an
  exact finite prefix product. The finite parity and endpoint-spread results
  are kernel-checked in `ColorProductObstruction.lean`.
* Three fixed macro colors cannot have all pairwise representation functions
  tending to positive constants, even with arbitrary non-product internal
  structure and different constants. Two exactly uniquely complementary
  macro sets exist, but at least one necessarily has much larger than
  logarithmic self-representation spikes.
* The natural independent sparse background has the right mean, density,
  and an almost-sure global `O(log n)` upper bound, but almost surely has
  polynomially many fixed relative lower deviations in every sufficiently
  large dyadic interval. Any hypothetical witness must differ from it at
  `X^(1/2-o(1))` points below `X`, even with adaptive edits. Mean calibration
  and a global upper bound do not fill the gap.
* Repeated small complementary-subspace digits can produce huge self-sum
  spikes even after genuinely non-product coupling. A density-greater-than-
  one-half mask of an arbitrary mixed-characteristic product of affine
  half-dimensional subspaces already has a power-sized ordinary-sum spike.
  In characteristic at least 5, any fixed positive density suffices. Field
  lines are a special case. Later stages cannot cancel these contributions.
* A concrete infinite coupled base-25 language has `q=5=o(log n)` at its
  large spike targets. It can be embedded in a single infinite set having
  precisely the necessary counting-function constant and uniform distribution
  in every fixed residue class; the spikes remain.

Thus small local `q` is useful but is not by itself an all-scale solution.
Stage-dependent color weights, old/new interactions, and prefix compatibility
remain open. None of the obstructions covers every possible coupled language.
The proofs below are ordinary mathematics except for the explicitly identified
Lean theorems. The Python computations at the end are finite sanity checks.

## 1. The local field calculation, overlaps, and carries

Take an odd **prime** `q`, distinct slopes `s_1,...,s_k ∈ F_q`, and
intercepts `b_i`. Let

\[
 L_i=\{(x,s_i x+b_i):x\in\mathbb F_q\}.
\]

Write `m(z)=sum_i 1_{L_i}(z)`, and let `f=1_{union_i L_i}`. Field addition
gives the exact **labeled** formula

\[
 (m*m)_{\mathbb F_q^2}(z)
  = k(k-1)+q\sum_i1_{2L_i}(z).                         \tag{1}
\]

Distinct lines intersect once, so `m` is generally not Boolean. In
particular, taking all lines through the origin and deleting the common
origin gives disjoint punctured lines but

\[
 r(0)=k(q-1),                                          \tag{2}
\]

not merely `q`: all self-line spikes coincide. Translations and the actual
Boolean union must be handled, rather than assuming (1) counts set pairs.

Encode field coordinates as actual integer digits by

\[
 e(x,y)=x+qy,\quad 0\le x,y<q,\qquad M=q^2,
 \quad D_i=e(L_i)\subset[0,M).
\]

For `t=u+qv`, `0 ≤ u,v < q`, put

\[
 Q_{ij}(t)=\#\{(d,e)\in D_i\times D_j:d+e\equiv t\pmod M\}.
\]

The carry from the lower coordinate is `0` for `0 ≤ x ≤ u` and `1` for
`u < x < q`. Exactly,

\[
 \begin{aligned}
 Q_{ij}(u+qv)
 &=\#\{0\le x\le u:(s_i-s_j)x+b_i+b_j+s_j u\equiv v\pmod q\}\\
 &\quad+\#\{u<x<q:(s_i-s_j)x+b_i+b_j+s_j u+1\equiv v\pmod q\}.
 \end{aligned}                                          \tag{3}
\]

Consequently `Q_ij ≤ 2` when `i ≠ j`, but it need not be 1. For example,
with `q=5`, `L_0:y=0`, `L_1:y=x`, `Q_01(0)=2` and `Q_01(5)=0`.
For a self-pair, (3) simplifies to

\[
 Q_{ii}(u+qv)=(u+1)1_{2b_i+s_i u=v}
 +(q-u-1)1_{2b_i+s_i u+1=v},                           \tag{4}
\]

where equalities are modulo `q`. The terms in (4) cannot both be nonzero;
`Q_ii ≤ q`. These are cyclic **integer** sums modulo `q²`, not a claim that
field addition is ordinary addition.

## 2. A uniform Boolean finite-line gadget

### Theorem

For all sufficiently large `k` choose a prime
`k^(3/2) ≤ q ≤ 3k^(3/2)`. There are `k` distinct slopes and intercepts
such that, for the Boolean union `D = union_i D_i`,

\[
 |D|=kq-O(k^2),\qquad
 \max_{t\in\mathbb Z/q^2\mathbb Z}
   \left|Q_D(t)-k(k-1)\right|
     =O\!\left(k^{3/2}\sqrt{\log(2k)}\right),           \tag{5}
\]

where `Q_D(t)=#{(a,b)∈D²:a+b≡t mod q²}`. The constants are absolute. The
slopes may be fixed as `0,1,...,k-1`; only the intercepts need choosing.
The union is nonempty and proper. A finite search makes the choice
computable.

For any fixed `c > 0`, choosing `k=floor(sqrt(c log N))` gives

\[
 q=\Theta((\log N)^{3/4})=o(\log N),\qquad
 Q_D(t)=c\log N+o(\log N)\quad\text{uniformly in }t.   \tag{6}
\]

The **total** labeled self contribution is `O(q)`, not `O(kq)`, and the
Boolean-overlap correction is `o(k²)`. Equation (6) concerns one finite
cyclic digit block at reference scale `N`; it is not an estimate for the
ordinary representation function of a fixed infinite set.

### Proof

Fix slopes `0,...,k-1` and choose all intercepts independently and uniformly
in `F_q`. For each fixed `t`, (3) and uniformity of `b_i+b_j` give
`E Q_ij(t)=1` for `i ≠ j`. Moreover `0≤Q_ij≤2`. If

\[
 C(t)=\sum_{i\ne j}Q_{ij}(t),
\]

changing one intercept changes `C(t)` by at most `4(k-1)`. McDiarmid's
bounded-difference inequality therefore gives, for example,

\[
 \Pr\{|C(t)-k(k-1)|>\sqrt{40k^3\log q}\}\le2q^{-5}.   \tag{7}
\]

By (4), for each `i,t` the self term can be nonzero for at most two
intercept values; thus its probability is at most `2/q`. For any integer
`K`, a union bound over `q²` targets gives

\[
 \Pr\{\max_t\#\{i:Q_{ii}(t)>0\}>K\}
 \le q^2\binom{k}{K+1}(2/q)^{K+1}.                    \tag{8}
\]

For each digit point `z`, its line multiplicity is binomial with parameter
`1/q`, so the same bound controls `max_z m(z)`, with `1/q` in place of
`2/q`. With `K=12` and `q=Theta(k^(3/2))`, both bad probabilities tend to
zero. Taking a union bound in (7), with positive probability, uniformly in
the target,

\[
 C(t)=k(k-1)+O(k^{3/2}\sqrt{\log q}),\quad
 \sum_iQ_{ii}(t)\le Kq,\quad \max_zm(z)\le K.           \tag{9}
\]

It remains to control the correction from labels to the Boolean union. Let
`h=m-f`. Since each pair of lines has one intersection `P_ij`,

\[
 0\le h(z)\le\sum_{i<j}1_{P_{ij}}(z),\qquad
 0\le m*m-f*f=2f*h+h*h\le2m*h.                         \tag{10}
\]

All convolutions in (10) are now on `Z/q²Z` after encoding. Define

\[
 U(t)=\sum_{i<j}\sum_l1_{D_l}(t-e(P_{ij})).              \tag{11}
\]

Then `m*h(t) ≤ U(t)`. The terms with `l=i` or `l=j` total at most
`K(k-1)`, because each requires a self-active line at `t`.

For distinct `i,j,l`, we prove a simultaneous bound for the remaining
terms. Choose `R=ceil(200 log(2k))` deterministic three-colorings of the
`k` labels such that every triple of distinct labels receives three
separate colors in at least `R/9` colorings. Such a family exists: random
independent three-colorings separate a triple with probability `2/9`, and
Chernoff plus a union bound over at most `k³` triples proves the assertion.
The family can be found by finite search.

For one ordered partition `I,J,L` into its three color classes set

\[
 V_{I,J,L}(t)=\sum_{i\in I,j\in J,l\in L}
       1_{D_l}(t-e(P_{ij})).                            \tag{12}
\]

Condition on the intercepts in `I ∪ J`, assuming their maximum point
multiplicity is at most `K`. The contributions indexed by `l∈L` are
independent, their total conditional mean is `|I||J||L|/q ≤ k³/q`, and
each is at most `2K|I| ≤ 2Kk`. For the last fact, a fixed `D_i` has at
most two cyclic cross representations with `D_l` by (3), and each such
intersection point is on at most `K` of the `J` lines.

If independent `0≤Z_l≤B` have total mean `mu`, the elementary inequality
`2^(z/B) ≤ 1+z/B` implies

\[
 \Pr\{\sum_l Z_l\ge2\mu+x\}\le e^{-(\log2)x/B}.
\]

With `B=2Kk` and `x=(5/log 2) B log q`, and a union bound over the
`q²` targets and `6R` ordered partitions, with positive probability all
(12) satisfy

\[
 V_{I,J,L}(t)=O(k^3/q+Kk\log q).                        \tag{13}
\]

Here the conditioning uses only `I ∪ J`; the event that the **whole** line
family has multiplicity at most `K` implies the required conditional event.
Each distinct triple in (11) is counted twice in every coloring that
separates it. Averaging (13) over the `R` colorings therefore yields

\[
 U(t)=O(k^3/q+Kk\log q+Kk)                             \tag{14}
\]

uniformly. Combining (9), (10), (14), and `q=Theta(k^(3/2))` proves (5).
Finally `sum_z h(z) ≤ binom(k,2)` proves the stated size of `D`. Bertrand's
postulate supplies the required prime. For computability, enumerate the
finitely many intercept tuples and choose the first satisfying a sufficiently
large explicit integer form of (5); (7)--(14) guarantee success for all
large `k`.

### A denser Boolean gadget, valid for any encoding

The preceding nearly disjoint gadget makes the leading term `k(k-1)`.
The following uses more overlapping lines and gets a smaller local field.
Let `q` be **any** prime power, `k≤q`, and let `e` be **any bijection**
from `F_q²` to the cyclic group `Z/q²Z`; no homomorphism is assumed.
Fix `k` distinct nonvertical slopes, choose their intercepts independently
and uniformly, and let `D` be the Boolean union of their encoded lines. Set

\[
 \delta_q=1-(1-1/q)^k,\quad
 Q_D(t)=\#\{(d,d')\in D^2:d+d'\equiv t\pmod{q^2}\}.
\]
For all sufficiently large `q`, there is a choice of intercepts for which
uniformly in `t`

\[
 |Q_D(t)-q^2\delta_q^2|
 \le q+k+2+\sqrt{40kq^2\log q},\qquad
 \sum_{i=1}^k Q_{ii}(t)\le8q\lceil\log_2q\rceil.       \tag{D1}
\]
Here `Q_ii` is the **labeled** self-line cyclic count, so its sum also
bounds the same-color contribution after any disjoint Boolean partition.
The desired intercepts can be found by finite enumeration using rational
arithmetic: approximate `log q` from below within 10%, and test a smaller
constant, say 32 in place of 40, in the square-root threshold. The proof
below still gives simultaneous success for large `q`.

For the proof, a point belongs to the union with probability `δ_q`. Two
distinct field points share at most one of the chosen slopes. If `ell` is
0 or 1 according as such a shared slope exists, then

\[
 \Pr\{z,w\in D\}=
 1-2(1-1/q)^k+(1-1/q)^\ell(1-2/q)^{k-\ell},
\]
which differs from `δ_q²` by at most `1/q+k/q²`. For each cyclic target
there are `q²` ordered complementary pairs, at most two of which are
diagonal. Therefore

\[
 |\mathbb E Q_D(t)-q^2\delta_q^2|\le q+k+2.             \tag{D2}
\]
Changing one intercept changes at most `2q` membership bits, and changing
one bit changes `Q_D(t)` by at most 2. McDiarmid's inequality with
bounded differences `4q` gives failure probability at most `2q^(-5)` for
the first bound at a fixed target; a union bound covers all `q²` targets.

For the second bound, a distinct complementary pair belongs to at most
one chosen line and contributes expected value at most `1/q`; the at most
two diagonal pairs contribute at most `2k/q`. Thus
`E sum_i Q_ii(t)≤q+2`. The terms `Q_ii(t)∈[0,q]` depend on independent
intercepts, and `2^(x/q)≤1+x/q` for `0≤x≤q`; hence

\[
 \mathbb E\,2^{(\sum_iQ_{ii}(t))/q}\le e^{(q+2)/q}\le e^2.
\]
Markov's inequality and a union bound give failure probability at most
`e²q^(-6)` for the second bound of (D1). Together with the first failure
probability `2q^(-3)`, this is less than 1 for large `q`.

In particular choose `k=floor(q/4)` and `β=1-e^(-1/4)`. Then

\[
 Q_D(t)=\beta^2q^2+O(q^{3/2}\sqrt{\log q})\quad\text{uniformly},
 \qquad |D|\sim\beta q^2,\qquad
 \max_t\sum_iQ_{ii}(t)=O(q\log q).                      \tag{D3}
\]
The size follows also from `sum_t Q_D(t)=|D|²`. When the reference scale
is calibrated by `log N` proportional to `q²`, this has
`q=Theta(sqrt(log N))` and total self-line contribution
`O(sqrt(log N) log log N)=o(log N)`. The overlap correction is now a
**constant fraction**: the leading term is `β²q²`, not `k(k-1)`.

## 3. Exact macro recurrences and a finite product obstruction

For an arbitrary set `A` and any block size `M`, let

\[
 B_a=\{d<M:Ma+d\in A\},
\quad L_{a,b}(t)=\#\{(d,e)\in B_a\times B_b:d+e=t\},
\quad H_{a,b}(t)=\#\{(d,e)\in B_a\times B_b:d+e=t+M\}.
\]

With `H` absent when the macro index is negative, the exact ordinary-sum
recurrence, including carry and all old/new cross terms, is

\[
 \boxed{r_A(Mm+t)=\sum_{a+b=m}L_{a,b}(t)
                       +\sum_{a+b=m-1}H_{a,b}(t)}.     \tag{15}
\]

This remains true when the digit fibers are arbitrary coupled masks.

For a more specialized model, partition the Boolean local union into
`E_i = D_i \ (union_{j<i} D_j)` and choose arbitrary macro sets `S_i`.
Set

\[
 A=\bigcup_i\{Ma+d:a\in S_i,\ d\in E_i\},\quad
 R_{ij}(m)=\sum_{a+b=m}1_{S_i}(a)1_{S_j}(b).
\]

The `E_i` are disjoint, so this is an exact Boolean representation even if
the `S_i` overlap. With `L_ij,H_ij` defined for `E_i,E_j` and
`Q_ij=L_ij+H_ij`, (15) is exactly

\[
 \begin{aligned}
 r_A(Mm+t)
 &=\sum_{i,j}\bigl(L_{ij}(t)R_{ij}(m)+H_{ij}(t)R_{ij}(m-1)\bigr)\\
 &=\sum_{i,j}Q_{ij}(t)R_{ij}(m)
   +\sum_{i,j}H_{ij}(t)(R_{ij}(m-1)-R_{ij}(m)).
 \end{aligned}                                         \tag{16}
\]

Thus unweighted flatness of `sum Q_ij` does not control (16): the color
weights and the neighboring macro indices must also be controlled.
Stage-dependent `E_i(a)` simply return us to (15).

### A dyadic no-go for one macro set

For every set `S`, every `T ≥ 1`, and every positive integer `K`,
`r_S(m)` is **not** identically `K` on all `T ≤ m ≤ 2T`. Indeed,
`r_S(2T-1)` is even, so such a `K` would be even. A representation
`a+b=T` exists. For the larger summand `a`, `T ≤ 2a ≤ 2T` and `a∈S`,
so `r_S(2a)` is odd, a contradiction. This is formalized as
`sumRep_not_positive_constant_on_dyadic`.

Suppose `A` agrees below `M(2T+1)` with one product
`M S+B`, where `B⊂[0,M)`, and put `d=r_B(M-1)`. There is no carry at the
last local digit, so for `T≤m≤2T`

\[
 r_A(Mm+M-1)=d\,r_S(m).                                 \tag{17}
\]

For any `H>0`, the dyadic lemma and integer spacing give the quantitative
finite inequality

\[
 \max_{T\le m\le2T}|d\,r_S(m)-H|\ge\min(H,d/2).        \tag{18}
\]

If all the errors were strictly smaller, all `r_S(m)` would be the same
positive integer. `prefix_product_endpoint_spread` kernel-checks the
corresponding integer spread whenever the first endpoint is positive.
Since all targets in (17) lie between `MT` and `3MT`, setting
`H=c log(MT)` gives

\[
 \max_{T\le m\le2T}
 |r_A(Mm+M-1)-c\log(Mm+M-1)|
 \ge\min(c\log(MT),d/2)-c\log3.                         \tag{19}
\]

Hence an Erdős-66 set cannot have such exact prefix products along any
sequence `MT → ∞` with `d` a positive proportion of `log(MT)`. In the
calibration (6), `d=Q_D(M-1) ~ c log N`: at the last digit the high carry
term is zero. Thus a **single** scalar macro family fails at every such
scale, even if `M,B,S` change between scales. This conclusion does not
apply when arbitrary additional points are patched inside the prefix or when
several different macro color sets are genuinely coupled.

### Self constraints on colored macros

The priority partition loses at most `k-1` points from each line, so for
`q ≥ 4k`, `|E_i| ≥ 3q/4`. For every such `E_i` there is an ordinary local
sum `u_i ∈ [q-1,2q²-2]` with

\[
 r_{E_i}(u_i)\ge(2|E_i|-q)/4\ge q/8.                   \tag{20}
\]

To see this, choose a field target on `2L_i` whose integer code is at
least `q-1`; there are `q` distinct such targets. At most `2(q-|E_i|)` of
the `q` field pairs are lost by the mask. For a fixed field target, the
ordinary digit sum has at most four values, corresponding to the two
coordinate carries. Therefore every unmasked product track obeys

\[
 r_A(Mm+u_i)\ge (q/8)\,r_{S_i}(m).                    \tag{21}
\]

If `A` is to have an `O(log n)` representation function, its individual
macro colors must obey the corresponding `O(log n/q)` bound at these
translated targets. The other colors cannot cancel a spike in (21).

## 4. The global density and fixed-residue constraints

If the specified limit exists, standard Abelian and Tauberian arguments
give

\[
 |A\cap[0,X)|\sim2\sqrt{c/\pi}\sqrt{X\log X}.            \tag{22}
\]

In fact, for **every fixed** integer modulus `h ≥ 1` and residue `a`,

\[
 |\{n<X:n\in A,\ n\equiv a\pmod h\}|
 \sim {2\over h}\sqrt{c/\pi}\sqrt{X\log X}.             \tag{23}
\]

For (23), put `F(z)=sum_{a∈A} z^a`. At any nontrivial `h`th root of unity
`ζ`, the target asymptotic and bounded partial sums of `ζ^n` imply
`F(rζ)^2=o((1-r)^(-1) log(1/(1-r)))`. At `ζ=1`,
`F(r)^2 ~ c(1-r)^(-1) log(1/(1-r))`. Fourier inversion makes the Abel
mass of each residue `F(r)/h`; a positive-measure Tauberian theorem gives
(23). In particular, if a fixed digit restriction permanently omits even
one residue modulo `M`, no arbitrary macro coupling can repair it. Since
`|D|≤kq<q²` in (5), imposing that local line union at any **fixed** digit
position on all sufficiently large elements is impossible. Later stages
must eventually fill every old residue with the necessary mass.

There are two further consequences for embedding local gadgets. First, let
`B_M=A∩[0,M)` be the **entire actual prefix** and let `Q_{B_M}` be its
cyclic self-convolution. The exact mean and endpoint identities give

\[
 \frac1M\sum_{t<M}Q_{B_M}(t)=\frac{|B_M|^2}{M}
     \sim\frac{4c}{\pi}\log M,\qquad
 Q_{B_M}(M-1)=r_A(M-1)\sim c\log M.                    \tag{P1}
\]
Thus for every choice of real constants `lambda_M`,

\[
 \max_{t<M}|Q_{B_M}(t)-\lambda_M|
 \ge\left(\frac{4/\pi-1}{2}c+o(1)\right)\log M.        \tag{P2}
\]
Even unrestricted coupled digit languages cannot make the complete prefix
cyclically flat to `o(log M)`. This says nothing against a gadget placed
at a much larger offset, since that is not the complete prefix.

Second, suppose `A` has the necessary global upper bound
`r_A(n)=O(log(n+2))`, and contains a translate `t+B` with
`B⊂[0,M)` and `|B|≥δM` for some fixed `δ>0`. Since `sum_n r_B(n)=|B|²`
and the support has at most `2M-1` targets, some `n≤2t+2M-2` has
`r_A(n)≥δ²M/2`. Hence `log(2t+2M+2)=Omega(M)`, so necessarily
`t≥exp(Omega(M))` as `M→∞`. This explains the exponential placement of
the dense gadgets in Section 8; placing them in polynomially sized blocks
would force superlogarithmic spikes, regardless of any later additions.

There is also an exact density bookkeeping identity for the disjoint-color
model in Section 3:

\[
 |A\cap[0,MT)|=\sum_i |E_i|\,|S_i\cap[0,T)|.           \tag{24}
\]

If this model describes the entire prefix, `M=q²`, `q/k→∞`,
`k² ~ c log(q²T)`, and `q²T→∞`, (22) forces

\[
 \sum_i |S_i\cap[0,T)|\sim {2k\over\sqrt\pi}\sqrt T.   \tag{25}
\]

The average macro color is therefore of critical square-root size. With a
common scalar macro set this becomes `|S∩[0,T)| ~ 2 sqrt(T/pi)`, but the
endpoint obstruction above still applies. If extra old pieces are present,
(24) must include them; (25) cannot simply be asserted for the new piece.

## 5. Exact complementary macro colors

### Three pairwise flat colors are impossible

Let `S_1,S_2,S_3 ⊆ ℕ`. It is impossible that, for each `i<j`,

\[
 R_{ij}(n)\longrightarrow d_{ij}>0                       \tag{26}
\]

as `n→∞`, even allowing different `d_ij` and arbitrary coupling **within**
each set. Since the counts are integers, each `d_ij` is an integer and each
`R_ij` is eventually constant.

For the proof, put `F_i(z)=sum_{s∈S_i}z^s`. Then
`H_ij=F_iF_j` is rational, so

\[
 F_i(z)^2={H_{ij}(z)H_{i\ell}(z)\over H_{j\ell}(z)}
 \in\mathbb Q(z).                                       \tag{27}
\]

A Boolean power series whose square is rational over `Q` has an eventually
periodic coefficient sequence. Here is a self-contained proof. Clear
rational denominators to get `Q(z)F(z)^2=P(z)` with integer polynomials;
divide their largest common power of 2. `Q mod 2` cannot vanish, since the
equality would then force `P mod 2` to vanish too. In `F_2[[z]]`,
`F(z)^2=F(z²)`. Splitting `Q` and `P` into even and odd powers shows that
one nonzero polynomial times `F(w)` is a polynomial. Thus `F` is rational
over `F_2`; its Boolean coefficients are eventually periodic by the finite
state space of a linear recurrence.

Equation (27) therefore makes all three `S_i` eventually periodic. Positive
eventual `R_ij` means no pair of sets is both finite, hence at least two
sets are infinite. Two infinite eventually periodic sets have positive
linear density, and their ordered cross-representations sum to `Omega(X²)`
through `2X`, contradicting the boundedness in (26).

This disproves an exact global mean-field rule such as
`R_ij(n)=1+o(1)` for all pairs of three or more fixed macro colors. It does
not rule out changing colors by stage, nonconstant weights, or an average
of many different `R_ij` that is flat only after summation in (16).

### Even two exactly unique complements force a self spike

Suppose two sets `X,Y ⊆ ℕ` satisfy `R_XY(n)=1` for **every** `n≥0`.
Then at least one of `r_X,r_Y` is not `O(log n)`; in fact, along a sequence
of targets at most `G`, one of the counts is at least `sqrt(G)`.

If one set is finite, the other has positive linear density by summing the
unique cross counts, and its self-convolution has a linear-size spike. If
both are infinite, `0` belongs to both and exactly one contains 1. Suppose
`1∈X` and put `g=min(Y\{0})≥2`. The exact factor step is

\[
 X=[0,g) + gX',\qquad Y=gY',\qquad R_{X'Y'}(n)=1.    \tag{28}
\]

For a direct proof, `X` contains `[0,g)` and `Y` contains `g`. Induct over
blocks `[tg,(t+1)g)`. At `tg`, the unique representation is either a new
`X` point, a new `Y` point, or one using earlier blocks. In the first case,
a point `tg+r∈Y`, `0<r<g`, would duplicate the representation of
`(t+1)g` as `tg+g=(g-r)+(tg+r)`. In the second case `tg+r∈Y` duplicates
`r+tg=0+(tg+r)`. In the third case the earlier representation persists
through the whole block. Consequently `Y` has only multiples of `g`, and
`X` is constant on each block. Dividing gives (28). The same step holds
with `X,Y` exchanged.

Iterate (28). After `r` steps, let `G=prod_{j≤r} g_j`, and let `P,Q` be
the products of the bases assigned to `X,Y`, respectively; `PQ=G`. Both
sets contain their finite mixed-radix digit pieces, since the residual sets
contain 0. At the number whose assigned digits are all `g_j-1` and other
digits are zero, reflection of each digit gives at least `P` ordered
`X+X` representations. The analogous target for `Y` gives `Q`; both
are at most `G-1`. Thus one count is at least `sqrt(G)`. The count itself
forces the target to tend to infinity, and `G→∞`, proving the claim.

For example, even-bit and odd-bit integers are exact unique complements,
but each has these large no-carry self spikes. Thus a finite number of
fixed full product tracks based on an exact complementary macro pair cannot
be saved by adding other colors. The claim here is for exact uniqueness at
**every** `n`; it is not asserted for all eventually unique pairs.

## 6. Repeated affine-subspace digits: a coupled-mask spike theorem

The next theorem addresses the proposed escape from products by coupling
all digits. It includes prime powers, changing characteristics, and planes
that are not field lines.

For `1≤j≤r`, let `q_j=p_j^{d_j}` and let `L_j=a_j+U_j` be **any** affine
`d_j`-dimensional subspace of `F_{p_j}^{2d_j}`. Encode its `2d_j`
prime-field coordinates as base-`p_j` digits, and concatenate the resulting
blocks of size `q_j²`. Every affine line in `F_{q_j}²` is a special case
after choosing an `F_{p_j}`-basis, but arbitrary `U_j` need not be linear
over `F_{q_j}`. Taking `r=1` and large `d_1` already permits a single
arbitrarily entangled half-dimensional `p`-ary subspace across all digits.
Put

\[
 P=\prod_jq_j,\qquad M=\prod_jq_j^2=P^2.
\]

Let `V ⊂ [0,M)` be the encoded product of these affine subspaces, so `|V|=P`, and let
`B ⊂ V` be an arbitrary mask of density `δ=|B|/P`; `B` need not factor,
may couple all levels, and may depend on the previous prefix.

**(a) Arbitrary density in characteristic at least 5.** If every `p_j≥5`,
then some ordinary `n<2M` satisfies

\[
 r_B(n)\ge \delta^2\,{P\over4^{\sum_jd_j}}
          \ge \delta^2 M^{\eta_5},\qquad
 \eta_5={1-\log4/\log5\over2}>0.                        \tag{29}
\]

The component-group sum of two product-subspace points has only `P` possible
targets, so one target has at least `|B|²/P` ordered pairs. Once that group
target is fixed, each of its `2 sum d_j` prime-field digit sums is either
the prescribed residue or that residue plus the prime. Thus the ordinary
integer sum has at most `4^(sum d_j)` possible values. Pigeonhole proves
(29), including all carries.

**(b) Density above one half in every characteristic.** For arbitrary
primes `p_j`, if `δ>1/2`, some ordinary `n<2M` satisfies

\[
 \boxed{r_B(n)\ge(2\delta-1)P^{1/8}
                     =(2\delta-1)M^{1/16}.}             \tag{30}
\]

Let `m_j≤2d_j` be the number of active coordinate functionals of `U_j`.
Select `h_j∈U_j` and a group target `z_j=2a_j+h_j`. If a coordinate of
`z_j` is `p_j-1`, the two corresponding ordinary digit values sum exactly
to `p_j-1`, not to a carried alternative.
Let `w_j` be the number of such **active** coordinates. For any choice of
`h=(h_j)`, group reflection is a bijection of `V`, hence at least
`(2δ-1)P` ordered pairs of `B` have group target `z`. Their ordinary sums
take at most `2^{sum_j(m_j-w_j)}` values.

For `p_j≥3`, a uniform `h_j` makes each active target digit uniform, so
there is a choice with `w_j≥m_j/p_j`. Its contribution to the quotient
`P/2^{sum(m-w)}` is at least

\[
 \left(p_j/2^{2-2/p_j}\right)^{d_j}\ge p_j^{d_j/8}.  \tag{31}
\]

The last inequality holds at 3 and improves with `p`.
For `p_j=2`, choose `d_j` independent active coordinates as pivots, and
assign each pivot 1 with probability `3/4`. Every other active coordinate
is a nonzero linear form of the pivots and equals 1 with probability at
least `3/8`. Some `h_j` therefore has

\[
 w_j\ge3d_j/4+3(m_j-d_j)/8,
 \qquad d_j-m_j+w_j\ge d_j/8,                          \tag{32}
\]

using `m_j≤2d_j`. Its contribution is at least `2^{d_j/8}`. Combining the
chosen `h_j`, (31), (32), and pigeonhole proves (30).

Consequently, if one set `A` contains translated masks `t_r+B_r` of the
above type at unbounded `M_r`, with `t_r≤M_r^C` for a fixed `C`, and either
`δ_r≥δ>0` in (29) or `δ_r≥1/2+ε` in (30), then `r_A(n)` is not
`O(log n)`. More generally, even a shrinking density in (29) is impossible
whenever `δ_r² M_r^eta_5/log(2t_r+2M_r+2)→∞`; the analogous condition in
(30) replaces the numerator by `(2δ_r-1)M_r^(1/16)`. The selected target
tends to infinity because `r_A(n)≤n+1`.
In particular, all local `q_j` may be fixed (even `q_j=2` or `5`), so
`q_j=o(log n)` at the spike targets. Large offsets, very sparse masks, and
languages with no dense affine-subspace branch of this type are not excluded.
For mixed characteristics, globally entangled structures not expressible as
such a product are also not covered.

## 7. One infinite coupled example, with a density repair

Let `A_*` consist of the finite base-25 words

\[
 a=\sum_{j\ge0}6x_j25^j,\quad x_j\in\{0,1,2,3,4\},
 \quad \sum_jx_j\equiv0\text{ or }1\pmod3.             \tag{33}
\]

The digit `6x` is exactly the encoding of the line `(x,x)` in `F_5²`.
The congruence couples all levels; it is not an independent digit product.
For `N_r=25^r-1`, there is no carry and each representation has
`x'_j=4-x_j`. A roots-of-unity filter gives

\[
 r_{A_*}(N_r)=
 \begin{cases}
  2\cdot5^r/3+O(1),&r\equiv1\pmod3,\\
  5^r/3+O(1),&r\equiv0,2\pmod3.
 \end{cases}                                            \tag{34}
\]

Indeed, the number of words with digit sum `a mod 3` is
`(5^r+2 Re(ω^{-a}(2+2ω+ω²)^r))/3=5^r/3+O(1)`, because
`|2+2ω+ω²|=1`. Thus the local prime is always 5 but the ordered self
spikes are `Theta(sqrt(N_r))`.

The mass and fixed-residue requirements alone do not repair this. There is
an explicit computable background `A_0` such that

\[
 |A_0\cap[0,X)|\sim\sqrt{X\log X},\qquad
 |\{a<X:a\in A_0,\ a\equiv b\pmod h\}|
       \sim h^{-1}\sqrt{X\log X}                         \tag{35}
\]

for every fixed `h,b`. One construction is as follows. Choose computable
rational `p_n∈[0,1]` within `(n+2)^(-2)` of
`(1/2)sqrt(log(n+2)/(n+1))` for all sufficiently large `n`. In the dyadic
block `[2^j,2^{j+1})`, set
`Q_j=lcm(1,...,floor(log_2(j+2)))`. For each residue modulo `Q_j`, enumerate
its positions and select a position when the floor of the cumulative sum of
its `p_n` weights increases. Counts in each residue and each partial block
differ from their weight sums by less than 1. For fixed `h`, eventually
`h|Q_j`; also `sum_{j≤log_2 X} Q_j=X^{o(1)}`. Since the main weights are
eventually decreasing and `sum_{n<X}p_n ~ sqrt(X log X)`, (35) follows.
All phase sums are rational and the rule is computable.

Now set `A=A_0 ∪ A_*`. Since `|A_*∩[0,X)|=O(sqrt X)`, (35) remains true
for `A`. Its mass is exactly the necessary mass for the single coefficient
`c=π/4` in (22), and every fixed residue is equidistributed. Nonetheless,
(34) is a nonnegative lower bound for `r_A(N_r)`, so this one infinite `A`
violates the desired limit by a power. The construction is a counterexample
to an inference from density, residue mixing, and small local `q`; it is
not an Erdős-66 witness.

## 8. One infinite set with logarithmic upper bound and calibrated windows

The next result combines the dense gadget with a **single** compatible set.
It satisfies several strong global necessary conditions, but deliberately has
holes. It therefore demonstrates the remaining all-`n` obstruction rather
than solving the specification.

### Theorem

For every `c>0` there is one `A⊂N` and an increasing sequence `N_j` with
`log N_j=(2β²/c)9^j+O(1)` for all sufficiently large `j`, such that:

* For every `X→∞` and every fixed modulus `h` and residue `a`,
  \[
   |A\cap[0,X)|\sim2\sqrt{c/\pi}\sqrt{X\log X},\qquad
   |\{x<X:x\in A,\ x\equiv a\pmod h\}|
       \sim{2\over h}\sqrt{c/\pi}\sqrt{X\log X}.       \tag{W1}
  \]
* **Every** target satisfies `r_A(n)=O_c(log(n+2))`; in particular no
  superlogarithmic self or cross spike survives anywhere.
* There are ordinary intervals `W_j` of length `9^j`, each with
  `min W_j~N_j`, on which the same coefficient works uniformly:
  \[
   \sup_{n\in W_j}|r_A(n)-c\log n|
      =O_c\bigl((\log N_j)^{3/4}\sqrt{\log\log N_j}\bigr). \tag{W2}
  \]
  There are also `z_j~N_j` with `r_A(z_j)=0`.

For computable `c`, `A` can be chosen computable. The windows occupy a
vanishing fraction of the integers, and the last clause makes it impossible
for this set to satisfy Erdős 66.

### A computable global background

Put `alpha=sqrt(c/pi)`. First construct a set `A_0` with (W1) and
`r_{A_0}(n)=O_c(log(n+2))`. For computable `c`, the following is a finite
search algorithm; for an arbitrary real `c` it is relative to an oracle
for `c`, and in particular proves existence.

Choose computable rational probabilities `p_n∈[0,1]` within `(n+2)^(-2)`
of `min(1,alpha sqrt(log(n+2)/(n+1)))`. Fix an integer `a>alpha+1` and
let `C=1000a²`. Begin with no points below 2. At stage `j≥1`, put
`N=2^j`, `E_j=2^floor(7j/16)`, and let `P` be the set of points chosen
below `N`. Search all subsets `H⊂[N,2N)` for one satisfying both:

1. For every `1≤h≤j`, `0≤b<h` and `N≤x≤2N`, the discrepancy between
   `|{u∈H:u<x, u≡b mod h}|` and the corresponding sum of the `p_u` is
   at most `E_j`.
2. For every `n<4N`, `r_H(n)≤Cj` and the one-orientation cross count
   `r_{H,P}(n)≤Cj`.

Choose the first such `H` in a fixed order, or choose the empty set if
none exists, and continue. All tests use rational arithmetic. We show
that a suitable `H` exists at all sufficiently large stages, whatever
the earlier choices were.

The `h=1` condition, and the empty fallback, imply inductively that
`|P|≤10a sqrt(N(j+2))`; also `p_u≤a sqrt((j+2)/N)` in the current block.
Temporarily select each `u∈[N,2N)` independently with probability `p_u`.
For each fixed `n`, the expected one-orientation cross count is at most
`10a²(j+2)`, and it is a sum of independent Bernoulli variables. The
unordered off-diagonal terms of `r_H(n)` are also independent and have
mean at most `a²(j+2)`. Chernoff bounds, with the stated `C`, make the
probability that any of the fewer than `4N` targets violates condition 2
tend to zero. Bernstein's inequality makes the probability of a failure
of condition 1 at a particular `(h,b,x)` at most
`2 exp(-Omega_a(N^(3/8)/sqrt(j)))`; there are only `O(j²N)` such tests.
Thus some finite candidate succeeds for all sufficiently large `j`.

The rational weight sums in each fixed residue are asymptotic to
`(2alpha/h)sqrt(X log X)`. For fixed `h`, the total discrepancy over
successful dyadic blocks is `O(X^(7/16))`, and the finite initial failures
are negligible. This proves (W1) for `A_0`. For a given `n`, the larger
summand belongs to at most two dyadic blocks: `max(x,y)∈[n/2,n]`.
Condition 2 therefore gives `r_{A_0}(n)=O_c(log(n+2))` for **all** `n`.

### Placing and guarding the line gadgets

Let `q_j=3^j`, `M_j=q_j²=9^j`, `k_j=floor(q_j/4)`, and take a Boolean
line union `D_j⊂[0,M_j)` satisfying (D3). A computable encoding of `F_{3^j}`
and an explicit relaxed version of (D1) allow a finite intercept search.
Choose integer `N_j` with

\[
 \log N_j=(2\beta^2/c)M_j+O(1).                         \tag{W3}
\]
For computable `c`, this can be done with powers of 2 and rational
approximations, without deciding the exact floor of a real number. Discard
finitely many initial stages so that `N_j/N_{j-1}≥10000` and
`M_j≤N_j/10000`; a computable version can simply skip any stage failing
these finite tests.

Define

\[
 a_j=\left\lfloor{N_j\over10M_j}\right\rfloor,\quad
 b_j=\left\lfloor{9N_j\over10M_j}\right\rfloor,\quad
 G_j=(a_jM_j+D_j)\cup((a_j+1)M_j+D_j)\cup(b_jM_j+D_j),
 \quad G=\bigcup_jG_j.                                 \tag{W4}
\]
The sparse placements give `|G∩[0,X)|=O_c(log(X+2))`. Set

\[
 W_j=[(a_j+b_j+1)M_j,(a_j+b_j+2)M_j-1],\qquad
 z_j=(a_j+b_j+4)M_j.                                   \tag{W5}
\]
Older gadgets, other current-stage pairings, and future gadgets miss these
targets by the separation in (W3). The two adjacent small clusters supply
the high- and low-carry parts of the cyclic count. Thus **exactly**

\[
 r_G((a_j+b_j+1)M_j+t)=2Q_{D_j}(t)\quad(0\le t<M_j),
 \qquad r_G(z_j)=0.                                     \tag{W6}
\]
This is an ordinary-integer identity, not a replacement of integer addition
by field addition.

To retain (W6) after adding the background, let `U_j=W_j∪{z_j}`. For
all `n∈U_j`, mark the larger member of every pair `x,y∈A_0` with `x+y=n`.
Also, for every `g∈G` with `n-g∈A_0`, mark `n-g`. Call the union of
these marks `R_j`, and define the **one** final set

\[
 A=(A_0\setminus\bigcup_jR_j)\cup G.                   \tag{W7}
\]
Any protected-target pair not entirely in `G` is destroyed: if neither
point is in `G`, its larger member is marked; if one is in `G`, the other
is marked. This remains true even when a marked point is restored by `G`.
Consequently `r_A(n)=r_G(n)` for all `n∈U_j`. The corresponding identity
for an arbitrary background `B`, gadget `G`, and protected target set `U`
is kernel-checked as `sumRep_guardedSet` in `GuardedWindow.lean`.

Every point of `R_j` is at least `N_j/20`: background--background marks
are at least `n/2`, and the closest gadget to `n~N_j` lies near `0.9N_j`.
Using the global bounds for `A_0` and `G` and `|U_j|=M_j+1`,
`|R_j|=O_c((log N_j)²)`. Only stages with `N_j≤20X` can affect a prefix
below `X`, and there are `O(log log X)` of them. Thus the symmetric
difference between `A` and `A_0` below `X` has size
`O_c((log X)² log log X)`, proving (W1) for `A`. Moreover, by
nonnegativity and `A⊂A_0∪G`,

\[
 r_A(n)\le r_{A_0}(n)+2(1_{A_0}*1_G)(n)+r_G(n)
          \le r_{A_0}(n)+3|G\cap[0,n]|
          =O_c(\log(n+2)).                             \tag{W8}
\]
Combining (D3), (W3), and (W6) proves (W2), with the **same** `c` in every
window; the holes follow from (W6). When `c` is computable, membership in
(W7) is decidable because only finitely many stages can affect any given
integer and all the stage searches are finite.

There is a simple reason this particular guarding method cannot be extended
to all targets while keeping `G` as sparse as in (W4):

\[
 \#\{n\le X:r_G(n)>0\}\le|G\cap[0,X]|^2=O_c((\log(X+2))^2). \tag{W9}
\]
Thus forcing `r_A(n)=r_G(n)` on all large `n` would leave almost all targets
unrepresented. A genuine all-scale construction must let the large
background contribute in a controlled way, or use a substantially denser,
compatible gadget family; (W2) alone is not such an extension.

## 9. The natural independent background fails at every large scale

The computable background above has only a global upper bound, not the
required asymptotic. Replacing it with the most natural independent random
set does not solve that problem. Fix `c>0`, `alpha=sqrt(c/pi)`, and select
integer `n` independently with probability

\[
 p_n=\min\!\left(1,\alpha\sqrt{\frac{\log(n+2)}{n+1}}\right). \tag{R1}
\]
Then `E r(n)~c log n`, and almost surely this one set has the two mass
properties (W1) and `r(n)=O(log(n+2))` for every `n`. Nevertheless there
is an `epsilon=epsilon(c)>0` such that, almost surely, **every sufficiently
large dyadic interval** `[N,2N]` contains at least `N^(1-I-o(1))` values
of `n` with `r(n)≤(c-epsilon)log n`, where `I<1/4` is defined below.
Moreover, on one event of probability 1, **every** hypothetical witness
`A`, even one chosen adaptively after seeing the entire sample `B`, must
satisfy `|(A△B)∩[0,X)|≥X^(1/2-o(1))`. In particular, no repair
with `O(X^(1/2-delta))` edits for a fixed `delta>0` can succeed.

For the proof, `E r(n)~c log n` follows from the Riemann integral
`integral_0^1 (x(1-x))^(-1/2) dx=pi`; endpoint truncation is harmless.
Chernoff and Borel--Cantelli give the mass, residue, and global upper
bounds, since for a fixed target its unordered off-diagonal pair
indicators are independent and have total mean `O(log n)`.

Write `S_n=sum_{a<b,a+b=n} X_a X_b`, so
`r(n)=2S_n+1_{2|n}X_{n/2}` and `lambda_n=E S_n~(c/2)log n`. Choose
`0<epsilon<c` so small that, with `u=epsilon/c`,

\[
 I={c\over2}\{u+(1-u)\log(1-u)\}<1/4.                 \tag{R2}
\]
For `n∈[N,2N]`, let `E_n` be the event
`S_n≤floor(((c-epsilon)log n-1)/2)`. By the Poisson approximation for a
sum of independent Bernoulli variables and Stirling's formula,

\[
 \Pr(E_n)=N^{-I+o(1)}                                   \tag{R3}
\]
uniformly in this interval; `E_n` implies the asserted lower deviation.
The approximation error here is `O(N^(-1)log^3 N)`, much smaller than the
probability in (R3).

For distinct targets `n,m`, there is an elementary covariance bound
requiring no independence between target counts:

\[
 |\operatorname{Cov}(1_{E_n},1_{E_m})|
 \le\sum_i p_i(1-p_i)p_{n-i}p_{m-i}.                   \tag{R3a}
\]
Out-of-range terms are zero, and diagonal matching edges may simply be
omitted. To prove it, couple two copies of the Bernoulli variables
coordinatewise, with correlation parameter `t∈[0,1]`: at each coordinate
use one common Bernoulli draw with probability `t` and otherwise use two
independent draws. Different coordinates remain independent.
For Boolean functions `f,g`, differentiating the resulting finite product
measure gives

\[
 {d\over dt}\mathbb E_t[f(X)g(Y)]
 =\sum_i p_i(1-p_i)\mathbb E_t[\Delta_i f(X)\Delta_i g(Y)],
\]
where `Δ_i f` means the difference between fixing coordinate `i` to 1 and
0. For `f=1_{E_n}`, changing `X_i` can change the event only when the
partner `X_{n-i}` is 1; the same holds for `g=1_{E_m}`. The two partner
indices are distinct because `n≠m`, so their indicators are independent
under this coupling. Integrating from `t=0` to `t=1` proves (R3a).
For `n,m∈[N,2N]`, splitting the sum at `i=min(n,m)/2` gives the uniform
bound `O(N^(-1/2)log^(5/2) N)`.

Let `B_N=sum_{n=N}^{2N}1_{E_n}`. By (R3) and the preceding joint bound,
Chebyshev gives

\[
 \Pr\{B_N<\tfrac12\mathbb E B_N\}\le
 N^{-1+I+o(1)}+N^{-1/2+2I+o(1)}.                      \tag{R4}
\]
The right side is summable over `N=2^j` because `I<1/4`. Borel--Cantelli
therefore gives `B_N≥N^(1-I-o(1))` in every sufficiently large dyadic
interval, almost surely.

For the repair assertion, call the random set `B` and write
`d(X)=|(A△B)∩[0,X)|`. Every changed representation target below `X` must
use a changed point and a point of `A∪B`, so there are at most
`d(X)|(A∪B)∩[0,X)|` such targets; this finite bound is kernel-checked as
`changed_sumRep_targets_le` in `GuardedWindow.lean`. Suppose first that `A`
is a witness with the **same** coefficient `c`. It must correct every lower
deviation for large enough `n`, hence for dyadic `N` and `X=2N+1`,

\[
 d(X)\bigl(|B\cap[0,X)|+d(X)\bigr)\ge N^{1-I-o(1)}.
\]
Since `|B∩[0,X)|=X^(1/2+o(1))`, this forces
`d(X)≥X^(1/2-I-o(1))`. The bound extends to all large `X` by monotonicity.
Take the intersection of the probability-one events for the countably many
choices `epsilon=c/2^ell`; then `I→0`, giving the claimed
`d(X)≥X^(1/2-o(1))` simultaneously for every possible `A`.

If the hypothetical witness has coefficient `c'≠c`, the density law (22)
already forces `d(X)=Omega(sqrt(X log X))`, because its counting-function
constant differs from that of `B`. Thus the repair conclusion covers any
nonzero coefficient. It remains a scoped no-go for this independent
background and sparse repairs, not for dependent macro colors or arbitrary
sets.

## 10. What remains and verification

A successful multiscale construction must specify one compatible sequence
of actual fibers `B_a` in (15), not a new independent gadget at each scale,
and prove the right side equals `c log n+o(log n)` **uniformly for all
ordinary `n`**, with the same `c`. It must allow old low digits to regain
all residues, satisfy (22)--(23), and control all nonnegative self and
cross-stage terms. The local theorem supplies an input to such a program;
none of the product, exact-complement, or dense-branch no-go results rules
out every possible sparse non-product coupling. Conversely, the finite
local theorem does not establish any Boolean all-scale extension lemma.

`lake build Submission` checks `ColorProductObstruction.lean`, including the
dyadic parity obstruction and prefix-product endpoint factorization/spread,
and `GuardedWindow.lean`, including the protected-target deletion identity
and the finite edit-support bound.
`python3 Submission/check_multicolor_complements.py` checks (3)--(4), the
Boolean collision bound, the dense-gadget expectation for all intercepts
and cyclic targets in `F_4` and `F_5` with both natural and permuted
encodings, the colored carry recurrence on all 773 small targets, and the
dyadic obstruction on 10,920 finite Boolean prefixes. It also checks the
base-25 spike formula, the two-target matching-dependency bookkeeping on
4,096 vertex states, coupled affine-product carry bounds including non-field
subspaces, and a two-stage guarded-window instance with 74 exact targets and
two holes. For instance,
at `(q,k)=(67,16)` the checked Boolean cyclic counts range from 154 to 332
around `k(k-1)=240`; this is only a finite example, not evidence of an
infinite limit. The computations use exact integer pair enumeration, not
FFT rounding or statistical extrapolation.
