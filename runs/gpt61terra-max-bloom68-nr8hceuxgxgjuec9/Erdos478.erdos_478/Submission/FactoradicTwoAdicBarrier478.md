# Factoradic zero phases and a simultaneous special-prime obstruction

## Outcome and scope

No disproof of Erdős 478 is obtained. In particular, no infinite family of
actual factorial sequences is shown to have a fixed positive deviation from
`1-1/e`. The file `Submission/Spec.lean` has not been changed.

There are two precise obstructions:

1. For the **ordinary** factorial-base digits of `a/p`, the zero digit cannot
   occur at a positive proportion of positions when `a != 0`: uniformly it
   occurs `O((p log p)^(2/3))` times before the terminal digit. On the other
   hand, Lebesgue-random phases in an arbitrarily small factorial cylinder
   around `1/p` have a Poisson zero count in the upper-half window. The
   rational grid is separated from that Poisson law in total variation by at
   least `(1-log 2)/4-o(1)`. There is an exact formula below showing which
   correlated nonzero grid phases are needed for the **full** factorial image.
2. On an unconditional infinite sequence of primes `p = 7 mod 8` with
   `ord_p(2)/p -> 0`, there are two rigorously constructed **synthetic** words.
   They both have an arbitrarily long true factorial prefix, exact Wilson
   reflection, the exact field-valued duplication identity, all factorial
   fixed-gap collision caps, pointwise equality with the true factorials in
   every multiplicative character of any prescribed bounded order, and the
   known `O(p^(7/8))` interval bound for every nonprincipal character. Yet one
   word has image density `1-1/e`, and the other has density

   \[
      1-e^{-1/2}\left(\frac34+\frac1{4e}\right)^2
       =0.5700223814419\ldots.                              \tag{S}
   \]

   Their separation is `0.0620981773866...`. Both words are explicitly
   required **not** to be the actual factorial word. Thus these particular
   congruence, duplication, character, and fixed-gap data—even in
   combination—cannot establish either a fixed-epsilon disproof or the
   original limit. The missing numerical recurrence is stated explicitly in
   §5. The special prime family is not a family of Mersenne primes; no
   assertion that infinitely many Mersenne primes exist is used.

The claims are proved below. No literature-wide novelty claim is made.

## 1. Ordinary factorial digits: the grid is not the Lebesgue phase

Let `p` be an odd prime, `q=p-1`, `m=q/2`, and

\[
 f_n=n!\pmod p\in\mathbb F_p^*,\qquad 0\le n\le q.
\]

For `x in [0,1)` define the ordinary factorial-base digit

\[
 d_{n+1}(x)=\left\lfloor(n+1)\{n!x\}\right\rfloor,
 \qquad 1\le n\le q-1.                                    \tag{1}
\]

Thus `0<=d_(n+1)<=n`. The factorial residues are the different tails
`p{n!/p}`; the size of their image is **not**, by itself, the number of
zero digits of the single expansion of `1/p`.

For `a in {0,...,q}` set

\[
 Z_p(a)=\sum_{n=m}^{q-1}{\bf1}_{d_{n+1}(a/p)=0}.
\]

The interval contains exactly `m` indices. Since `m+1<=n+1<=q`,

\[
 Z_p(0)=m,\qquad
 Z_p(a)=\#\{m\le n\le q-1:af_n=1\}\quad(1\le a\le q).  \tag{2}
\]

Indeed the least nonnegative residue of `a f_n` is 0 or 1 exactly when its
multiple by `n+1` is less than `p`. In particular

\[
 \frac1q\sum_{a=1}^q Z_p(a)=\frac12,\qquad
 \frac1p\sum_{a=0}^q Z_p(a)=\frac qp\longrightarrow1.    \tag{3}
\]

The zero phase has mass `1/p`, but its contribution to the second mean
approaches `1/2`; it is not a typical nonzero grid phase.

Let `C_p` be the factorial cylinder containing `1/p` with the digits
`d_2,...,d_m` fixed. Its length is `1/m!`, and `1/p` is not on its boundary.
For uniform `x in C_p`, the digits `d_(m+1),...,d_q` are independent, with
`P(d_(n+1)=0)=1/(n+1)`. Consequently, in total variation,

\[
 \mathcal L\!\left(\sum_{n=m}^{q-1}{\bf1}_{d_{n+1}(x)=0}\right)
 \longrightarrow\operatorname{Poisson}(\log 2),             \tag{4}
\]

with error `O(1/p)` to the displayed limiting law: the mean is
`H_q-H_m=log 2+O(1/p)` and the sum of the squared Bernoulli probabilities is
`O(1/p)`. These phases are all within `1/m!` of `1/p`.

Let `mu_p` be the law of `Z_p(a)` for uniform **nonzero** `a`. With the usual
`d_TV = sup_events |P-Q|`,

\[
 d_{\rm TV}(\mu_p,\operatorname{Poisson}(\log2))
 \ge\frac{1-\log2}{4}=0.07671320486\ldots.                 \tag{5}
\]

For a proof, `E_mu min(Z,2)<=E_mu Z=1/2`, whereas for
`X~Poisson(log 2)`,

\[
 E\min(X,2)=P(X\ge1)+P(X\ge2)=1-\tfrac12\log2.
\]

Use the test function `min(Z,2)/2`, which takes values in `[0,1]`. The same
lower bound, up to `O(1/p)`, separates the nonzero grid from the phase law in
(4). Thus even the first-moment calculation forbids transferring that
continuum Poisson law to the relevant rational grid.

### 1a. No macroscopic literal zero count on a nonzero grid phase

For any `a != 0`, and every integer `1<=H<q`,

\[
 Z_p(a)\le 1+\frac{H(H+1)}2+\frac{m-1}{H+1}
             \ll p^{2/3}.                                  \tag{6}
\]

To see this, order the occurrences in (2). Consecutive occurrences with
separation `h<=H` give distinct solutions to
`prod_(j=1)^h(n+j)=1`, a nonzero degree-`h` equation, so there are at most
`sum_(h<=H) h` of them. Consecutive gaps larger than `H` have total length
at most `m-1`. Take `H` of order `p^(1/3)`.

The same idea covers **all** pre-terminal digits. For `1<=T<=q-1`, put
`J=floor((p-1)/(T+1))`. Uniformly in nonzero `a`,

\[
 \#\{1\le n\le q-1:d_{n+1}(a/p)=0\}
 \le T-1+J+\frac{H(H+1)}2
       +\frac{p-1}{H+1}\sum_{j=1}^{J}\frac1j.              \tag{7}
\]

After the first `T-1` positions, a zero digit has
`(a f_n mod p)=j<=J`, and its position is at most `(p-1)/j-1`. Group by
`j`: the short consecutive gaps over **all** groups are bounded by
`sum_(h<=H) h`, while the total span of the long gaps is bounded by
`(p-1) sum_(j<=J) 1/j`. Taking
`T` of order `(p log(2p))^(2/3)` and `H` of order
`(p log(2p))^(1/3)` proves

\[
 \sup_{1\le a\le q}
 \#\{1\le n\le q-1:d_{n+1}(a/p)=0\}
 \ll (p\log(2p))^{2/3}=o(p).                               \tag{8}
\]

The eventual digits at and after the base `p` are zero because the rational
factorial expansion terminates; they are deliberately not included in (8).
Equation (8) rules out a linear bias in the **literal digit-zero count**;
it does not rule out a linear deviation of the factorial-image size.

### 1b. The exact full-image phase formula

Let `Z_o(a)` and `Z_e(a)` be the odd- and even-index parts of `Z_p(a)`, and
interpret `a^(-1)` and `-a^(-1)` as representatives in `1,...,q`. Wilson
reflection says

\[
 f_n f_{q-n}=(-1)^{n+1}.                                    \tag{9}
\]

For every nonzero `a`, the multiplicity of `a^(-1)` in the full list is
exactly

\[
 \boxed{\begin{aligned}
 R_p(a)
 &=\#\{1\le n\le q:f_n=a^{-1}\}\\
 &=Z_p(a)+Z_o(a^{-1})+Z_e(-a^{-1})
       -{\bf1}_{a f_m=1}+{\bf1}_{a=-1}.
 \end{aligned}}                                            \tag{10}
\]

The first term counts the upper half, the next two its Wilson-reflected
lower half; the midpoint was counted twice, and `f_q=-1` is the missing
endpoint. Therefore

\[
 |A_p|=\sum_{a\in\mathbb F_p^*}{\bf1}_{R_p(a)>0}.         \tag{11}
\]

This is the required digit/occupancy relation without replacing the
specification by a different digit conjecture. In particular, changing all
zero-digit data on a set `S` of nonzero rational phases can affect the
right side for at most `|S union S^(-1) union -S^(-1)|<=3|S|` values of
`a`. A bias localized at phase `0`, phase `1/p`, or any `o(p)` phase set
cannot alone force a macroscopic image bias. Formula (10) does **not** say
that the needed joint distribution on a positive proportion of phases is
known.

## 2. A simultaneous duplication, short-gap, and cyclotomic barrier

The next theorem is deliberately about nonfactorial words. Its force is
that *both* the target density and a fixed competing density occur under the
same listed information, on actual primes selected unconditionally.

### Theorem

There are increasing primes `p_k=7 mod 8`, divisors `d_k | (p_k-1)`, and
pairs of words

\[
 u^{(k,1)}_0,\ldots,u^{(k,1)}_q,
 \quad u^{(k,1/4)}_0,\ldots,u^{(k,1/4)}_q\in\mathbb F_{p_k}^*,
 \qquad q=p_k-1,
\]

with the following properties. Put `m=q/2`, `eta=f_m`, and
`H=(F_p^*)^(d_k)`.

* `d_k -> infinity`, `2 in H`, and `ord_p(2)/p <= 1/d_k -> 0`.
* For either word, `u_n=f_n` for `0<=n<=k`, and also `u_m=f_m`,
  `u_q=-1`; the word is **not** equal to the factorial word.
* At every index `u_n/f_n in H`. In particular `chi(u_n)=chi(f_n)`
  pointwise for **every** character whose order is at most `k`, whenever
  such a character exists. All multiplicative identities of the true word,
  including every duplication identity, therefore also agree in the
  quotient `F_p^*/H`.
* The following identities hold in the **full field**, not merely in a
  character quotient:
  \[
  u_n u_{q-n}=(-1)^{n+1}\quad(0\le n\le q),\qquad
  u_n u_{m+n}=\eta\,4^{-n}u_{2n}\quad(0\le n\le m).        \tag{12}
  \]
* If `c_g(u)=#{1<=n<n+g<=q:u_n=u_(n+g)}`, then
  \[
  c_1(u)=0,\qquad c_g(u)\le\min(g,q-g)\quad(1\le g<q).   \tag{13}
  \]
* Uniformly over all nonprincipal multiplicative characters and all index
  intervals `I subset {1,...,q}`,
  \[
  \left|\sum_{n\in I}\chi(u_n)\right|\ll p^{7/8}.        \tag{14}
  \]
  The implied constant can be taken independent of `k` after choosing the
  primes sufficiently large.
* Their image densities are
  \[
  \frac{|\{u^{(k,1)}_1,\ldots,u^{(k,1)}_q\}|}{p_k}
       \longrightarrow1-e^{-1},
  \qquad
  \frac{|\{u^{(k,1/4)}_1,\ldots,u^{(k,1/4)}_q\}|}{p_k}
       \longrightarrow 1-e^{-1/2}\Bigl(\frac34+\frac1{4e}\Bigr)^2.
                                                                    \tag{15}
  \]

For instance, the second synthetic density differs from the target by more
than `0.06` for all sufficiently large `k`, while the first is within every
fixed epsilon of the target. This is an indistinguishability theorem for
(12)--(14) and the stated prime/quotient data. It is **not** a disproof:
these words do not have the specified numerical multipliers
`u_n=n u_(n-1)`.

## 3. Proof: an exact-duplication parameterization

Fix `p=3 mod 4`, `d | q`, `H=(F_p^*)^d`, `h=q/d`, and write

\[
 m=q/2\text{ odd},\qquad r=(m-1)/2,\qquad \eta=f_m\in\{1,-1\}.
\]

The true factorials satisfy

\[
 f_n f_{m+n}=\eta\,4^{-n}f_{2n}\qquad(0\le n\le m).     \tag{16}
\]

Indeed `(m+j)=(2j-1)/2` in `F_p`. Select anchor values
`y_i in f_(2i) H` for `1<=i<=r`, fixing

\[
 y_1=f_2=2,\qquad y_r=f_{m-1}=-2\eta.                     \tag{17}
\]

Define

\[
 u_{2i}=y_i,\quad u_0=u_1=1,\quad u_m=\eta,\quad u_q=-1,
\]

and for `1<=n<=r` set

\[
 \begin{cases}
 u_n=-\eta 4^{-n}y_ny_{(m-n)/2},& n\text{ odd},\\
 u_{m-n}=4^n\eta^{-1}y_{n/2}/y_n,& n\text{ even},
 \end{cases}                                                \tag{18}
\]

then reflect `u_(q-n)=(-1)^(n+1)/u_n` for `1<=n<m`. The `n=1` formula
really is 1, by (17) and `eta^2=1`. The odd first-half indices are each
defined exactly once. Equations (18) enforce (12) for `n<=r`; the remaining
indices follow by reflection and `4^m=1`. Comparison with (16) shows
`u_n/f_n in H` at every index.

To retain a true prefix of length `K`, additionally pin `y_i=f_(2i)` at
`i=n/2` for even `n<=K` and at `i=n,(m-n)/2` for odd `n<=K`. There are
`O(K)` pinned anchors, and then `u_n=f_n` for `n<=K`. We always take
`p` large relative to `K`.

The dependency graph of the odd entries has one edge `i--phi(i)` for each
`i=1,...,r`, where

\[
 \phi(i)=\begin{cases}i/2,&i\text{ even},\\(m-i)/2,&i\text{ odd}.
          \end{cases}                                       \tag{19}
\]

This is a permutation, so its undirected degree is at most two. Each free
anchor affects at most six positions of the full word. Also, for every
fixed `j`, at most `O(2^j)` vertices lie on cycles of length at most `j`:
`2^j phi^j(i)=+/- i mod m`.

### 3a. The factorial coset input

For any nonprincipal multiplicative character, any interval `I`, and any
real `t`, the standard shift-and-Weil argument gives

\[
 \left|\sum_{n\in I}\chi(f_n)e^{itn}\right|\ll p^{7/8}.    \tag{20}
\]

For completeness, average `J=floor(p^(1/4))` shifts. After Cauchy, the
off-diagonal correlation of shifts `a<b` is the character of the
squarefree product `prod_(v=a+1)^b(X+v)`, apart from at most `a` zeros.
The Weil bound gives `O((b-a)sqrt(p)+a)`, and summing gives
`|sum| << J+p/sqrt(J)+p^(3/4)sqrt(J)`.

Character orthogonality and the parity twist then give, uniformly in every
coset `C` of `H`,

\[
 \#\{1\le i\le r:f_{2i}\in C\}=h/4+O(p^{7/8}),\qquad
 \#\{1\le n\le q:n\text{ odd},\ f_n\in C\}
       =h/2+O(p^{7/8}).                                    \tag{21}
\]

## 4. Two support laws with independent anchors

Fix `theta in {1,1/4}`. For now fix `d,K` and let `p -> infinity` through
any `p=3 mod 4` with `d | p-1`. In each coset `C`, choose a subset
`S_C` of size `s=floor(theta h)`; for `theta=1` take all of `C`. Choose the
free anchors **independently**, with each `y_i` uniform in its `S_C`, and
pin the `O(K)` anchors specified above.

The subsets can be chosen so that, simultaneously, for every multiplicative
character `chi` of `F_p^*` whose restriction to `H` is nonprincipal, and
for every coset `C`,

\[
 \left|\sum_{x\in S_C}\chi(x)\right|\ll\sqrt{h\log p},    \tag{22}
\]

and, for every `C,D` and bijection `T:C->D` of the form `T(x)=c x` or
`c/x`,

\[
 \#\{x\in S_C:T(x)\in S_D\}
 =s^2/h+O(\sqrt{h\log p}),                                \tag{23}
\]

except when `C=D` and `T` is the identity. These good subsets exist: take
independent uniform `s`-subsets of each coset. A swap changes (22) or (23)
by `O(1)`; a nonidentity `cx` has no fixed points and `c/x` has at most two.
Permutation bounded differences and a union bound over polynomially many
characters, coset pairs, and maps prove (22)--(23). The `O(1)` difference
between the exact same-coset expectation and `s^2/h` is absorbed.

Let `S(u)={u_1,...,u_q}`. For either fixed `theta`, with these subsets,

\[
 \frac{\mathbb E|S(u)|}{p}\longrightarrow
 \alpha_\theta:=1-e^{-1/2}
      \left(1-\theta+\theta e^{-1/(4\theta)}\right)^2.    \tag{24}
\]

Here the expectation is over the independent **free anchors**, not over
factorials. A proof of (24), including the dependence between even and odd
entries, follows.

Fix a target `a in F_p^*`. The two even-entry ways to hit it are an anchor
`y_i=a` or `y_i=-a^(-1)`. Since `p=3 mod 4`, these are distinct. Exclude
`a=+/-1` and the `O(K)` targets hit by a pinned even entry or by an odd
entry depending only on pinned anchors. For the other targets, condition
on the absence of even hits. By (21), if `A_a=1_(a in S_(aH))` and
`B_a=1_(-a^(-1) in S_(-a^(-1)H))`, the even miss probability is

\[
 v^{A_a+B_a}+o(1),\qquad v=e^{-1/(4\theta)},               \tag{25}
\]

uniformly in the target. The two marginal averages of `A_a,B_a` tend to
`theta`, and their joint average tends to `theta^2` by (23) for the
involution `a -> -a^(-1)`. Thus the average of (25) tends to
`(1-theta+theta v)^2`.

Conditioning on the even miss leaves the free anchors independent, each
uniform on its `S_C` with at most two values removed. An odd first-half
entry is a scalar times a product or a ratio of the two anchors on one edge
of (19); its reflection is its inverse. First omit the at most one loop
and the `O(K)` edges touching pinned anchors. Apart from the already
excluded deterministic hits, each of these omitted positions hits a target
with probability `O(1/h)`. For an edge with two distinct free endpoints,
(23) gives target-hit probability `(1+o(1))/h`, uniformly for compatible
odd positions, except when the equation induces the identity map on one
coset. The latter can only be a ratio equal to 1. Each edge has at most two
targets producing this exception. Thus, after discarding `o(p)` targets,
at most `sqrt(h)` exceptional edges remain for a target, costing `o(1)`.
By the odd part of (21), the mean number of the remaining target hits is
`1/2+o(1)`. The exclusion of `a=+/-1` also ensures that the two positions
on the same edge cannot both hit `a`.

For each fixed `j`, additionally remove the `O(2^j)` short-cycle edges.
Their hit probability is `O_j(1/h)` per edge. The eligible edge graph has
bounded degree, and any `j` distinct edges form a forest. An edge equation
determines one endpoint after the other is chosen, so a collection of `j`
specified hits has probability `O_j(h^(-j))`. There are `O_j(h^(j-1))`
overlapping ordered collections; vertex-disjoint collections factor
because the anchors are independent. The `j`th factorial moment therefore
tends to `(1/2)^j`. Bonferroni yields conditional odd miss probability
`e^(-1/2)+o(1)`. Averaging over targets gives (24). This proof does not
assume independence of the even and odd entries.

Changing one anchor changes at most six word positions. Bounded
differences therefore give, for any fixed `rho>0`,

\[
 \Pr\bigl(||S(u)|-\mathbb E|S(u)||>\rho p\bigr)
    \le2e^{-c\rho^2 p}.                                   \tag{26}
\]

Similarly, for a character nontrivial on `H`, (22), independence, and the
bounded number of pinned or loop entries give an interval-sum expectation
`O(sqrt(d p log p)+K)`. Bounded differences and a union bound over at most
`p^3` character/interval pairs show that (14) fails with probability at
most `exp(-c p^(3/4))`, for fixed `d,K` and large `p`. If `chi` is trivial
on `H`, (14) instead follows directly from the pointwise equality with
`chi(f_n)` and (20).

## 5. Enforcing every collision cap without losing the support laws

It remains to enforce (13) **simultaneously** with (12), (14), the prefix,
and either support law. This is where an ordinary high-probability argument
alone would be insufficient. We use the asymmetric Lovász local lemma on
the independent free anchors, after fixing good subsets as above.

A word entry in (18) is a scalar times a monomial in at most two anchors,
with exponents in `{-2,-1,0,1,2}`. For counting exponent vectors, temporarily
represent the positions `1` and `q-1` by their monomials from (18) and
reflection, before pinning `y_1,y_r`; they become the prescribed constants
after those pins. The nonconstant exponent vectors are then distinct:
even entries have vectors `+/-e_i`; an odd edge has
`+/- (e_i+e_phi(i))` when `i` is odd and
`+/- (e_phi(i)-e_i)` when `i` is even. Two distinct edges have the
same unordered endpoints only in a two-cycle. Such a cycle cannot have two
even vertices or two distinct odd vertices, and the mixed product and
ratio vectors are not equal up to sign. An odd loop has vector `+/-2e_i`.
The midpoint and endpoint contribute only two constant positions.

After pinning `O(K)` anchors, at most `O(K)` positions involve a pinned
anchor. An affected vector has at most one remaining variable; an
unaffected vector of that form occurs at most once. Hence there are only
`O(K^2)` pairs of positions whose equality becomes a formal identity.
Each such identity also holds for the actual factorial anchors, so for
any gap `g` the number of forced identities is at most the true
`c_g(f)<=g`; for `g=1` it is zero. Here `h>4`, so distinct exponent
differences in `[-4,4]` do not become zero modulo `|H|`.

For any **nonidentity** pair, conditional on all other free anchors, its
collision equation has at most four solutions for one anchor. Therefore
its probability is at most

\[
 \delta=4/s\ll_d 1/p.                                      \tag{27}
\]

Let `L=floor(log p)`. Eventually `L` exceeds twice the total number of
forced identities. Make a bad event for every nonidentity collision at a
gap `g<=L`. Also make a bad event `u_(2K+1)=f_(2K+1)`; its two anchors are
free when `p` is sufficiently large relative to `K`, so it too has
probability at most (27). Avoiding this last event ensures the word is
not the factorial word. Each short event uses at most four anchors and has
only `O(L)` short-event neighbors: each anchor affects at most six word
positions.

For `g>L`, let `B_g` be the event `c_g(u)>g`. At a fixed gap, each position
occurs in at most two pairs; consequently the dependency graph of the
nonidentity pair events has bounded degree, at most 48. It can be colored
with 49 colors, within each of which the pair events are independent. The
forced identities are `O(K^2)<g/2`, so a Chernoff bound in one color gives
uniformly

\[
 \Pr(B_g)\le49\left(\frac{C_d}{g}\right)^{g/98}
 \qquad(g>L).                                               \tag{28}
\]

For fixed `d,K`, the right side is smaller than `p^(-A)` for **any fixed**
`A` once `p` is sufficiently large, uniformly in `g>L`.

Let `G` be the union of the support-deviation and character-bound failures
from §4, with support tolerance `1/K`. Its probability is
`exp(-c_K p^(3/4))`. Give each short event local-lemma weight `2 delta`.
There are at most `p L+1` short events, and the product of all their
`(1-2 delta)` factors is at least `p^(-C_d)` for a suitable fixed `C_d`.
Give each `B_g` and `G` weight `p^(-C_d-3)`. By (28), their probabilities
are eventually below `p^(-2C_d-4)`, so each satisfies the local-lemma
inequality even if it is treated as dependent on **all** short events.
The sum of all long/global weights is `o(1)`. Each short event has only
`O(L)` short neighbors, so its local-lemma right side is
`2 delta(1-o(1))>=delta`. The asymmetric local lemma gives positive
probability of avoiding all these bad events.

Thus the chosen word has the exact duplication and Wilson identities,
its true prefix, the target support density up to `1/K`, (14), and all
(13). This argument is repeated separately for `theta=1` and `theta=1/4`.
No factorial randomness or prime-infinitude assumption is used.

## 6. The unconditional prime sequence

Let `D_k` be the odd part of `lcm(1,...,k)` and set `d_k=2D_k`. Put

\[
 L_k=\mathbb Q(\zeta_{D_k},2^{1/D_k}).
\]

The extension `L_k/Q(zeta_D)` has odd degree: its Galois group embeds in
`mu_D`. Every quadratic subfield of `L_k` is therefore contained in
`Q(zeta_D)`, which is unramified at 2. All three quadratic subfields of
`Q(zeta_8)` ramify at 2; hence
`L_k intersect Q(zeta_8)=Q`. Chebotarev applied to the compositum gives a
positive-density set of primes splitting in `L_k` and congruent to
`7 mod 8`.

For these primes, `D_k | p-1`, `v_2(p-1)=1`, and 2 is both a `D_k`th
power and a square. Therefore 2 is a `(2D_k)`th power,
`d_k | p-1`, and `ord_p(2)<=h=(p-1)/d_k`. Every character of order at
most `k` that exists modulo `p` has order dividing `2D_k`.

For each `k`, first fix this finite field and then choose `p_k` arbitrarily
large in its Chebotarev set, larger than all previous primes and the
thresholds in §§3--5. For example, also require `d_k,k<=p_k^(1/100)`.
This diagonal choice is unconditional and yields all the limits in the
theorem. It does **not** yield `ord_p(2)=O(log p)` or an infinite Mersenne
prime family. Also `v_2(p-1)=1` throughout this construction: it does not
rule out an argument that essentially requires arbitrarily large 2-power
divisibility of `p-1`, or extra field-valued identities not listed in the
theorem.

## 7. Exact checks and the remaining gap

The following commands use only the Python standard library:

```
python3 Submission/check_factoradic_2adic_barrier_478.py
python3 Submission/check_factoradic_duplication_pair_478.py
python3 Submission/check_factoradic_full_barrier_478.py
```

The first exhaustively checks (2), (6), (7), and (10) at small primes and
independently constructs a second, simpler family of Wilson/short-gap
models (which does not enforce duplication). The second tests the exact
field-valued duplication parameterization with two anchor laws. The third
checks Wilson, duplication at **every** index, all projected cosets, a true
prefix, and **every** gap cap simultaneously for actual finite primes.
For `p=131071=2^17-1`, `d=6`, and a true prefix of length 4, it finds:

| word | support / p | limiting synthetic target | distinct consecutive multipliers |
|---|---:|---:|---:|
| actual factorials | 0.632290896 | not asserted | 131070 |
| synthetic, `theta=1` | 0.632702886 | 0.632120559 | 82812 |
| synthetic, `theta=1/4` | 0.570431293 | 0.570022381 | 82968 |

The same full check at the non-Mersenne prime `p=1000039` and `d=6`,
`K=4` gives actual ratio `0.632047350` and synthetic ratios `0.631602368`
and `0.570304758`, respectively. These finite checks do not prove the
asymptotics or the Chebotarev theorem. The independently scanned Mersenne
prime `2^31-1` has actual ratio
`1357475164/2147483647 = 0.632123632651...`; one prime cannot establish an
infinite deviation.

The remaining arithmetic requirement is the actual recurrence
`u_n=n u_(n-1)` for **every** index, equivalently all its nonzero-target
factorial-ratio equations. The synthetic words are expressly chosen to
fail it. Neither the local lemma nor (12)--(14) supplies the needed
positive-density joint rational-phase correlation in (10), so this note
makes no claim that the Spec is false.
