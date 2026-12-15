# Erdős 478: prime-grid factorial digits, carries, and automatic relations

## Status and main findings

Let `p` be an odd prime, `q=p-1`, `f_n=n! mod p`, and

\[
 A_p=\{f_n:1\le n\le q\},\qquad S_p=|A_p|.
\]

**The limit `S_p/p -> 1-1/e` is neither proved nor disproved here.** No
unconditional infinite prime family with a fixed positive deviation of
`S_p/p` from `1-1/e` is obtained. In particular, the conditional disproofs
below have unproved automaton or support-structure hypotheses. The literal
zero digit of `a/p`, the zero in the adaptive candidate-digit set, and the
support of `n!` are kept distinct.

The results of this investigation are:

* The **entire nonzero numerator grid** has an exact prime-specific
  factorial-digit description. If `W_p=((p-1)!+1)/p` is the Wilson quotient,
  the ranks of the digit prefixes of `a/p`, `1<=a<p`, are precisely
  `W_p-1,2W_p-1,...,(p-1)W_p-1`. Successive numerators are related by an
  explicit mixed-radix carry of `W_p`. A reduction modulo `p` gives an exact
  `p^2` carry constraint, but it is much weaker than the full rank constraint.
  This remains valid for Wilson primes, where `W_p` is `0 mod p`.
* For **any consecutive digit block**, the total-variation distance between
  the full nonzero rational grid and the independent Lebesgue digit law is
  given by an exact formula, including the case where its radix product is
  greater than `p`. In particular two late consecutive digits have distance
  `1-o(1)`, even though the next result gives useful coarse transference.
* For any fixed finite set of **bounded offsets**, all nonzero numerators and
  a macroscopic set of starting indices satisfy an unconditional
  **box-discrepancy transfer** with average error `O((log p)^r/p)` for `r`
  digits. It transfers certain mesoscopic rare boxes relatively, but not a
  singleton-size digit event, an adaptive past, or `O(p)` simultaneous
  digit restrictions. There are explicit rational-index resonances and an
  infinite prime family with a different two-zero statistic at its natural
  microscopic scale.
* A Dirichlet construction forces **any fixed finite collection** of actual
  factorial values simultaneously into prescribed macroscopic intervals and
  prescribed additive residue classes, while also imposing any fixed
  compatible prime progression. This yields an unconditional exclusion of a
  fixed Presburger formula for `A_p` on a prime-density-one set. A different,
  explicitly conditional consequence is that bounded-piece periodic support
  on a density-one set would produce an exceptional sequence with
  `S_p/p -> 1`, and hence disprove 478. The required bounded-piece structure
  is not known.
* For any fixed input base, even under a **prime-only promise**, no finite
  automaton recognizes the full factorial residue graph or all running
  supports. For the final support, any automaton with an all-reject
  prime-unit suffix is unconditionally excluded on a density-one prime set;
  so are reset automata with no zero-track cycle outside their reset class.
  A separate theorem gives a finite computable set of rational possible
  limits along primes close to powers of the base for an automatic
  **cardinality graph**. A mixing hypothesis gives a conditional rational
  subsequence from automatic **membership** itself; a zero-track reset gives
  the stronger conditional conclusion `limsup S_p/p=1`, with positive-density
  prime families arbitrarily close to 1. Neither hypothesis is known for the
  actual support. Membership automaticity does not formally imply
  automaticity of a row-count graph.

The full-grid box theorem and the prime-promise automaton arguments below do
not use any postulated equidistribution at factorial or singleton scales.
The Fourier expansions are finite, and all uses of Dirichlet, the prime number
theorem in progressions, and Chebotarev hold the modulus or number field
fixed before increasing the prime bound. No literature-wide novelty claim is
made. `Submission/Spec.lean` was not edited.

## 1. Exact prime-dependent mixed-radix carries

For `x in [0,1)` and `k>=2`, let

\[
 d_k(x)=\left\lfloor k\,\{(k-1)!x\}\right\rfloor,
 \qquad 0\le d_k(x)<k.
\]

These are the usual factorial-base digits: the first `k-1` digits specify a
cylinder of length `1/k!`. For `1<=a<=q`, put

\[
 r_n(a)=[a n!]_p\in\{1,\ldots,q\},\quad 1\le n\le q,\qquad
 r_p(a)=0,
\]

where brackets denote least nonnegative residue. The exact recurrence is

\[
 d_{n+1}(a/p)=\left\lfloor\frac{(n+1)r_n(a)}p\right\rfloor,
 \qquad
 r_{n+1}(a)=(n+1)r_n(a)-p\,d_{n+1}(a/p).                 \tag{1.1}
\]

In particular Wilson's theorem gives

\[
 r_q(a)=p-a,\qquad d_p(a/p)=p-a.                          \tag{1.2}
\]

This last digit is a *prime-dependent* restriction, not an independent
uniform digit once the numerator is fixed. More generally, for any integer
`N>=2`, the last digit of `1/N` at base `N` is `(N-1)! mod N`;
Wilson's theorem says that it is `N-1` if and only if `N` is prime. For
composite `N` with `N != 4` it is `0`, while it is `2` for `N=4`.

Define the Wilson quotient `W_p=(q!+1)/p`, a positive integer, and the
rank of the digits through base `q` by

\[
 C_p(a)=\sum_{k=2}^{q} d_k(a/p)\,\frac{q!}{k!}
       =\left\lfloor\frac{a q!}{p}\right\rfloor.
\]

Since `q!=p W_p-1` and `0<a/p<1`,

\[
 \boxed{\quad C_p(a)=a W_p-1,\qquad d_p(a/p)=p-a.\quad}    \tag{1.3}
\]

Conversely, independent admissible digits `d_2,...,d_p` are the prefix of
the factorial expansion of one of the `a/p`, `1<=a<p`, **if and only if**

\[
 1\le d_p\le q,\qquad
 \sum_{k=2}^{q}d_k\frac{q!}{k!}=(p-d_p)W_p-1.            \tag{1.4}
\]

Here “prefix” is meant with the standard terminating convention. The
converse follows because the rank through base `p` is
`p C+d_p=(p-d_p)q!`. Thus (1.4) is an exact integer condition, not only a
necessary congruence. Equivalently, the `q` nonzero phases form the arithmetic
progression of ranks

\[
 W_p-1,\ 2W_p-1,\ \ldots,\ qW_p-1
 \quad\text{among }0,\ldots,q!-1.                        \tag{1.5}
\]

The addition of one to the numerator is exactly the following factorial
odometer. For `1<=a<q`, start with `c_q=W_p`; for `k=q,q-1,...,2` set

\[
 u_k=d_k(a/p)+c_k,\quad
 d_k((a+1)/p)=u_k\bmod k,\quad c_{k-1}=\lfloor u_k/k\rfloor.
\]

The final carry is `c_1=0`, and the terminal digit decreases by one. The
vanishing final carry follows from `C_p(a+1)<q!`. The states and the large
addend depend on `p`; (1.5) does not assert a uniform finite-state machine.

### 1.1 A `p^2` constraint, and why it does not capture the grid

For `1<=n<=p`, put

\[
 T_n(a)=\left\lfloor\frac{a n!}{p}\right\rfloor\pmod p.
\]

Thus `r_n(a)+p T_n(a)` represents `a n! (mod p^2)`. Then (1.1) gives the
genuine base-`p` carry equation

\[
 T_{n+1}(a)\equiv(n+1)T_n(a)+d_{n+1}(a/p)\pmod p.         \tag{1.6}
\]

For `n<p`, every `n!` is a `p`-adic unit. Iterating (1.6), using
`T_1(a)=0`, `q!=-1 (mod p)`, and
`T_q(a)=aW_p-1 (mod p)`, yields

\[
 \boxed{\quad
 \sum_{k=2}^{q}\frac{d_k(a/p)}{k!}
       \equiv 1+W_p\,d_p(a/p)\pmod p.\quad}              \tag{1.7}
\]

The inverses in (1.7) are in `F_p`. This is also the reduction of the
integer equation (1.4). It is not sufficient for that equation. To quantify
the loss, let `nu` be the product law in which `d_k` is uniform on
`{0,...,k-1}`. The exact grid event (1.4) has probability

\[
 \nu(E_{\rm grid})=\frac{q}{p!},                          \tag{1.8}
\]

and the grid digit-vector law is exactly `nu` conditioned on this event.
If `W_p` is nonzero modulo `p`, for each prefix there is exactly one choice
of `d_p` satisfying (1.7), so `nu(E_lin)=1/p`. If `W_p=0 (mod p)`, then
for `p>=5`

\[
 \frac{p-3}{(p-2)(p-1)}\le\nu(E_{\rm lin})\le\frac1{p-1}. \tag{1.9}
\]

Indeed, after the other digits are fixed, at most one of the `p-1` choices
of `d_(p-1)` works; as `d_(p-2)` varies, at most one of its `p-2` choices
can make the required `d_(p-1)` the missing residue. Thus (1.9) covers the
Wilson-prime case without dividing by `W_p`. The linear constraint has
probability `(1+O(1/p))/p`, whereas (1.8) is factorially smaller.

There are `p!` equally likely digit vectors through base `p`. Including the
zero numerator, the `p` grid vectors are exactly the rank multiples of
`q!`, so their law is the independent digit law conditioned on an event of
probability `1/q!`; its total-variation distance from the unconditioned law
is exactly `1-1/q!`. For the nonzero grid it is `1-q/p!`. These are finite
identities. They do not imply that every lower-dimensional statistic has a
large error, but they rule out an unqualified metric-to-grid transfer.

### 1.2 Exact law for any consecutive block

Let `1<=n<p`, let `r>=1`, and put

\[
 M=\prod_{j=1}^{r}(n+j),\quad q=uM+s,\quad 0\le s<M.
\]

`M` is an integer; the block may even extend beyond base `p`. Consider the
joint law of `d_(n+1),...,d_(n+r)` for a uniform nonzero numerator `a`, and
compare it to the independent uniform digit law for Lebesgue-random `x`.
With `d_TV=sup_events |P-Q|`,

\[
 \boxed{\quad d_{\rm TV}=\frac{s(M-s)}{qM}.\quad}        \tag{1.10}
\]

**Proof.** Since `n!` is invertible, `r_n(a)` runs through `1,...,q`.
A digit block is in bijection with the mixed-radix rank
`j=floor(M r_n(a)/p)`, `0<=j<M`. Its `M` Lebesgue probabilities are all
`1/M`. The `q` grid ranks have exactly `s` multiplicities `u+1` and `M-s`
multiplicities `u`. This follows by counting integers in the `M` intervals
`[jp/M,(j+1)p/M)` and removing the point `0`; it also covers `M>q`.
Taking half the sum of absolute differences gives (1.10). □

In particular the distance is `O(M/p)` when `M=o(p)`, and is exactly
`1-q/M` when `M>=q`. Hence a consecutive block of two digits with
`n>=alpha p` has total-variation distance `1-o(1)` from the Lebesgue block,
for any fixed `alpha>0`. Even one late digit need not have small total
variation: if `n+1~t p` with `1/2<t<1`, its distance tends to

\[
 \frac{(1-t)(2t-1)}t,
\]

which is maximized at `t=1/sqrt(2)` with value `3-2sqrt(2)`. This concerns
all digit values, not just digit zero.

## 2. The actual support and the two meanings of digit zero

Put `m=q/2`. For `a in F_p^*`, define

\[
 Z(a)=\#\{m\le n\le q-1:d_{n+1}(a/p)=0\},
\]

and let `Z_o(a)` and `Z_e(a)` count the odd and even `n` respectively. Since
`n+1>p/2`, (1.1) shows

\[
 d_{n+1}(a/p)=0\quad\Longleftrightarrow\quad a f_n=1\pmod p.
                                                                  \tag{2.1}
\]

Wilson reflection `f_n f_(q-n)=(-1)^(n+1)` therefore implies the **exact**
Boolean identity

\[
 \boxed{\quad a^{-1}\in A_p\iff
 Z(a)>0\ \text{or}\ Z_o(a^{-1})>0\ \text{or}\
 Z_e(-a^{-1})>0\ \text{or}\ a=-1.\quad}                  \tag{2.2}
\]

The reflected midpoint creates no extra value: it is fixed by the relevant
signed inversion. The last term accounts for `f_q=-1`. In consequence,
with `a` uniform on `F_p^*`, 478 is equivalent to

\[
 \Pr\bigl(Z(a)=Z_o(a^{-1})=Z_e(-a^{-1})=0\bigr)
 \longrightarrow e^{-1}.                                  \tag{2.3}
\]

The endpoint `a=-1` changes the probability by at most `1/q`. This is a
**joint, same-prime, three-phase** statement. The three counts are not
assumed independent. An independent Poisson limit with respective means
`1/2,1/4,1/4` would suffice for (2.3), but is not necessary and is not proved.
Already `E Z= m/q=1/2` exactly.

For comparison, the continuum digits in the same window are independent,
with mean `H_q-H_m -> log 2`; their zero count tends to
`Poisson(log 2)`. The count law for the nonzero grid has total-variation
liminf at least `(1-log 2)/4`: use the bounded test `min(Z,2)/2`, noting
that its grid expectation is at most `1/4`, whereas for
`X~Poisson(log 2)`, `E min(X,2)=1-(log 2)/2`. This previously observed
obstruction does not determine (2.3).

The **adaptive** zero digit from earlier work is different. Set

\[
 B_n=\{f_j^{-1}:1\le j\le n\},\quad B_0=\varnothing,\qquad
 \Delta_n=\{1-(n+1)!b:b\in B_n\}\subset\mathbb F_p
\quad(0\le n\le q-1).
\]

For `1<=n<=q`, `|Delta_(n-1)|=|B_(n-1)|` and
`0 in Delta_(n-1)` exactly when `f_n^{-1}` has already appeared. Writing
`t=1-1/q` and `u_n=q-|B_n|`, the exact update gives

\[
 \frac{u_q}{q}=t^q+
 \frac1q\sum_{n=1}^{q}t^{q-n}
 \left({\bf1}_{0\in\Delta_{n-1}}
               -\frac{|\Delta_{n-1}|}{q}\right).           \tag{2.4}
\]

Thus the weighted signed bias in (2.4) is `o(q)` **if and only if** 478
holds. No statement about the literal count `Z(a)` alone implies it. The
candidate set itself obeys the causal recurrence

\[
 \Delta_{n+1}=(n+2)\Delta_n-(n+1)\ \cup\ \{-(n+1)\}
 \qquad(0\le n\le q-2).                                  \tag{2.5}
\]

It depends on the actual past, which is the central difficulty not removed
by the full-grid averaging below.

## 3. Full-grid transference, and exactly where it fails

### 3.1 A finite-frequency box theorem

Fix integers `r>=1` and `0=d_1<d_2<...<d_r=D`, and fix `alpha>0`.
For any set `I` of integers satisfying

\[
 \alpha p\le n,\qquad n+D\le p-1,
\]

let `mu_(p,n)` be the joint law, for uniform `1<=a<p`, of

\[
 U_{n,j}(a)=\frac{d_{n+d_j+1}(a/p)}{n+d_j+1}\in[0,1),
 \qquad 1\le j\le r.
\]

Let `nu_(p,n)` be the joint law of these normalized digits for a
Lebesgue-uniform phase `x`. The coordinates under `nu_(p,n)` are independent
but are discrete, not continuous. If `B` ranges over axis-parallel boxes in
`[0,1)^r`, then, for `p>D`,

\[
 \boxed{\quad
 \sum_{n\in I}\sup_B|\mu_{p,n}(B)-\nu_{p,n}(B)|
 \ll_r D(\log(2p))^r+\frac{|I|}{\alpha p}.
 \quad}                                                       \tag{3.1}
\]

The boxes can vary arbitrarily with `p` and `n`, but cannot depend on the
sampled numerator `a`. For fixed `r,D,alpha` and `|I|` comparable to `p`,
the average discrepancy is `O((log p)^r/p)`. Thus deterministic boxes whose
average volume is much larger than `(log p)^r/p` transfer **relatively**
after averaging over such an index set. For example, `r` sides of width
`p^(-gamma)` are covered when `gamma<1/r`. Equivalently, for any fixed
`epsilon>0`, all but `O(p^(1-epsilon)(log p)^r)` starting indices have box
discrepancy at most `p^(-1+epsilon)`.

*Proof.* First include numerator `a=0`, and use the phases

\[
 Y_j(a)=\{a(n+d_j)!/p\},\qquad
 P_d(X)=\prod_{i=1}^{d}(X+i),\quad P_0=1.
\]

Write `e_p(t)=exp(2 pi i t/p)`, `e(t)=exp(2 pi i t)`, and let `|h|_p`
be the least absolute residue of `h (mod p)`. For
`h=(h_1,...,h_r) in F_p^r`, exact finite orthogonality and the nonvanishing
of `n!` give

\[
 \frac1p\sum_{a=0}^{p-1} e_p\!\left(a\sum_j h_j(n+d_j)!\right)
 ={\bf1}_{\sum_j h_jP_{d_j}(n)=0}.                         \tag{3.2}
\]

For `h!=0`, the polynomial on the right is nonzero of degree at most `D`:
the degrees `d_j` are distinct. Hence it has at most `D` roots in `F_p`.
The integers in `I` are distinct modulo `p`.

For any interval of the `p`-point grid, its normalized discrete Fourier
coefficients have absolute value at most `C/max(1,|h|_p)`, with
`sum_h C/max(1,|h|_p)=O(log(2p))`. Expand the indicator of each grid box by
its **finite** Fourier transform, bound the coefficients by these universal
majorants, take the supremum over boxes, and sum over `n`. The nonzero
frequencies contribute at most `O_r(D(log(2p))^r)`; the zero frequency is
the product of the grid side lengths. This also permits a different box
for every `n`.

Each `U_(n,j)` differs from `Y_j` by less than `1/(alpha p)`. Every individual
`Y_j` is uniform on the full `p`-grid, so moving a box boundary by this amount
costs `O_r(1/(alpha p))`. The same bound compares the independent
Lebesgue-digit law with box volume. Finally, excluding `a=0` changes any
probability by at most `1/p`. These give (3.1). No infinite Fourier series,
absolute convergence, or local equidistribution assumption is used. □

This theorem is deliberately weaker than a total-variation statement:
(1.10) says the late two-digit total variation is nearly one. At the zero
of each of `r` late digits the continuum probability is `O(p^(-r))`;
(3.1) does not provide relative error there for `r>=1`. It also says
nothing about boxes selected from the *actual sampled past* as in (2.4), or
about a growing number of digit restrictions.

### 3.2 Rational-index resonances and a prime-averaged obstruction

At the midpoint `m=(p-1)/2`, put

\[
 U_0=\frac{d_{m+1}(a/p)}{m+1},\qquad
 U_1=\frac{d_{m+2}(a/p)}{m+2}.
\]

Since `2(m+1)=p+1`, the corresponding phases satisfy `2Y_1=Y_0 (mod 1)`.
Therefore, uniformly in `a`,

\[
 \|2U_1-U_0\|_{\mathbb R/\mathbb Z}\ll1/p,\qquad
 \mathbb E_{a\ne0}e(2U_1-U_0)\to1.                       \tag{3.3}
\]

The independent Lebesgue-digit expectation in (3.3) is exactly zero for
large `p`. The second phase is itself uniform on the nonzero `p`-grid, so
the pair tends to Haar measure on `2y=x (mod 1)`. In particular the fixed
box `[0,1/2) x [0,1/4)` has grid probability tending to `1/4`, versus
`1/8` for the Lebesgue law. Thus averaging over indices in (3.1) cannot
generally be removed.

More generally let `b_p=n(p)+1` and suppose `b_p/p -> theta in (0,1)`.
For fixed integer `h,k`, the nonzero-grid Fourier coefficient of the two
phases is `1` if `h+k b_p=0 (mod p)` and `-1/(p-1)` otherwise; replacing
the phases by the normalized digits changes it by `O((|h|+|k|)/n(p))`.
Consequently:

* If `theta` is irrational, the pair converges weakly to Haar measure on
  the two-torus.
* If `theta=u/v` in lowest terms and `v b_p-u p=c` is fixed, the limit is
  Haar measure on the closed subgroup `v y-c x=0 (mod 1)`.
* If `theta=u/v` but `|v b_p-u p| -> infinity`, the limit is Haar measure
  on the full two-torus.

For the second case, multiply the congruence by `v`: for fixed `h,k`, it
is eventually equivalent to `v h+c k=0`. Moreover `(v,c)=1`, since
`c=v b_p-u p`, `(u,v)=1`, and eventually `p` does not divide `v`; thus these
are exactly the integer multiples of the defining character `(-c,v)`.
For the third, the same integer
`v h+k(v b_p-u p)` is `o(p)` and cannot vanish eventually for a fixed
nonzero frequency. The irrational case follows because a persistent
fixed-frequency relation would force a rational limiting slope. These are
weak limits at fixed frequencies, **not** statements about single digits.

There is also an explicit obstruction at the singleton scale, even after
averaging over primes. For `p>5`, two upper-half *adjacent* zero digits
cannot occur. A nonzero numerator with zeros at positions `n` and `n+2`
exists precisely when the following condition holds; when it exists, it is
unique:

\[
 (n+1)(n+2)=1\pmod p,\qquad n^2+3n+1=0\pmod p.
\]

The discriminant is `5`. Its two roots, when they exist, are exchanged by
`n -> p-3-n`; exactly one lies in `m<=n<=p-4`. Hence, using the Legendre
symbol,

\[
 \sum_{n=m}^{p-4}\Pr_a\bigl(d_{n+1}(a/p)=d_{n+3}(a/p)=0\bigr)
 =\frac{1+(5/p)}{2(p-1)}.                                 \tag{3.4}
\]

For independent continuum digits the same sum is

\[
 \frac12\left(\frac1{m+1}+\frac1{m+2}
                  -\frac1{p-2}-\frac1{p-1}\right)\sim\frac1p. \tag{3.5}
\]

On every prime `p=2 or 3 (mod 5)`, (3.4) is zero; these primes have natural
prime density `1/2`. Moreover the prime average of `p` times (3.4) tends
to `1/2`, while `p` times (3.5) tends to `1`. Thus even using **all**
numerators and then averaging primes does not transfer this microscopic
statistic from Lebesgue phases. This is not a fixed positive deviation of
`S_p/p`, and does not disprove 478.

## 4. Simultaneously forcing actual factorial values along primes

The following construction exploits the arithmetic constraint that `p` is
prime and the reflection formula, rather than assuming any digit
independence.

**Prime-progression forcing theorem.** Fix a unit progression
`p=r_0 (mod M_0)` with `M_0>=1` and finitely many triples `(I_i,m_i,u_i)`, where each
`I_i` is a nonempty open subinterval of `(0,1)`, each `m_i>=1`, and
`u_i` is any residue modulo `m_i`. There is a further **fixed** unit
arithmetic progression of primes, contained in the starting one, and fixed
nonnegative integers `n_i`, such that every sufficiently large prime in it
has distinct actual support values

\[
 a_i=[(p-1-n_i)!]_p\in A_p,\qquad
 a_i/p\in I_i,\qquad a_i\equiv u_i\pmod {m_i}.           \tag{4.1}
\]

The progression has positive natural density among the primes. The
intervals may overlap; first choose pairwise disjoint smaller subintervals.
Congruences and inverses modulo `1` are harmless and may be omitted.

*Proof.* It suffices to add one requirement at a time. Suppose the current
progression is `p=R (mod M)`, with `(R,M)=1`. Choose `n` large enough
that `F=n!` is divisible by `M` and the new `m`, and set
`s=(-1)^(n+1)`. We need an integer `k` such that

\[
 (k,F)=1,\quad k\equiv-sR^{-1}\pmod M,\quad k/F\in I.    \tag{4.2}
\]

Such a `k` exists for sufficiently large `n`. Indeed, inclusion-exclusion
shows that the number in the fixed interval `F I` is

\[
 |I|\,\frac{\varphi(F)}{\varphi(M)}+O(2^{\pi(n)}).
\]

Here the congruence class in (4.2) is a unit modulo `M`; because `M|F`, the
main term is obtained by excluding the prime factors of `F` not already in
`M`. Also `phi(n!)>=n!/n`, so the main term dominates the error as
`n -> infinity` with `M` fixed.

Since `m|F` and `(k,F)=1`, `k` is a unit modulo `F m`. Impose the new
progression

\[
 p\equiv k^{-1}(Fu-s)\pmod{F m}.                           \tag{4.3}
\]

Its residue is a unit: `Fu-s` is coprime to both `F` and `m`. Modulo `M`,
(4.3) gives `p=R`, because of (4.2). For a sufficiently large prime in this
progression,

\[
 a=\frac{kp+s}{F}\in\{1,\ldots,p-1\},\quad
 a\equiv u\pmod m,\quad a/p\in I.
\]

Moreover `F a=s (mod p)`, and Wilson reflection gives
`a=(p-1-n)! (mod p)`. Iterate finitely many times and apply Dirichlet's
theorem to the final fixed unit progression. The prime number theorem in
that fixed progression gives its stated positive relative density. □

**Digit corollary.** Fix finitely many admissible factorial-digit prefixes
`(d_2,...,d_K)` and, independently for each prefix, a desired terminal-digit
residue `v (mod m)`. On one positive-density progression of primes, each
sufficiently large prime has distinct values `a in A_p` with those prescribed
initial digits in the factorial expansion of `a/p` and with
`d_p(a/p)=v (mod m)`. Indeed, the corresponding open prefix cylinder is

\[
 \left(\frac{C}{K!},\frac{C+1}{K!}\right),\qquad
 C=\sum_{k=2}^{K}d_k\frac{K!}{k!}.
\]

Start with `p=1` modulo the least common multiple of the finitely many
requested moduli and force `a=1-v (mod m)` in each cylinder. Equation (1.2)
then gives the terminal congruence. The prefix lengths and moduli are fixed
before the prime limit; this gives no uniform control of a growing collection
of late digits.

For a concrete example, take `n=5`, `F=120`, `s=1`, `k=47`, and impose
`p=337 (mod 360)`. All sufficiently large such primes have

\[
 a=(47p+1)/120=(p-6)!\pmod p,\qquad
 a\equiv0\pmod3,\qquad 1/4<a/p<1/2.
\]

In fact `d_2,d_3,d_4=(0,2,1)` and `d_p=1 (mod 3)` for this family.
A two-value illustration is the progression `p=35 (mod 72)`, on which

\[
 \begin{aligned}
 a_1&=(p+1)/6=(p-4)!\pmod p,& a_1/p&\in(1/8,1/4),& a_1&=0\pmod2,\\
 a_2&=(11p-1)/24=(p-5)!\pmod p,& a_2/p&\in(1/3,1/2),& a_2&=1\pmod3.
 \end{aligned}
\]

The theorem forces only a **fixed finite** number of values. Its modulus may
be enormous and depends on all the requests; it gives no positive-proportion
lower bound on `S_p` and does not force a macroscopic exceptional set.

## 5. Consequences for digital descriptions of the support

### 5.1 Fixed Presburger formulas cannot define the actual support

**Theorem, unconditional.** There is no single fixed Presburger formula
`Phi(p,a)` in `(N,+,<)` with fixed integer constants and quantifiers allowed
such that, for a set of primes of natural relative density one,

\[
 1\le a<p\quad\Longrightarrow\quad
 \Phi(p,a)\iff a\in A_p.                                   \tag{5.1}
\]

This is a restriction on the **final support**, not merely on the factorial
graph. It does not exclude an arbitrary fixed-base automaton, because
base-digit tests such as a bitwise submask predicate need not be Presburger.

We first record a separate input, proved in the local investigation
`Submission/DensityOneDeficit.md`:

\[
 D_p:=(p-1)-S_p\longrightarrow\infty
 \quad\text{in natural prime density}.                    \tag{5.2}
\]

For completeness, here is a qualitative proof. For `d>=2`, put
`F_d(X)=product_(j=1)^d(X+j)-1` and let `rho_d(p)` be its number of roots
modulo `p`. The polynomial `F_d` is irreducible over `Q`: by Gauss's lemma,
a proper factorization can be taken monic integral, `F_d=GH`; at the `d`
integers `-1,...,-d` one has `G H=-1`, so `G+H` would have `d` distinct
roots although it is a nonzero polynomial of degree `<d`. Distinct-degree
`F_d` are therefore coprime.

Fix `H`. Apart from finitely many primes, the roots of `F_ell` for prime
`ell<=H` are nonzero, lie in `1<=n<=p-1-ell`, and are disjoint across
distinct `ell`: exclude the fixed integers `ell!-1` and the fixed pairwise
resultants. Each such root satisfies `n!=(n+ell)! (mod p)`, so it is a
nonfinal index in its factorial fibre. Consequently

\[
 D_p\ge\sum_{\ell\le H\atop\ell\ {\rm prime}}\rho_\ell(p)
 \ge T_H(p):=\sum_{\ell\le H\atop\ell\ {\rm prime}}
                 \frac{\rho_\ell(p)}{\ell}.               \tag{5.3}
\]

In the limiting prime average, Chebotarev and Burnside's lemma give
`E rho_ell=1` and, for distinct prime degrees `ell,k`,
`E rho_ell rho_k=1`. For the latter, the joint Galois action on the product
of the two root sets is transitive: each orbit projects onto both sets, so
its size is divisible by both coprime degrees and is at most `ell*k`.
Since `rho_ell^2<=ell rho_ell`,

\[
 E T_H=\mu_H:=\sum_{\ell\le H\atop\ell\ {\rm prime}}\frac1\ell,
 \qquad\operatorname{Var}(T_H)\le\mu_H.
\]

For any fixed `B` and `mu_H>B`, Chebyshev bounds the upper prime density of
`D_p<=B` by `mu_H/(mu_H-B)^2`. Let `H -> infinity` *after* taking the prime
limit; the reciprocal-prime sum diverges. This proves (5.2) without an
estimate uniform in a growing splitting field.

*Proof of the Presburger theorem.* Presburger quantifier elimination gives
a fixed modulus `M`, finitely many rational slopes, and a constant `C` with
the following property. Apart from at most `C` integers `a` near the lines
`a=lambda p`, the truth of `Phi(p,a)` is constant for each combination of:
the open slope interval containing `a/p`, the class of `p (mod M)`, and the
class of `a (mod M)`. This follows from the finite Boolean combination of
linear inequalities and fixed-modulus congruences after elimination; a fixed
constant in an inequality moves its boundary by only `O(1)`.

If any such bulk cell were rejected for a unit class `p=R (mod M)`, apply
the forcing theorem to a smaller interval inside that cell and to its
specified residue class of `a`. On a positive-density prime progression,
an actual member of `A_p` would then be rejected. A density-one correctness
set must meet that progression in a positive-density set, contradiction.
Thus every bulk cell is accepted for every unit prime residue and every
residue of `a`. For all sufficiently large primes, `Phi` rejects at most
`C` integers in `[1,p-1]`. If (5.1) held on a density-one set, then
`D_p<=C` there, contradicting (5.2). □

### 5.2 A conditional exceptional-prime construction

Suppose, for some **fixed** `m,K,E`, that on a density-one set of primes
`A_p` differs in at most `E` points from a model obtained by partitioning
`[1,p-1]` into at most `K` consecutive intervals and, on each interval,
selecting an arbitrary set of residue classes modulo `m`. The partition and
selected classes may depend arbitrarily on `p`. **This hypothesis is not
proved.** Under it there is a sequence of primes with

\[
 S_p/p\longrightarrow1,                                    \tag{5.4}
\]

which would disprove 478.

For the proof, fix any `B>K`. In each of the `B` equal open subintervals
of `(0,1)` and for every residue modulo `m`, use Section 4 to force `E+1`
distinct members of `A_p`, simultaneously, on one fixed positive-density
prime progression. Intersect that progression with the density-one set on
which the model exists. On any of the `B` cells containing no partition
boundary, the model must select every residue class: otherwise the `E+1`
forced values in a missing class would exceed the error budget. At most
`K-1` cells meet a boundary. It follows that, for infinitely many primes,

\[
 S_p/p\ge1-(K-1)/B-o(1).
\]

For fixed `B`, this lower bound holds on the intersection of the
progression with the density-one model set, which has positive prime
density. Choose `B -> infinity` and diagonalize over these progressions.
The increasing moduli are fixed separately for each `B`; no uniform
progression theorem is used. The construction is explicitly conditional on
the bounded-piece support premise and is not an unconditional exceptional
prime sequence.

## 6. Fixed-base automata under a prime-only promise

Use standard synchronized most-significant-digit base-`b` representations,
with leading zeros padding the shorter tracks and with canonical length
otherwise; `b>=2` is fixed. All automata below are fixed as `p` varies.
Correctness is asserted only for primes in the stated ranges, and no
regularity of the set of primes is assumed.

### 6.1 The graph and all running supports are not automatic

**Prime-promise pumping theorem.** Let `F:N -> N` satisfy
`limsup_(n->infinity) F(n)/(n+1)=infinity`. No fixed finite automaton
recognizes the graph `r=F(n) (mod p)` on all inputs with prime `p>F(n)`,
`0<=n<p`, and `0<=r<p`. In particular it cannot recognize the factorial
residue graph for all prime moduli.

*Proof.* Let the automaton have `Q` states. Choose `n` such that the
base-`b` length `L` of `F(n)` exceeds the length of `n` by more than `Q`.
Set `J=L+Q^2+Q+1`. By Dirichlet choose a prime `p=1 (mod b^J)`; then
`p>b^J>F(n)`. The last `J` input digits for `p` are `0^(J-1)1`, while the
output `F(n)` has a leading zero block of length `J-L` there. On that block
all three tracks `(p,n,r)` read zero. The zero transition has a cycle of
some period `d<=Q` after at most `Q` steps.

The high output block, from the first nonzero digit of `F(n)` up to but not
including the first nonzero digit of `n`, has more than `Q` positions in
which the other two tracks are zero. Among the states after these positions, find a loop of
length `h<=Q`. Delete `d h` zero columns from the earlier zero block, after
the zero transition has entered its cycle, and insert `d` extra copies of
the loop in those high output positions. The available zero block is long
enough because `d h<=Q^2`. Both edits preserve the automaton state and
together preserve the total length. The `p` and `n` tracks are unchanged:
all edited positions on those tracks are zero. The output becomes a
different integer `r'` whose first nonzero digit has moved left by `d h`
places. It still has fewer than `J+1` digits, so `r'<b^J<p`.

The automaton accepts both `F(n)` and `r'` for the same promised prime and
index, contradicting uniqueness. Only Dirichlet for the fixed modulus
`b^J` is used. □

As a corollary, no fixed automaton recognizes the **running** relation

\[
 H(p,n,a)\iff a\in\{1!,2!,\ldots,n!\}\pmod p
\quad(0\le n<p)
\]

for all prime `p`. Otherwise finite-automaton closure under successor,
projection, complement, and intersection would recognize
`H(p,n,a) and not H(p,n-1,a)`. For `n>=2` and prime `p>n!`, this is the
singleton `{n!}` because the ordinary integer factorials `1!,...,n!` are
strictly increasing. The pumping theorem forbids it. Neither statement
settles automaticity of the **final** support `A_p` alone.

### 6.2 A finite rational candidate theorem for a cardinality graph

Let a fixed base-`b` automaton `R(p,s)` accept exactly one `s` with
`0<=s<p` for every sufficiently large prime. There is a computable finite
set of rationals `C_R subset [0,1]` such that every cluster point of
`s(p)/p` along primes with

\[
 p/b^{\ell(p)-1}\longrightarrow1                         \tag{6.1}
\]

belongs to `C_R`; here `ell(p)` is the base-`b` length of `p`. In
particular, any prime-wide limit of `s(p)/p`, if it exists, is rational.

*Proof.* Let `q_0` be the state after reading column `(1,0)`. Let `U` be
the language of output words `w` for which reading columns `(0,w_i)` from
`q_0` reaches a state reached by no other output word of length `|w|`.
The capped counts `0,1,>=2` of words of each length reaching each state
form a finite-state vector, so `U` is regular. It has at most `Q` words of
each length, where `Q` is the number of states of `R`.

Take a cluster subsequence in (6.1) with limit `c in (0,1)`. For each fixed
`j`, the prime input starts with `1 0^j` eventually, and the output starts
with `0` followed by the first `j` digits of an expansion of `c`. If `c`
has two expansions, first pass to one side of `c` and choose the
corresponding expansion. If some such output prefix were not in `U`,
replace it by a different word of the same length leading to the same
state, leaving the suffix unchanged. The resulting accepted output still
has leading digit `0` and hence is `<b^(ell(p)-1)<p`; it is distinct from
`s(p)`, contrary to prime-only uniqueness. Therefore every prefix of the
chosen expansion belongs to `U`.

A regular language with at most `Q` words of each length has at most `Q`
infinite words all of whose prefixes belong to it. Each is eventually
periodic: a repeated state on such a path can be pumped; finiteness of the
set of infinite paths forces the tail to be periodic. These paths are
computable by finding the live cycles in the finite graph of accepting
states; their base-`b` values are rational. Add `0` and `1` to obtain
`C_R`. □

By the ordinary prime number theorem, if `p_L` is the least prime greater
than `b^L`, then `p_L/b^L -> 1`. Therefore, **if** a fixed automaton
recognized the cardinality graph `(p,S_p)` on prime inputs, the distance
from `S_(p_L)/p_L` to `C_R` would tend to zero. Because `1-1/e` is
irrational and `C_R` is a finite rational set, these primes would eventually
have a fixed positive deviation from the conjectured limit. This is a
conditional disproof: automaticity of the cardinality graph is unproved.

In particular, one may not infer that hypothesis merely from automatic
membership. For an ordinary example in base 2, define

\[
 R(n,a)\iff 0\le a<n\ \text{and every 1-bit of }a\text{ is a 1-bit of }n.
\]

The membership relation is automatic, but its row count is
`2^(s_2(n))-1`. If the graph of this count were automatic, intersecting it
with the regular convolution language `(1,0)^+(0,1)^+` would give the
nonregular language `(1,0)^i(0,1)^i`, `i>=1`. This is a failure of the
general closure inference, not a separate theorem about prime promises.

### 6.3 Suffix obstruction, mixing, and a conditional full-density subsequence

There is an unconditional necessary condition on a putative support DFA.
Let `v,w` be any two base-`b` words of the same length `J>=1`, and suppose
the integer represented by `v` is coprime to `b`. If reading the paired
suffix `(v,w)` sends **every** state of a DFA to a rejecting state, that DFA
cannot agree with actual support membership on a density-one set of primes.
Indeed, Section 4 forces a support value `a` on a positive-density prime
progression with `p` ending in `v` and `a` ending in `w`. Such a value is
rejected regardless of the state before the suffix, contradicting
correctness on the intersection with the density-one set. The leading
zeros of the suffix words are part of their fixed length. Existence of such
a suffix is decidable for a given DFA: run the paired-digit subset automaton
from the full state set and check whether it reaches only rejecting states
on a last input digit coprime to `b`.

For example, for primes `p=5 (mod 96)`, Wilson reflection gives the actual
support value `a=(5p-1)/24=(p-5)! (mod p)`, with `p=a=1 (mod 4)`.
The base-2 even-output automaton rejects the suffix `(01,01)` from every
state. This specific positive-density prime family witnesses its failure.

There is also a consequence of membership itself under a mixing assumption.
Let `R(p,a)` be a fixed base-`b` DFA agreeing with `a in A_p` for every
`1<=a<p` on a density-one set of primes. Define the row-stochastic rational
matrices

\[
 M_d(s,t)=\frac1b\#\{e\in\{0,\ldots,b-1\}:\delta(s,(d,e))=t\},
\]

and let `v` be the indicator column of accepting states. Suppose

\[
 M_0^j\longrightarrow {\bf1}\pi                             \tag{6.2}
\]

for a probability row `pi`. Then `pi` is rational and there is an infinite
prime sequence along which

\[
 \frac{S_p}{p}\longrightarrow\rho_R:=\pi M_1v\in\mathbb Q. \tag{6.3}
\]

Thus this **membership plus mixing** hypothesis would disprove the
irrational target limit. Neither premise is established for `A_p`.

*Proof.* For each fixed `J>=2`, the prime number theorem in the fixed
progression `p=1 (mod b^J)` supplies, for all sufficiently large `L`,
primes in

\[
 b^L<p<(1+1/J)b^L.
\]

The number in this interval is asymptotic to a positive constant times
`b^L/L`; the complement of the promised density-one set has
`o(b^L/L)` primes up to the upper endpoint. Hence one can select a promised
prime in the interval. Its last `J` digits are `0^(J-1)1`, and its first
digit is `1` for large `L`.

Average `R(p,a)` over all `0<=a<b^L`, padding the output with one leading
zero. The average is a row probability vector, determined by the preceding
input digits, times `M_0^(J-1) M_1 v`. By (6.2) it differs from
`pi M_1 v` by `o_J(1)`, uniformly in the preceding digits. The count over
`0<=a<b^L` differs from the true support count on `1<=a<p` by at most
`p-b^L+1`; also `b^L/p=1+O(1/J)`. Choosing such a prime for each increasing
`J` gives (6.3).

Finally, (6.2) makes `pi` the unique stationary probability vector for the
rational matrix `M_0`; the unique solution of the corresponding rational
linear system is rational. For each `J` the progression modulus is fixed
before the prime limit is used; the final selection is diagonal. □

**Stronger reset corollary.** Suppose there is a nonempty output word `w`
of length `t` such that reading the columns `(0,w_i)` sends every state to
the same state `s_*`. This is a sufficient finite check for (6.2), by a
Doeblin contraction of size at least `b^(-t)`. Under the membership premise,
prime forcing actually implies `rho_R=1`. More strongly, for every fixed
`epsilon>0` there is a positive-density set of primes on which
`S_p/p>1-epsilon`; hence

\[
 \boxed{\quad\limsup_{p\to\infty} S_p/p=1.\quad}       \tag{6.4}
\]

This would disprove 478, but the reset-membership premise is unproved.
It also excludes *unconditionally* any specific reset DFA with
`pi M_1 v<1` as a density-one definition of the actual support.

To prove this strengthening, let `C` be the states reachable from `s_*`
by any word of columns `(0,e)`. If, for some `x in C`, some input digit
`d` coprime to `b`, and some output digit `e`, the state
`delta(x,(d,e))` rejected, first choose a zero-input word `z` taking `s_*`
to `x`. The suffix with input `0^(|w|+|z|)d` and output `w z e` would send
every state to rejection. Its input residue is a unit modulo its fixed
power of `b`, contradicting the unconditional suffix obstruction above.
Therefore **all** transitions `(d,e)` from `C` accept when `(d,b)=1`.
The set `C` is closed for `M_0`, so `pi(C)=1` and `pi M_1 v=1`.

For the positive-density assertion, fix a digit `d` coprime to `b` and a
large `J`, and consider primes `p=d (mod b^J)`. Their last `J` input digits
are `0^(J-1)d`. Whenever the first `J-1` output suffix digits contain `w`
in one of `floor((J-1)/t)` disjoint blocks, the automaton resets into
`s_*`, stays in `C` until the last digit, and accepts. The proportion of
length-`J` output words avoiding `w` in all these blocks is
`(1-b^(-t))^floor((J-1)/t)`. For fixed `J`, the residues of `a` on
`1<=a<p` have this distribution up to `O(b^J/p)`. Thus every sufficiently
large prime in the progression and in the promised correctness set has

\[
 \frac{S_p}{p}\ge
 1-(1-b^{-t})^{\lfloor(J-1)/t\rfloor}-O(b^J/p).
\]

Choose `J` for the desired `epsilon`. That fixed unit progression, minus a
prime-density-zero set, has positive relative prime density by the PNT in
progressions. This proves (6.4).

There is a further **unconditional** exclusion. Under the reset-membership
premise, the directed zero-input transition graph outside `C` must contain
a cycle. Otherwise some fixed `T` sends every state into `C` under every
length-`T` zero-input word. For every prime `p=1 (mod b^(T+1))` the DFA
would then accept **all** outputs `a<p`, because the last `T` zero-input
transitions reach `C` and the last input digit is `1`. On the intersection
of that positive-density progression with the promised set this gives
`D_p=0`, contradicting the density-one deficit theorem (5.2). In particular,
no reset DFA for which `C` is the whole state set can define the support on
a density-one set of primes. This conclusion does not assume the Erdős
limit.

As a nonvacuous example of the checkable reset condition, the base-2 DFA
accepting exactly even outputs has a one-digit reset and `pi M_1 v=1/2`;
the suffix theorem correctly rules it out as a density-one support
definition. □

## 7. Verification, dependencies, and remaining gap

All algebraic, finite-field, and digit statements above were derived with
least nonnegative representatives, nonzero numerator grid points, and the
endpoint `q!` treated explicitly. In addition to the displayed proofs, the
independent exact-integer check

```text
cd /workspace/leanproject
python3 Submission/check_digital_new478.py
```

checks the prime-sensitive final digit for `2<=N<=200`; exact Wilson ranks,
mixed-radix carries and the `p^2` recurrence for the first 20 odd primes;
the reduced congruence including the Wilson-prime cases `5` and `13`;
2,070 consecutive-block total-variation cases; the three-phase support
identity; the adaptive signed-bias identity and causal set recurrence; the
gap-two root condition and the fixed-gap deficit inequality through
`p=1009` (with its finite exceptional cases skipped); finite Fourier
orthogonality, the nonconsecutive-offset polynomial root cap, and the
midpoint resonance; the concrete progression `p=337 (mod 360)` with its
initial and terminal digits; the simultaneous
`p=35 (mod 72)` construction; a progression forcing a suffix rejected by
the even-output automaton; a counting bound for a synthetic reset automaton;
and the automatic submask count up to `n=999`. It also prints sample
two-digit box statistics. These are finite
diagnostics, not
proofs of asymptotic claims. The script uses exact rational arithmetic where
a probability equality is asserted, except for explicitly bounded complex
Fourier checks.

The main local dependencies and comparisons are:

* `Submission/FactoradicTwoAdicBarrier478.md` for the literal-zero metric
  obstruction and the Wilson-reflected phases; `Submission/EndpointDigitTransference478.md`
  and `Submission/FiniteFieldRenewal478.md` for the adaptive candidate and
  occupancy recurrences.
* `Submission/DensityOneDeficit.md` and `Submission/DefinabilityDynamics478.md`
  for the separate prime-density deficit and finite-field definability
  background; `Submission/DefinabilitySupportCovers478.md` for other
  restricted support descriptions.
* `Submission/RareEventFactorialNew478.md`, `Submission/PrimeAveragesNew478.md`,
  and `Submission/PrimeAveraging478.md` for fixed-gap and prime-averaging
  barriers. The present box estimate uses the finite full-numerator Fourier
  identity, and its gap-two example explicitly exhibits the singleton-scale
  failure after prime averaging.
* The local papers of Garaev--Luca--Shparlinski
  `/corpus/src/math_0403422/math0403422.tex` and
  `/corpus/src/math_0403424/math0403424.tex`, Klurman--Munsch
  `/corpus/src/1505.01198/factorialsfinal.tex`, and Grebennikov et al.
  `/corpus/src/2204.01153/2204.01153.tex` provide related factorial sum
  and image background. The automatic-sequence paper
  `/corpus/src/2009.14773/2009.14773.tex` does **not** supply an automatic
  row-count graph or justify the conditional premises in Section 6.

The remaining obstacle is concrete: neither (3.1) nor the prime progression
construction controls the signed adaptive bias in (2.4) at singleton scale,
and the exact three-phase probability (2.3) remains unknown. The actual
support has not been shown to have the bounded-piece structure, automatic
cardinality graph, or reset/mixing automatic membership used in the
conditional consequences. No proof or disproof of Erdős 478 is claimed.
