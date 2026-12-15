# Erdős 672: global kernel height, deletion, and precise barriers

This note does **not** prove or disprove the unrestricted conjecture.  It gives
an unconditional global restriction for squares, an arbitrary-exponent
prime/deletion invariant, and exact countermodels to several possible next
steps.  No novelty relative to the literature is claimed.  `Spec.lean` is not
modified.  The finite arithmetic certificates use only the Python standard
library:

```
python3 Submission/Erdos672DeletionCheck.py
```

Throughout, `k>=4`, `ell>=2`, `n,d>0`, `(n,d)=1`, and

\[
 T_i=n+id\quad(0\le i<k),\qquad F=\prod_{i=0}^{k-1}T_i.
\]

The first theorem is a genuinely global inequality in the unbounded integers
`n,d`: it combines a uniform prime-support invariant with the real spacing of
distinct powers.  Its finite part is certified by the displayed program; the
proof for all sufficiently large `k` is elementary and does not use an
asymptotic prime-number estimate.

## 1. A uniform quadratic height restriction for square products

**Theorem 1.**  If `k>=5` and `F` is a square, two distinct terms have the
same squarefree kernel.  Consequently

\[
\boxed{\quad 4n<(k-1)^2d^2.\quad}                              \tag{1}
\]

The first assertion alone is a valuation statement.  Inequality (1) is not:
it uses the integer order and spacing of the two square roots.  The case
`k=4` is already excluded entirely by Euler's four-term square-product
theorem, proved independently in `FourSquaresAlternative.lean`.  The
repeated-kernel assertion itself cannot simply be extended to `k=4` by local
reasoning: `[6,1,2,3]` consists of distinct coefficients with square product
and has the same all-places boundary construction as in Section 3.3.

### Proof of the repeated-kernel assertion

Write `T_i=a_i x_i^2`, with `a_i` positive and squarefree.  If `p|d`, then
`p` divides no term.  If `p>=k`, it divides at most one term, since a common
prime divisor of `T_i,T_j` divides `(i-j)d`, and `(T_i,d)=1`.  As `F` is a
square, each such `p` has even exponent in its unique term.  Hence every
`a_i` is supported on primes `p<k`.

For `p<k`, let `m_p` be the number of `a_i` divisible by `p`.  It is even,
because `prod a_i` is a square.  When `p` does not divide `d`, the indices
at which `p` divides a term are one residue class modulo `p`; therefore,
including the case `p|d`,

\[
 m_p\le 2\left\lfloor {\lceil k/p\rceil\over2}\right\rfloor.
\]

Define

\[
 M(k)=\prod_{p<k}p^{2\lfloor\lceil k/p\rceil/2\rfloor}.
\]

Then `prod a_i <= M(k)`.  Let `b_1<b_2<...` be all positive squarefree
integers and `S(k)=prod_{j=1}^k b_j`.  If the `a_i` were pairwise distinct,
then `S(k)<=prod a_i<=M(k)`.

We now prove `S(k)>M(k)` for every `k>=5` except `k=8`.  For `5<=k<110`,
the checker forms the squarefree sequence by testing divisibility by every
integer square and compares the two **integers**.  Among `4<=k<110` it finds
exactly the exceptions `k=4,8`.

For `k>=110`, set `L=2 floor(k/2)` and

\[
 E(k)=\prod_{p\le k}p^{\sum_{j\ge2}\lfloor k/p^j\rfloor}.
\]

We claim

\[
 M(k)\le {k!\over E(k)}\binom{L}{L/2}.                         \tag{2}
\]

To see this prime by prime, put `q=floor(k/p)` and write
`k=qp+r`, `0<=r<p`.  The exponent of `p` in `M(k)` is at most `q`, except
possibly when `q` is odd and `r>0`, when it is `q+1`.  In that exceptional
case `p` does not divide `k`; hence `floor(L/p)=q` both for even and odd
`k`.  The first summand of Legendre's formula gives

\[
 v_p\binom{L}{L/2}\ge
 \lfloor L/p\rfloor-2\lfloor (L/2)/p\rfloor=1.
\]

This proves (2); `k!/E(k)` has p-exponent `floor(k/p)`.

The four indicated prime-power contributions give

\[
\begin{aligned}
 E(k)&\ge
 2^{\lfloor k/4\rfloor+\lfloor k/8\rfloor+
       \lfloor k/16\rfloor+\lfloor k/32\rfloor}
 3^{\lfloor k/9\rfloor+\lfloor k/27\rfloor}
 5^{\lfloor k/25\rfloor}7^{\lfloor k/49\rfloor}\\
 &\ge 2^{15k/32-4}3^{4k/27-2}5^{k/25-1}7^{k/49-1}.
\end{aligned}
\]

Since the central binomial coefficient is at most `2^L<=2^k`,

\[
 {M(k)\over k!}\le5040\left(
 {2^{17/32}\over3^{4/27}5^{1/25}7^{1/49}}\right)^k
 <5040(9/8)^k.                                                  \tag{3}
\]

For complete explicitness, the checker verifies the integer inequalities
corresponding to

\[
\begin{gathered}
 \sqrt2<99/70,\quad 2^{1/32}<45/44,\quad 3^{4/27}>7/6,\\
 (99/70)(45/44)(6/7)<31/25,\quad
 5^{1/25}>101/95,\quad (31/25)(95/101)<7/6,\\
 7^{1/49}>28/27.
\end{gathered}
\]

They imply the base in (3) is `<9/8`.

On the other hand, among the integers `1,...,b_j` at least
`floor(b_j/4)` are not squarefree.  Thus
`j <= b_j-floor(b_j/4) <= (3b_j+3)/4`, and
`b_j >= 5j/4` for `j>=12`.  Consequently

\[
 {S(k)\over k!}\ge (5/4)^{k-11}.
\]

At `k=110` the exact inequality

\[
 10^{110}4^{11}>5040\,9^{110}5^{11}
\]

is checked by the program.  Because `10/9>1`, it implies
`(5/4)^(k-11)>5040(9/8)^k` for every `k>=110`.  Together with (3),
this proves `S(k)>M(k)` in the entire infinite range.

It remains to handle `k=8`.  Only the primes `2,3,5,7` are available.
The least eight distinct positive squarefree integers supported on them are

\[
 1,2,3,5,6,7,10,14,
\]

and their product is exactly `M(8)=176400`.  Thus distinct kernels would
have to be precisely this set.  Exactly four are even.  Since one term is
even, primitivity forces `d` odd, and the four even terms occur at the four
indices of one parity.  Among those four terms, two are divisible by 4;
these two have index difference 4, so their difference is `4d`, divisible
by 4 but not 8.  Exactly one has 2-adic valuation **2**, and its squarefree
kernel is odd, contradiction.  This completes the repeated-kernel proof.

### Proof of the global height inequality

Choose `i<j` with `a_i=a_j=a`, and set `h=j-i`.  Then `x_j>x_i`, so

\[
 hd=a(x_j^2-x_i^2)>2ax_i.
\]

Since `n<=a x_i^2` and `a>=1`,

\[
 4n\le4ax_i^2\le4a^2x_i^2<h^2d^2\le(k-1)^2d^2.
\]

This proves (1).  For example, any square-product counterexample at the
first unexcluded square length `k=110` must satisfy `4n<109^2 d^2`, with
no restriction on the size or factorization of `d`.  For `k=35` the bound
is `n<289d^2`.  The result also applies to every even exponent, since an
even power is a square.

### Sylvester--Schur consequence, with hypotheses stated

The classical Sylvester--Schur theorem used here is the following precise
statement: **if `n>k`, `d>0`, `(n,d)=1`, and `k>=2`, then**
`prod_{i=0}^{k-1}(n+id)` has a prime divisor `p>k`.  If the product is an
`ell`th power, that `p` occurs in exactly one term with exponent at least
`ell`; consequently

\[
 n+(k-1)d\ge P(k)^\ell,                                        \tag{4}
\]

where `P(k)` is the least prime strictly greater than `k`.  In the square
case, (1) and (4) exclude every `n>k` whenever

\[
 4P(k)^2\ge (k-1)^2d^2+4(k-1)d.                                 \tag{5}
\]

In particular, for `k>=5` there is no square product with `d=1` or `d=2`.
Indeed, (1) makes the largest term `<k^2` when `d<=2`; for `n>k`, a
Sylvester--Schur prime `p>k` then has exponent 1.  For `n<=k`, Bertrand's
postulate gives a prime in `(N/2,N]`, where `N=n+(k-1)d`; it is an actual
term and has exponent 1.  For `d=2`, `n` is odd and the prime is odd, so it
is in the progression.  The case `k=4` is Euler's theorem.  These familiar
restricted-difference consequences do **not** establish the conjecture for
arbitrary `d` or odd exponents.  The argument above uses Sylvester--Schur
only with its stated `n>k` and coprimality hypotheses.

## 2. A generalized deletion lemma and a root-of-kernels invariant

The following holds for arbitrary positive `n,d` with `(n,d)=1`; no product
power is needed initially.  For `p<k` choose an index `j(p)` at which
`v_p(T_i)` is maximal, whenever some term is divisible by `p`.  Let `D` be
the set of chosen indices, so `|D|<=pi(k-1)`, and write

\[
 s_i=\prod_{p<k}p^{v_p(T_i)}.
\]

Then

\[
\boxed{\quad\prod_{i\notin D}s_i\ \mid\ (k-1)!.\quad}           \tag{6}
\]

For the proof, if `p` divides a term then `p` does not divide `d`.  For
`i notin D`, `e_i=v_p(T_i)<=v_p(T_{j(p)})`, so
`e_i<=v_p(i-j(p))`.  Summing over the survivors gives at most

\[
 v_p\big(j(p)!\,(k-1-j(p))!\big)\le v_p((k-1)!),
\]

which proves (6) simultaneously for all primes.  In particular it does not
silently assume the terms are pairwise coprime.  It also does not claim that
the entire `T_i` divides the factorial; only its indicated smooth part does.

Now suppose `F=q^ell`, and write the unique `ell`-power-free decomposition
`T_i=a_i x_i^ell`.  Every `a_i` is supported on `p<k`, and
`prod a_i=A^ell` for an integer `A`.  There is a separate, index-free
invariant

\[
\boxed{\quad {A^\ell\over\operatorname{rad}(A)^{\ell-1}}
       \ \mid\ (k-1)!.\quad}                                    \tag{7}
\]

For each `p|A`, write `r_i=v_p(a_i)`, select `j` maximizing `r_i`, and note
`r_i<=min(v_p(T_i),v_p(T_j))<=v_p(i-j)` for `i!=j`.  Thus

\[
 \ell v_p(A)-(\ell-1)\le\sum_{i\ne j}r_i
 \le v_p\big(j!(k-1-j)!\big)\le v_p((k-1)!).
\]

This proves (7).  In the square case it reads
`A^2/rad(A) | (k-1)!`.  The invariant applies to every exponent, but by
itself does not make the simultaneous AP equations insoluble.

### A gap/deletion criterion for every exponent

Let `b_j^(ell)` denote the increasing sequence of positive `ell`-power-free
integers.  If

\[
 \ell^\ell n^{\ell-1}\ge ((k-1)d)^\ell,                         \tag{8}
\]

then all the `a_i` are distinct: otherwise `a_i=a_j=a`, `i<j`, gives
`(j-i)d=a(x_j^ell-x_i^ell)>ell*a*x_i^(ell-1)` and hence
`n^(ell-1)<(((k-1)d)/ell)^ell`.  Combining distinctness with (6) gives the
necessary inequality

\[
 \prod_{j=1}^{k-|D|}b_j^{(\ell)}\le (k-1)!                      \tag{9}
\]

for **every** choice of maximal-valuation anchors.  This is an unconditional
criterion for arbitrary `n,d,k,ell`, not an induction on an assumed-power
subproduct.  For example, at `k=35, ell=5`, the first 34 fifth-power-free
integers are `1,...,31,33,34,35`, with product `34!*35/32`.  Thus, if the
anchors can be chosen among at most one index, every putative fifth power
satisfies `5^5 n^4 < (34d)^5`.

There is a sharper classification in this one-anchor branch.  If (8) holds
and `D={j}`, then `a_i | |i-j|` for all `i!=j`.  Distinctness implies
`prod_{i!=j} a_i >= (k-1)!`, whereas that product divides
`j!(k-1-j)!`.  Thus `j` is an endpoint, equality holds, and
`a_i=|i-j|` for all survivors.  In particular `2^ell>k-1` is necessary.
This is a structural reduction, not a complete descent: the last endpoint
pattern is locally and globally much more subtle, as shown next.

## 3. Why the deletion and prime-divisor arguments do not close the gap

### 3.1 The factorial bound is sharp on actual positive APs

Fix any `k>=2`, `ell>=2`, any `B>=max(k,ell)`, and any lower bound on `n`.
There are arbitrarily large **positive integers** `n` with `d=1` such that:

* the whole product is an `ell`th power in `Q_p` for every prime `p<=B`;
* the unique maximal `p`-valuation for every `p<k` is at index 0, and the
  product of the small-prime parts of the other `k-1` terms is **exactly**
  `(k-1)!`;
* every term has its own distinct prime `P_i>B` occurring to exponent
  exactly `ell`; nevertheless a further prime `q>B` occurs in the full
  product to exponent exactly 1.

Thus all primes up to any chosen cutoff can be harmless, and all the
separately designated large primes can occur to the desired power.  The
least prime whose exponent is not divisible by `ell` is not bounded by a
function of `k,ell` alone.  This is an actual global AP, not just a formal
valuation pattern; it is of course **not** a perfect-power product.

To construct it, for each `p<=B` put
`nu=max_{1<=i<k} v_p(i)`, `S=v_p((k-1)!)`, and
`h=2v_p(ell)+1`.  Choose `E>=nu+h` with `E+S=0 (mod ell)` and put

\[
 U=\prod_{i=1}^{k-1}{i\over p^{v_p(i)}}\pmod{p^h},\qquad
 n\equiv p^E U^{-1}\pmod{p^{E+h}}.
\]

The product has valuation `E+S`, a multiple of `ell`, and its unit after
removing that power of `p` is `1 mod p^h`.  Hensel's lemma applied to
`X^ell-unit` at `X=1` applies because `h>2v_p(ell)`, including when `p`
divides `ell`.  Also `v_p(n)>v_p(i)` for `1<=i<k`, proving the asserted
maximality and exact factorial equality.  Impose additionally
`n=q (mod q^2)` for a prime `q>B`; then `v_q(F)=1`.  For distinct primes
`P_i>max(q,B,k,ell)` impose `n+i=P_i^ell (mod P_i^(ell+1))`.
The moduli are pairwise coprime, so CRT gives arbitrarily large positive `n`.
The checker constructs instances for exponents 2, 3, 5 and 7.

Consequently neither (6) nor an existence theorem for a large prime, even
combined with finitely many complete local product-power tests or with
many large prime powers, can alone yield a universal contradiction.  Any
successful refinement must use the uncontrolled primes **and** the global
simultaneous additive relations.

### 3.2 Even at k=35: no individual-square candidate or proper square sub-AP

There is an actual `d=1` progression with

```
N = 7247864672578252658676870719125970253043884102368.
```

For `p<35`, its full product is a square in `Q_p`.  Let `A_i` be the
squarefree kernel formed from just those small primes.  The checker verifies

```
[58,3,190,31,3,7,2,15,2,11,26,23,35,3,2,17,3,5,
 2,7,11,19,30,13,2,3,2,5,3,29,2,3,17,7,4278].
```

Every entry is greater than 1, their product is
`90974238322968000^2`, and all 1,089 proper index APs of length at least
four have nonsquare `A`-product.  Hence small-prime valuations do not force
**even one** individual square, let alone a smaller square-product AP.
This `N` is not a counterexample: `v_37(F)=1` at index 0.

It is important not to overstate this obstruction.  The fixed-coefficient
system `T_i=A_i x_i^2` itself is **not** locally soluble primitively at 3:
`A_0,A_2` are 1 mod 3 and `A_1` is 0 mod 3; primitivity makes the first
and third terms 3-adic units, while `T_0+T_2=2T_1` would make the sum of two
nonzero squares vanish mod 3.  Thus this certificate rules out a deduction
from valuation rows and local **product** powers, not an argument using all
individual local unit equations.  The fixed-coefficient adelic boundary
models in `Erdos672LocalModels.md` are stronger in that latter direction.

### 3.3 A full-unit model with distinct kernels at an untreated odd exponent

At `k=35, ell=7`, put

\[
 R=56766290666001442601233073817247354873095981038838693144,
 \qquad (a_0,a_1,\ldots,a_{34})=(R,1,2,\ldots,34).
\]

All 35 coefficients are seventh-power-free and **pairwise distinct**, and

\[
 R\,34!=28880710578720^7.
\]

The checker verifies this identity.  For every prime `p` independently,
choose `epsilon=p^M` sufficiently small and set

\[
 n=R\epsilon^7,\quad d=1-n,\quad x_0=\epsilon,\quad
 x_i^7={n+id\over i}=1-{(i-1)R\over i}\epsilon^7\quad(1\le i\le34).
\]

Hensel's lemma makes all the displayed seventh roots exist, including at
`p=7`; `d` is a p-adic unit and every term is nonzero.  At the real place,
choose instead `n=R^2,d=1` and take positive real seventh roots; all the roots
exceed 1 and even (8) holds there.  Thus this **same fixed tuple** has all coupled unit equations
soluble primitively at every p-adic place and has a positive real solution
in the gap region.  The local choices are not a common rational point.

For each small prime the p-adic construction has a single maximal-valuation
anchor at index 0.  Thus the endpoint branch of the one-anchor
classification, and even the inference that two seventh-power-free kernels
must coincide, cannot be discharged by all local equations plus the real
gap inequality.  A global obstruction to simultaneous rational points is
needed.  This directly blocks extending the square-kernel theorem uniformly
to all odd exponents merely by the same distinctness argument.

This missing rational-point step has a precise consequence.  A positive
rational solution of this fixed system would give a primitive counterexample:
clear denominators by scaling `n,d` by a seventh power, then divide their
common gcd `g`.  Because `35=5*7`, the product is divided by `g^35`, a
seventh power; its resulting rational seventh root is necessarily integral.
The individual kernels may change on normalization, but the product-power
property does not.  Thus the existence of a positive rational point on this
one locally soluble fixed-kernel system is already a concrete global
obstruction whose resolution is not supplied here.

## 4. What remains and checks

Theorem 1 leaves the entire region `4n<(k-1)^2d^2` with arbitrary `d` and
arbitrary `k`, including squares at `k>=110`.  The generalized invariant
(7) and condition (9) leave large anchor sets, and the last endpoint pattern
for odd exponents.  The full-unit seventh-power model is not a global
counterexample and does not exclude a new genuinely global descent.  No
assertion above resolves the fifth- or seventh-power problem at `k=35`, or
the unrestricted statement in `Spec.lean`.

The checker verifies all finite squarefree comparisons and explicit
inequalities, sample CRT constructions and exact factorial saturation, the
35-term certificate and its nonsquare sub-APs, and the seventh-power identity.
The infinite-range comparison, deletion invariant, Hensel construction,
and gap inequalities are proved above; they are not claimed to have been
formalized in Lean.  `Spec.lean` retains SHA-256
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
