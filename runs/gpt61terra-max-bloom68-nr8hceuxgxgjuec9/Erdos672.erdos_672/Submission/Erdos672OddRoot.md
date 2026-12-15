# Erdős 672: root congruences and unrestricted splitting-part bounds

## Status and main results

This is **not** a proof or disproof of the unrestricted conjecture and gives
no counterexample.  It does not modify `Submission/Spec.lean`.  No claim of
novelty relative to the literature is made.  The results below use ordinary
mathematics and the explicitly identified finite certificates; they are not
claimed as Lean proofs.  In particular, the only external Diophantine input
is the classical Sylvester--Schur theorem stated precisely in §5.

Write

\[
 T_i=n+id,\quad F_k=\prod_{i=0}^{k-1}T_i,\quad n,d>0,\quad (n,d)=1.
\]
Let `ell` be an odd prime and let

\[
 V=\prod_{\substack{p^a\parallel d\\p\equiv1\pmod\ell}}p^a,
 \qquad W=d/V,\qquad \mathcal P(x)=\prod_{p\le x}p.
\]
Thus `V` contains the **entire** prime powers at primes that split in the
`ell`th cyclotomic field; in particular `ell` itself lies in `W` if it divides
`d`.  The main complete exclusion proved here is:

> **Four infinite split-free families.**  Suppose `F_k=q^ell`.  Then `V>1`
> in each of the following cases, with **no condition such as `6 | d`**:
> 
> * `k=ell`, for every odd prime `ell`;
> * `k=2ell`, for every prime `ell>=7`;
> * `k=3ell`, for every prime `ell>=7`;
> * `k=4ell`, for every prime `ell>=11`.

Equivalently, no such product is an `ell`th power when the step has no prime
`1 mod ell`.  For the original target `k>=35`, this treats, respectively,
`ell>=37,19,13,11`.  If the product is an odd composite power and `ell` is
any of its odd prime divisors, the same conclusion applies.

These families leave steps with splitting primes entirely possible in
principle.  The work also gives **unrestricted-step quantitative bounds**.
For `k=ell`, `ell>=5`, put

\[
 C_1=\frac{\ell-1}{2},\qquad S_1=\frac{\ell^2-1}{12}.
\]
Every hypothetical solution satisfies

\[
 n\le S_1V^2,\quad d<C_1V^2,\quad
 \boxed{\mathcal P(\ell)<\frac{(\ell-1)^2(2\ell-1)}{12}V^4}. \tag{1}
\]
For `k=2ell`, `ell>=7`, put

\[
 J=\frac{(\ell-1)(2\ell-1)}3,\quad
 S_2=\frac{(\ell^2-1)(4\ell^2-1)}{45},\quad H=J^2+S_2.
\]
Then

\[
 \begin{gathered}
 n\bigl(n+(2\ell-1)d\bigr)\le S_2V^4,\quad d^2<JV^4,\\
 \boxed{\mathcal P(2\ell-1)^2<JH^2V^{12}}.                   \tag{2}
 \end{gathered}
\]
For example, (1) at `ell=k=37` gives `V>=176`.  Hence if 149 is the only
prime `1 mod 37` dividing `d`, then `149^2 | d`.  At `ell=53,k=106`, (2)
gives `V>=227893`; if 107 is the only prime `1 mod 53` dividing `d`, then
`107^3 | d`.  The exact arithmetic is checked by the Python program.

There are analogous unrestricted bounds for `3ell` and `4ell`.  If
`k=3ell, ell>=7`, set `h=(3ell-1)/2`; then

\[
 \boxed{n+hd<4h^4V^4,\qquad
        \mathcal P(3\ell)<256h^{15}V^{16}.}                  \tag{3}
\]
If `k=4ell, ell>=11`, define

\[
 b=2\ell(2\ell-1),\quad C=\lceil2b^3/3\rceil,\quad
 D=\lceil C/(4\ell-1)\rceil.
\]
Then

\[
 \boxed{n(n+(4\ell-1)d)\le CV^6,\quad d<DV^6,\quad
        \mathcal P(4\ell)<D(C+bD^2)^2V^{30}.}                 \tag{4}
\]
Using the prime number theorem only to interpret these exact inequalities,
(1)--(4) force, respectively,

\[
 \log V\ge (1/4+o(1))\ell,\quad (1/3+o(1))\ell,\quad
 (3/16+o(1))\ell,\quad (2/15+o(1))\ell.
\]
These statements are conditional on the existence of hypothetical solutions
as `ell` tends to infinity; they do not assert any such solution exists.

Finally there is a general, explicit bound for **every fixed length/exponent
ratio**, including ratios greater than 4:

> **General root theorem.**  Let `m>=1`, `ell>=2m+3` be prime, `k=m ell`,
> `K=k-1`, and
> \[
> N=2^{6m+3}\ell K^{4m+1}.
> \]
> If `F_k=q^ell`, then
> \[
> \boxed{n,d\le NV^{m+1},\qquad
> \mathcal P(k)<k^mN^{m+1}V^{(m+1)^2}.}                       \tag{5}
> \]
> Consequently, for each fixed `m`, every sufficiently large prime `ell`
> forces a splitting prime in `d`; the threshold is effective from (5) and
> the elementary primorial estimate in §5.  More quantitatively, conditionally
> on solutions, `log V >= (m/(m+1)^2+o(1)) ell` for fixed `m`.

As a finite example with `m=4`, `ell=191`, and `k=764`, the exact ratio of
`mathcal P(k)` to `k^m N^(m+1)` has integer part `3220387263`; (5) forces
`V>1`.  Unlike the sharper `m=4` theorem, the general bound alone is not
claimed to settle all smaller primes.

## 1. The root congruence, including the prime `ell`

If `p|d`, primitivity gives `p`-adic units `n,T_i,q`.  If `p!=ell` and
`p not=1 mod ell`, the `ell`th-power map is an automorphism of the units
modulo every `p^a`.  For `p=ell`, if two units have `ell`th powers
congruent modulo `ell^(a+1)`, odd-prime LTE gives congruence of the units
modulo `ell^a`.

This distinction is essential.  Merely reducing `q^ell` modulo `d^a`
would generally lose one `ell` in `q-A`.  Here the **whole symmetric
product** provides an extra factor `ell` in the polynomial remainder when
`ell|d`; therefore no power of `ell` has to be removed from `W`.

Also, for every `k`,

\[
 \boxed{\mathcal P(k)\mid qd.}                                \tag{6}
\]
Indeed, if `p<=k` and `p` does not divide `d`, the `k` indices include a
complete residue system modulo `p`, so `p` divides a term and hence `q`.
Otherwise `p|d`.

## 2. Proof of the general root theorem

Set

\[
 P(t)=\prod_{i=0}^{m\ell-1}(1+it),\qquad
 f(t)=P(t)^{1/\ell}=\sum_{j\ge0}c_jt^j,\qquad c_0=1.
\]
For `p!=ell`, `1/ell` is a `p`-adic integer, so the binomial series shows
`c_j` has no `p` in its denominator.  Modulo `ell`,

\[
 P(t)\equiv(1-t^{\ell-1})^m.
\]
Inductively, for `j<ell-1`, the coefficient of `t^j` in `f^ell` is
`ell c_j` plus `ell` times an integer polynomial in earlier coefficients.
Consequently `c_j` is also `ell`-integral.  Thus

\[
 c_0,\ldots,c_{2m}\in\mathbb Z\qquad(\ell\ge2m+3).            \tag{7}
\]
Define the integer polynomial

\[
 A(n,d)=\sum_{j=0}^m c_jn^{m-j}d^j.
\]
By construction `F_k-A^ell` is divisible by `d^(m+1)`.  If `ell|d`, it is
in fact divisible by `ell*d^(m+1)`: the coefficient of `d^(m+1)` is
`0 mod ell` on both sides, and all higher terms contain another `d`.
The unit-group/LTE argument in §1 gives the exact congruence

\[
 \boxed{W^{m+1}\mid q-A(n,d).}                                \tag{8}
\]
This holds even if `A` is negative or zero as an integer; at primes dividing
`d`, it is a unit because `A=n^m mod d`.

### An elementary real root approximation

On the complex circle `|t|=1/(2K)`, all factors `1+it` lie in the right
half-plane and have absolute value at most `3/2`.  The principal branches
therefore give `|f(t)|<2^m`, and Cauchy's inequality gives

\[
 |c_j|\le2^m(2K)^j.                                           \tag{9}
\]
For all real `t>=0`,

\[
 \left|f(t)-\sum_{j=0}^m c_jt^j\right|
 \le 4\bigl(5^m+(m+1)8^m\bigr)K^{m+1}t^{m+1}.               \tag{10}
\]
For `t<=1/(4K)`, this follows by summing the Cauchy tail.  For
`t>=1/(4K)`, use `f(t)<=(1+Kt)^m<=(5Kt)^m`, use (9) to bound the
truncated polynomial by `(m+1)8^m K^m t^m`, and then use `1/t<=4K`.

If `q!=A`, (8) and (10) imply

\[
 n\le4(5^m+(m+1)8^m)K^{m+1}V^{m+1}.                         \tag{11}
\]
Also `q<(n+Kd)^m` and (9) gives

\[
 |q-A|\le\bigl(1+(m+1)4^m\bigr)K^m(n+d)^m.
\]
If `d>=n`, comparison with `W^(m+1)` yields
`d<=2^m(1+(m+1)4^m)K^m V^(m+1)`; otherwise `d<n` and (11) bounds it.
Both are at most `N V^(m+1)`.

### The equality case is not silently discarded

It remains to handle `q=A`.  There is a first nonzero coefficient
`c_r` with `m<r<=2m`.  Otherwise the monic polynomials
`prod_{i=0}^{k-1}(X+i)` and `A(X,1)^ell` would have the same first `2m`
nonleading coefficients.  Newton identities would give equal power sums
through degree `2m`.  Summing the real squares `A(-i,1)^2` over the `k`
distinct roots of the former polynomial would then equal `ell` times the
sum of `A(rho,1)^2=0` over the `m` roots of `A(X,1)`.  The left side is
strictly positive, since `k>m`.  This contradiction proves the claim.

By (7), `c_r` is a nonzero integer.  The first term of `F_k-A^ell` in
`d` is `ell*c_r*n^(k-r)*d^r`.  If `q=A`, division by `d^r` and reduction
modulo `d`, using `(n,d)=1`, give

\[
 d\mid\ell c_r,\qquad d\le\ell 2^m(2K)^{2m}.                 \tag{12}
\]
Moreover (9) shows that for

\[
 t\le [4\cdot2^m(2K)^{2m+1}]^{-1}
\]
the tail after `c_r t^r` has absolute value at most half that term.  Hence
`f(t)` cannot equal the truncated polynomial there.  If `q=A`, then

\[
 n<4\cdot2^m(2K)^{2m+1}d
 \le 2^{6m+3}\ell K^{4m+1}=N.                                 \tag{13}
\]
Thus `n,d<=N V^(m+1)` holds also in the equality case.  Finally (6) and
`q<(n+Kd)^m` prove (5).  This explicitly handles the otherwise serious
possibility that the polynomial approximation equals the integer root.

## 3. The sharper `ell` and `2ell` families

For positive `U_i>=A>0`, mean `B`, and geometric mean `q`, the harmonic--
geometric mean inequality and the identity

\[
 \frac1{U_i}=\frac1B-\frac{U_i-B}{B^2}
              +\frac{(U_i-B)^2}{B^2U_i}
\]
show

\[
 B-q\le\frac{1}{\ell A}\sum_{i=0}^{\ell-1}(U_i-B)^2.          \tag{14}
\]

### Length `ell`

For `ell>=5`, take `U_i=T_i`, `B=n+C_1d`.  The centered index deviations
sum to 0 and their squares sum to 0 modulo `ell`.  It follows as in §1
that `W^2 | B-q`, including at `ell`.  Strict AM--GM gives `n<q<B`.
Together with (14), this proves (1) and its displayed bounds.

The split-free exclusion itself is even simpler and includes `ell=3`.
Since `sum_{i=0}^{ell-1} i` is a multiple of `ell`,
`F_ell-n^ell` is divisible by `d` and, when `ell|d`, by `ell*d`.
Thus `W|q-n`.  If `V=1`, then `q=n+jd` for an integer `j>=1`.
AM--GM makes `j<(ell-1)/2`, so `T_{j+1}>1`.  But `q=T_j` and
`T_{j+1}|q^ell`, whereas `(T_j,T_{j+1})=1`, a contradiction.

### Length `2ell`

Pair opposite terms:

\[
 U_i=T_iT_{2\ell-1-i}=A+b_id^2,\quad
 A=n(n+(2\ell-1)d),\quad b_i=i(2\ell-1-i),\quad 0\le i<\ell.
\]
Their mean is `B=A+Jd^2` and their variance is `S_2 d^4`.  For `ell>=7`,
`sum(b_i-J)^2=0 mod ell`, since `b_i mod ell` is a quadratic and
`sum i^r=0 mod ell` for `0<=r<=4`.  It follows that `W^4 | B-q`.  Strict
AM--GM gives `A<q<B`; (14) yields `A<=S_2V^4` and `d^2<JV^4`.
Using (6) gives the exact squared inequality in (2).

For `V=1`, `J<2ell^2/3` and `H<8ell^4/15`, so `qd<ell^5`.
On the other hand `mathcal P(2ell-1)>ell^5`.  For `ell=7,11,13` this
is the exact arithmetic checked in the script.  For `17<=ell<=175`, the
fixed product `mathcal P(31)=200560490130` exceeds `175^5`.  For
`ell>=176`, Bertrand gives primes in the five disjoint intervals
`(ell/2^j,ell/2^(j-1))`, `j=0,...,4`.  They are all greater than 11,
and their product times `2*3*5*7*11=2310` exceeds
`2310 ell^5/2^10>ell^5`.  This proves the split-free `2ell` family.

## 4. The sharper `3ell` and `4ell` families

### Length `3ell`: strict concavity

Let `h=(3ell-1)/2`, `X=n+hd`, `t=d^2/X^2`, and

\[
 f(t)=\prod_{j=1}^h(1-j^2t)^{1/\ell},\quad
 C=h(h+1)/2,\quad B=X^3-CXd^2.
\]
Here `0<t<1/h^2` and `q=X^3 f(t)`.  Put
`a_j=j^2/(1-j^2 t)` and `S_r=sum a_j^r`.  Cauchy gives
`S_2^2<=S_1S_3`, so `S_1^2/S_2` is nonincreasing in `t`.  At 0 its
value is

\[
 \frac{5\ell h(h+1)}{2(3h(h+1)-1)}<\ell.
\]
Consequently `f''=f(S_1^2/ell^2-S_2/ell)<0`, and `q<B`.
When `t<=1/(2h^2)`, the second-derivative remainder is less than
`3h^4 t^2`; when `t` is larger, the trivial `1-Ct-f(t)<1` is less than
`4h^4 t^2`.  Thus

\[
 0<B-q<4h^4d^4/X.                                              \tag{15}
\]
The coefficient of `d^2` in `F_3ell` matches `B^ell` because
`sum j^2=ell*C`.  For `ell>=7`, the next coefficient has an extra factor
`ell`, since `sum j^4=0 mod ell`.  Therefore `W^4 | B-q`, including at
`ell`.  Inequality (15) gives `X<4h^4 V^4`, and (6) gives (3).

### Length `4ell`: strict negative skewness

Write `k=4ell`, `M=2ell`, `A=n(n+(k-1)d)`, `Z=d^2`, and

\[
 b_i=i(k-1-i)\quad(0\le i<M),\qquad
 f(t)=\prod_{i=0}^{M-1}(1+b_it)^{1/\ell}.
\]
Its quadratic Taylor coefficients `c_1,c_2` are integers for `ell>=11`.
Indeed, modulo `ell` each `b_i` is `-i(i+1)`, each residue occurs twice,
and `sum b_i^r=0 mod ell` for `r=1,2,3` because `2r<ell-1`.
Newton identities give the corresponding first three elementary symmetric
sums divisible by `ell`; the first two give integral `c_1,c_2`.
Set

\[
 B=A^2+c_1AZ+c_2Z^2,\qquad q=A^2 f(Z/A).
\]
The same three symmetric-sum divisibilities give `W^6 | B-q`.

We use the following elementary lemma: a strictly increasing, strictly
concave finite real sequence of length at least 3 has **negative third
central moment**.  To see it, list the negative deviations from the mean
as `alpha_1>=...>=alpha_s>0` and the positive deviations in decreasing
order as `beta_1>=...>=beta_t>0`.  Symmetric pair sums in a concave
sequence show that the mean is at most the central entry, for odd length,
and less than the upper central entry, for even length; thus `s<=t`.
For each `i<s`, strict concavity makes
`alpha_i-alpha_(i+1)>beta_i-beta_(i+1)`.  Hence `alpha_i-beta_i` strictly
decreases up to `i=s`; after zero-padding the `alpha` list it is negative.
The difference between the two sorted lists can therefore change sign at
most once, from positive to negative.  Since their total sums agree, every
initial partial sum of the padded `alpha` list is at least the corresponding
partial sum of the `beta` list.  The majorization is strict: for `s>=2` the
differences above are strict, while if `s=1` the positive list has at least
two entries (otherwise strict concavity and length at least 3 fail).
Strict convexity of `x^3` on nonnegative reals gives
`sum alpha_i^3>sum beta_i^3`.

For `a_i=b_i/(1+b_it)`, the sequence is strictly increasing and strictly
concave.  Direct differentiation gives

\[
 f'''(t)=4f(t)\frac1M\sum_i(a_i-\bar a)^3<0.
\]
Since `b_i<=b=2ell(2ell-1)`, also
`|f'''(t)|<=4b^3`: use `f(t)<=(1+bt)^2` and
`|a_i-bar a|<=b/(1+bt)`.  Taylor's formula gives

\[
 0<B-q\le \frac{2b^3d^6}{3A}.                                 \tag{16}
\]
Combining with `W^6 | B-q` proves `A<=CV^6` and `d<DV^6`.  Since every
pair-product is at most `A+bd^2`, `q<(A+bd^2)^2`; (6) then proves (4).

## 5. Split-free finite cases and primorial comparisons

The exact smooth-number certificates are not conjectural searches over
`n,d`: the preceding inequalities bound the **entire** range.  We use this
classical theorem in precisely the following form:

> If `n>k`, `d>0`, `(n,d)=1`, and `k>=2`, the product `F_k` has a prime
> divisor `p>k` (Sylvester--Schur).

When `V=1` in the `3ell` case, (3) gives `X<4h^4` and hence every term
is `<8h^4`.  A prime `p>k` occurs in at most one term, with exponent a
multiple of `ell`; but `(k+1)^ell>8h^4`.  Thus every term is `k`-smooth,
and Sylvester--Schur makes `n<=k`.  Also `d<4h^3`.
For `ell=7,11,13,17,19,23`, the Python program enumerates every `k`-smooth
first term `n+d` in this range and checks the other terms.  It finds no
primitive progression with `d>=2`; the independent C++-style sieve used
in development gives exactly the same counts.  For `d=1`, Bertrand gives
a prime in `(N/2,N]`, where `N=n+k-1`; since `n<=k`, this prime is an
actual term and appears exactly once.

For `ell>=29`, (3) with `V=1` contradicts the primorial inequality.
For primes `29<=ell<=43`, use
`mathcal P(87)>256*64^15`; for `47<=ell<=83`, use
`mathcal P(141)>256*124^15`.  For `ell>=89`, `mathcal P(3ell)>(3ell)^15`
by the elementary lemma below, and this exceeds `256h^15`.

In the `4ell` case with `V=1`, (4) gives `A<=C` and each term is `<=C`.
Since `(k+1)^ell>C`, the same argument shows all terms are `k`-smooth
and `n<=k`; also `d<=floor((C-1)/(k-1))`.  The C++ certificate checks
all primitive `n,d` in this range for `ell=11,13,17,19,23,29,31` and finds
no all-smooth progression with `d>=2`; an independent Python enumeration
reproduces every stage count.  Again Bertrand eliminates `d=1`.
For the 37 primes `37<=ell<=223`, the Python program checks exactly that
`mathcal P(4ell)>D(C+bD^2)^2`.  For `ell>=225`, put `N=4ell`.
The elementary inequalities `b<N^2/4`, `C<N^6/64`, and `D<N^5/32`
give `D(C+bD^2)^2<N^29`, while the lemma gives `mathcal P(N)>N^29`.
These cover all primes `ell>=11`.

### An elementary primorial lemma

For every integer `N`,

\[
 \mathcal P(N)\ge\frac{2^{N-1}}{N^{\sqrt N}}.                \tag{17}
\]
Let `L=lcm(1,...,N)`.  The beta integral
`1/[N binom(N-1,j)]=integral_0^1 x^j(1-x)^(N-1-j) dx`, expanded into
unit fractions with denominators at most `N`, shows that
`N binom(N-1,j) | L`.  Thus `L>=2^(N-1)`.  In `L/mathcal P(N)` only
primes at most `sqrt N` contribute extra powers; their product is at most
`N^sqrt N`, giving (17).  For `N>=256`,
`log_2 N<=sqrt N/2`.  It follows immediately from (17) that
`mathcal P(N)>N^15` for `N>=256`, and
`mathcal P(N)>N^29` for `N>=900`.

## 6. Verification and exact remaining gap

```
python3 Submission/Erdos672OddRootCheck.py
c++ -O3 -std=c++17 -fopenmp Submission/Erdos672OddRootSmooth4.cpp -o /tmp/e672root4
OMP_NUM_THREADS=12 /tmp/e672root4
python3 Submission/Erdos672OddRootCheck.py --four-independent --workers 12
sha256sum Submission/Spec.lean
```

The Python checker performs exact coefficient/congruence and inequality
sanity checks, all displayed finite primorial comparisons, the complete
`3ell` smooth enumeration, and optionally a separate complete `4ell`
enumeration.  The `4ell` C++ and Python stage counts agree; the largest
case checks 119,531,090 primitive candidates after the first smooth term,
with zero all-smooth progressions.  The finite code uses no unproved
hypothesis about an actual perfect-power product.  The general theorem,
root congruences, skewness/concavity, and all-length estimates are proved
above; checking finitely many examples of them is not a substitute for that
proof.

The unrestricted odd case remains open here.  In particular:

* none of these arguments rules out arbitrary large splitting part `V`;
* (5) requires `ell>=2m+3`, and the sharper families only treat the
  specified ratios `k/ell`; e.g. fixed cubes at arbitrarily large length
  are not settled;
* lengths not divisible by the chosen prime exponent are not covered by
  the general root theorem; the root bounds alone do not rule out fifth or
  seventh powers at length 35.  The separate computer-assisted argument in
  `Erdos672Odd35to37.md` does rule out those two powers at lengths 35--37;
* no valid positive primitive power-product counterexample was found.

The exact remaining problem is still to control the simultaneous global
`ell`-power-free core equations when arbitrary split-prime powers divide
`d`, and to cover the other length/exponent ratios.  Neither the bounds
above nor independent local solubility supplies that missing step.
