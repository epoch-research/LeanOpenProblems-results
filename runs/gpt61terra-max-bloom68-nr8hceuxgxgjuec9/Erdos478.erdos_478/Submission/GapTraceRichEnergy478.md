# Gap-trace simplifications and a smaller global factorial-energy constant

## Outcome and scope

Let `p` be an odd prime, `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and

\[
 r(a)=\#\{1\le n\le q:f_n=a\},\qquad
 C_2=\sum_{a\in\mathbb F_p^*}{r(a)\choose2}.
\]

There is a **noncircular all-prime global estimate**, derived below from the
actual ordered-factorial recurrence and the Stevens--de Zeeuw incidence
theorem:

\[
 \boxed{\displaystyle
 C_2\le {\pi\over4\sqrt3}\,q^{3/2}+O(q^{34/23}).}       \tag{A}
\]

The implied constant is absolute. This improves the explicit leading
coefficient `pi/(4 sqrt(2)) = 0.555360...` of the previously documented
weighted-window estimate to `pi/(4 sqrt(3)) = 0.453449...`, a reduction of
about 18.35%. The exponent remains `3/2`; (A) does **not** prove `C2=O(p)`,
any Poisson moment, a fixed-proportion image deviation, or the Erdős 478
limit. I have not checked (A) against the entire literature, so make no
literature-wide novelty claim.

The note also gives genuinely evaluated field traces obtained by summing
`P_d(x)=prod_(j=1)^d(x+j)` over **all gaps**, including one-dimensional
hypergeometric formulas for the second and third power traces, an integer
hockey-stick identity and its mod-`p^2` refinement, and a partial-fraction
formula for the inverse trace. These are not a closed asymptotic for `C2`:
the singleton projector still needs the entire growing family of power
traces. The exact mod-`p^2` projector recorded below also does not by itself
estimate that family. The endpoint `x=0` is retained explicitly. No change
was made to `Submission/Spec.lean`.

## 1. Exact full-gap power traces

Let

\[
 P_d(X)=\prod_{j=1}^d(X+j),\quad 1\le d\le q,\qquad
 \rho_d=\#\{x\in\mathbb F_p:P_d(x)=1\}.
\]

If `P_d(x)!=0`, the least representative of `x` is in `[0,q-d]`.
The roots therefore correspond exactly to pairs `0<=x<x+d<=q` with equal
factorial residues. Since `f_0=f_1=1`,

\[
 \boxed{\sum_{d=1}^q\rho_d=C_2+r(1).}                     \tag{1}
\]

For a positive integer `s`, put

\[
 T_s=\sum_{d=1}^q\sum_{x\in\mathbb F_p}P_d(x)^s\in\mathbb F_p.
\]

The values at the `d` poles `x=-1,...,-d` are zero. Set `k=q-d`.
Wilson gives, on the nonzero interval,

\[
 P_d(x)=\frac{(-1)^{x+k+1}}{x!(k-x)!}.
\]

Thus the complete gap sum is the single Franel-type sum

\[
 \boxed{\displaystyle
 T_s=\sum_{k=0}^{q-1}\frac{(-1)^{s(k+1)}}{(k!)^s}
        \sum_{x=0}^k(-1)^{sx}{k\choose x}^{s}.}           \tag{2}
\]

All factorial denominators here are nonzero in `F_p`. For `s=1`, the inner
alternating sum vanishes except at `k=0`, so `T_1=-1`. Vandermonde's and
Dixon's binomial identities further give the explicit, `O(p)`-term field
invariants

\[
 \boxed{\displaystyle
 T_2=\sum_{k=0}^{(p-1)/2}{\binom{2k}{k}\over(k!)^2},\qquad
 T_3=-\sum_{n=0}^{\lfloor(p-1)/3\rfloor}
          {(-1)^n(3n)!\over(n!)^3((2n)!)^3}.}              \tag{3}
\]

For `T_2`, use `sum_x binom(k,x)^2=binom(2k,k)` and note that this
binomial coefficient is divisible by `p` when `(p+1)/2<=k<p`. For `T_3`,
the alternating cubic sum is zero when `k` is odd; for `k=2n`, Dixon's
identity is

\[
 \sum_{x=0}^{2n}(-1)^x{2n\choose x}^3
   =(-1)^n{(3n)!\over(n!)^3}.
\]

Terms with `3n>=p` vanish. In the retained range `2n<p`, so every
denominator is invertible. Both summands are hypergeometric: if `a_k` is
the summand of `T_2` and `b_n` is the summand of `-T_3`, then

\[
 a_0=b_0=1,\quad
 a_{k+1}={2(2k+1)\over(k+1)^3}a_k,\quad
 b_{n+1}=-{3(3n+1)(3n+2)\over8(n+1)^5(2n+1)^3}b_n.        \tag{3a}
\]

These recurrences are used only within the displayed truncation ranges,
where their denominators are nonzero. Formulas (3) are actual complete
sums, not average-over-target asymptotics.

There is nevertheless a precise singleton barrier. For all `z in F_p`,

\[
 \mathbf 1_{z=1}=-\sum_{s=1}^{q}z^s
 \quad\text{in }\mathbb F_p,
\]

including `z=0`. Also `T_q=sum_d(p-d)=pq/2=0` in the field. Hence

\[
 \boxed{C_2+r(1)\equiv-\sum_{s=1}^{q-1}T_s\pmod p.}     \tag{4}
\]

Knowing (3) for a fixed number of powers does not estimate the remaining
`p-O(1)` traces. Formula (4) is a congruence, not an asymptotic for its
ordinary integer left-hand side. Computing all its Franel sums just
repackages the singleton problem; it is **not** the input to (A).

## 2. Two-dimensional generating function and the `p^2` check

As an identity of formal power series over the integers,

\[
 \sum_{x,d\ge0}P_d(x)u^x{z^d\over d!}
 =\sum_{x,d\ge0}{x+d\choose d}u^xz^d
 ={1\over1-u-z}.                                           \tag{5}
\]

For each `1<=d<=q`, hockey-stick summation gives the **integer** identity

\[
 \sum_{x=0}^{q-d}P_d(x)=d!{p\choose d+1}.                 \tag{6}
\]

Consequently, writing `W_p=((p-1)!+1)/p`,

\[
 \boxed{\displaystyle
 \sum_{d=1}^q\sum_{x=0}^{q-d}P_d(x)
 \equiv-1+p\left(W_p+\sum_{d=1}^{p-2}
                      {(-1)^d d!\over d+1}\right)\pmod{p^2}.}
                                                                    \tag{7}
\]

In the correction term the fractions are interpreted in `F_p`. The proof
uses `binom(p,d+1)=p binom(p-1,d)/(d+1)` and
`binom(p-1,d)=(-1)^d mod p`. Equation (6) proves `T_1=-1` after reduction
modulo `p`; in (7) the sum is over the **nonwrapping** triangle, not all
least-representative field points, since the omitted terms need not vanish
modulo `p^2`.

A correct lift of the target projector is also possible. Let `phi=p(p-1)`
and `[z]_(p^2)` denote the least nonnegative residue. Euler's theorem and
the fact that `phi>=2` imply

\[
 \boxed{\displaystyle
 C_2+r(1)=\left[
 \sum_{d=1}^q\sum_{x=0}^{q-d}
 \left(1-(P_d(x)-1)^{\phi}\right)\right]_{p^2}.}          \tag{8}
\]

Each summand is congruent to 1 when `P_d(x)=1 mod p` and to 0 otherwise.
The count is at most `binom(p,2)<p^2`, so the residue uniquely recovers the
integer. But (8) is only an exact projector: expanding it requires many
power traces of degree growing with `p`. In particular, (7) alone does not
control (8), and (8) is not claimed to be a noncircular simplification of
`C2`.

### A separately evaluated inverse trace

For completeness, if zero polynomial values are omitted, then

\[
 \sum_{x:P_d(x)\ne0}P_d(x)^{-1}=
 \begin{cases}
  0,&d\text{ odd},\\[2mm]
  {2\over(d-1)(d-1)!},&d\text{ even}.
 \end{cases}                                               \tag{9}
\]

For `d>1`, use

\[
 {1\over P_d(X)}=\frac1{(d-1)!}
   \sum_{j=1}^{d}{(-1)^{j-1}{d-1\choose j-1}\over X+j},
\]

sum over `F_p` after removing all poles, and use
`sum_(k=0)^n (-1)^k binom(n,k) H_k=-1/n`. The `d=1` case is immediate.
Thus `T_(q-1)=2 sum_(j odd,1<=j<=p-2) 1/(j j!)`. For the two ordinary
left-factorial sums

\[
 A=\sum_{n=0}^{q}f_n,\qquad B=\sum_{n=0}^{q}(-1)^nf_n,
\]

Wilson and the ordered-pair expansion yield

\[
 AB=1-2\sum_{\substack{1\le j\le p-2\\j\text{ odd}}}{1\over j\,j!}
 \quad\text{in }\mathbb F_p.                              \tag{10}
\]

Indeed `sum f_n^(-1)=-B` and
`(sum f_n)(sum f_n^(-1))=p+T_1+T_(q-1)`. This identity controls another
power trace, not the full singleton projector.

## 3. Actual-order incidence bound on rich factorial values

For `B subset F_p^*`, write `K=|B|`,

\[
 M(B)=\#\{1\le n\le q:f_n\in B\},
 \quad L(B)=\#\{2\le n\le q-1:f_{n-1},f_n,f_{n+1}\in B\}.
\]

If `K^3 <= c p^2` for a sufficiently small absolute `c`, then

\[
 \boxed{L(B)\ll K^{15/8},\qquad
        M(B)\le \frac{2q}{3}+O(K^{15/8}+1).}               \tag{11}
\]

This holds for *arbitrary* `B`, including one chosen after seeing all the
factorials. It is the local incidence estimate from
`Submission/FactorialFiberTail.md` and
`Submission/IndependentIncidenceResultants.md`; the proof is repeated to
make clear that no collision estimate is assumed.

Put `X=B^{-1}` and

\[
 R(z)=\#\{(b,x)\in B\times X:b^2x+b=z\},\qquad
 U=\sum_{z\in B}R(z).
\]

If three consecutive factorial values lie in `B`, choose
`b=f_n, x=f_(n-1)^(-1)`. Then `bx=n` and
`b^2x+b=(n+1)f_n=f_(n+1) in B`. The resulting pairs `(b,x)` are distinct
because their product is the distinct field element `n`; hence `L(B)<=U`.
Cauchy gives `U^2<=K sum_z R(z)^2`.

For `b!=c`, equality of two representations gives the line

\[
 y=(b/c)^2x+(b-c)/c^2,\quad x,y\in X.                    \tag{12}
\]

A line is produced by at most two ordered `(b,c)` pairs: its nonzero
intercept and its slope determine `b/c` up to two choices and then determine
`c`. Thus there are `Theta(K^2)` distinct lines for `K>=3`. Stevens--de
Zeeuw's Cartesian point-line theorem, with `|X|=K`, `Theta(K^2)` lines and
`K^3<<p^2`, gives `I(X x X, lines)<<K^(11/4)`. The `b=c` diagonal has
`K^2` representations, so `sum R^2<<K^(11/4)` and
`U<<K^(15/8)`. Cases `K<=2` are trivial. Finally, every position outside
`B` spoils at most three of the `q-2` possible consecutive triples. Thus
`L(B)>=3M(B)-2q-2`, proving (11).

The incidence theorem used here is Theorem `cartszemtrot` in the locally
available source `/corpus/src/1609.06284/1609.06284.tex`. Its size conditions
are explicitly satisfied in the application below.

## 4. The weighted window with a restricted set of values

For every `H>=1`, put `w_j=sin(pi(j+1)/(H+1))`, `0<=j<H`, and
`W=sum_j w_j`. Let

\[
 E(B)=\sum_{a\in B}r(a)^2,\quad
 c_d(B)=\#\{1\le n<n+d\le q:f_n=f_{n+d}\in B\}.
\]

The nonzero polynomial `P_d-1` has degree `d`, hence
`c_d(B)<=d` for `1<=d<q`; put it equal to zero for `d>=q`.
Weighted zero-padded windows, followed by Cauchy separately for each
`a in B`, give

\[
 W^2E(B)\le(q+H-1)\left[
 M(B)\sum_jw_j^2+
 2\sum_{1\le d<H}c_d(B)\sum_{j=0}^{H-1-d}w_jw_{j+d}\right].
                                                                    \tag{13}
\]

All weights are nonnegative, so bound `c_d(B)` by `d`. The exact sums are

\[
 W=\cot{\theta\over2},\quad \sum_jw_j^2={H+1\over2},\quad
 \sum_{i,j}|i-j|w_iw_j=
 { (H+1)\cos\theta\over4\sin^2(\theta/2)},\quad
 \theta={\pi\over H+1}.
\]

They imply the finite restricted-energy inequality

\[
 \boxed{\displaystyle
 E(B)\le{(q+H-1)(H+1)\over4}
       \left[1+(2M(B)-1)\tan^2{\pi\over2(H+1)}\right].} \tag{14}
\]

No assertion about equidistribution of the values in `B` is used.

## 5. Proof of the improved full-energy estimate

Choose `T=ceil(q^(11/23))` and let `B={a:r(a)>=T}`. Then

\[
 K\le q/T\le q^{12/23},\qquad K^3\le q^{36/23}=o(p^2),
\]

so (11) applies for large `p`. It yields

\[
 M(B)\le {2q\over3}+O(q^{45/46}).                         \tag{15}
\]

The complementary, non-rich fibers obey the noncircular bound

\[
 \sum_{a\notin B}r(a)^2\le (T-1)q\ll q^{34/23}.           \tag{16}
\]

Choose `H` to be an integer nearest to `pi sqrt(q/3)`. Inserting (15) into
(14) and expanding `tan` gives

\[
 \begin{aligned}
 E(B)
 &\le q\left({H\over4}+{\pi^2(2q/3)\over8H}\right)
       +O(q^{34/23})\\
 &= {\pi\over2\sqrt3}q^{3/2}+O(q^{34/23}).
 \end{aligned}                                             \tag{17}
\]

The error from (15) is `O(q^(45/46) * q/H)=O(q^(34/23))`; all finite-window
and Taylor errors are `O(q)`. Combining (16)--(17) with
`sum_a r(a)^2=q+2C_2` proves (A). Small primes are absorbed in the absolute
`O` constant.

The threshold exponent `11/23` balances the light-fiber term `qT` with the
incidence error `q^(1/2)(q/T)^(15/8)`. The substantial arithmetic input
beyond the degree bounds is (11): it uses *three consecutive actual
factorials* and the fixed numeric multiplier order. The previous
`pi/(4 sqrt(2))` coefficient follows from (14) with `B=F_p^*` and `M=q`;
using only `c_d<=d` cannot justify the stronger `2q/3` rich-mass input.

## 6. Checks and limits

`python3 Submission/check_gap_trace_rich_478.py` checks the gap/root endpoint
identity, the exact integer and mod-`p^2` hockey-stick formulas, the lifted
projector, the inverse trace, and the Vandermonde/Dixon formulas for all 25
odd primes through 101. For primes through 43 it checks every power in (2)
and the singleton congruence (4). It exhausts all target sets `B` for
`p<=11`, and samples further `B` through 41: 1,404 `(p,B)` instances check
the incidence line multiplicity and energy, the triple injection, the
rich-mass combinatorics, and the finite sine-window inequality for several
`H`. Direct windows are independently accumulated in a subsample.

The independently implemented direct-triangle checker
`Submission/check_gap_trace_independent_478.cpp` verifies the collision count,
endpoint relation, four evaluated traces, recurrences, and (10) for the 303
odd primes through 2003. It can be built and run with
`g++ -O3 -std=c++17 -Wall -Wextra -Wconversion Submission/check_gap_trace_independent_478.cpp -o /tmp/check-gap478 && /tmp/check-gap478`.
An additional independent script checked `3M(B)-2q-2<=L(B)` for seven rich
thresholds on all 1,228 odd primes below 10,000; the sine distance identity
was independently checked for `1<=H<=500`. For example at `p=101`,
`C2=47`, `r(1)=2`, `(T1,T2,T3,T_(q-1))=(100,66,79,74)` in `F_101`.
These finite checks do not prove the incidence theorem or replace the proof
above. Nor do they justify extrapolating to a Poisson law.
