# Erdős 672: four-square grouping and a quadratic-residue sieve

This is **not a proof or disproof of the unrestricted conjecture**.  It
records unconditional conditional criteria, including a uniform restriction
on the common difference for arbitrarily long progressions.  The new
calculation below is not claimed to be new relative to the literature.
`Spec.lean` is unchanged.  Write

\[
 T_i=n+id>0\quad(0\leq i<k),\qquad F=\prod_{i=0}^{k-1}T_i,
 \qquad (n,d)=1,\quad d>0.
\]

In particular, all square obstructions also exclude every even exponent.
`ConcordantDescent.fermat_four_squares` and its Euler consequence are
already proved in Lean; the Lean results in this note do not use the
`sorry` declarations in `Spec.lean`.

## Main criterion: how many small primes must be missing from the step?

Let

\[
 Q=\{p<k:p\text{ an odd prime},\ p\nmid d\},\qquad m=|Q|,
\]

and let `L` be the number of **odd** terms of the original AP.  Thus
`L=k` when `d` is even, whereas `L>=floor(k/2)` when `d` is odd.  Also let
`R` be the set of odd primes occurring to an **odd** exponent in at least
one odd term, and let `t=|R|`.  Unlike `Q`, this records primes that actually
occur in the terms' squareclasses; a priori `R` can include primes `>=k`.

**Theorem, with exact finite certificates.** For every primitive positive AP,
even without assuming its product square, if `L >= B_b` for any row below,
then `t >= b+1`.  If in addition `F` is square, every prime in `R` is in
`Q`, so `m >= t >= b+1`.

| `b` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 20 | 21 | 30 | 50 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B_b` | 4 | 7 | 11 | 12 | 15 | 20 | 25 | 30 | 33 | 40 | 44 | 55 | 55 | 100 | 105 | 160 | 310 |

Equivalently, if at most `b` odd primes below `k` fail to divide `d`,
and `L>=B_b`, the product is not an even power.  More strongly, even if
many primes fail to divide `d`, the same conclusion holds when the union
of prime supports of the odd terms' squarefree kernels has size at most `b`.
There is no upper bound on `n`, `d`, or `k`.

For even `d`, using the additional square-product hypothesis gives improved
thresholds `C_b`: if `F` is square, `d` even, and `k>=C_b`, then
`t>=b+1` and hence `m>=b+1`.  In the same column order as above:

| `b` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 20 | 21 | 30 | 50 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `C_b` | 4 | 4 | 6 | 10 | 15 | 20 | 25 | 30 | 33 | 35 | 42 | 55 | 55 | 100 | 105 | 160 | 310 |

For instance, at every length `k>=110`, a square-product counterexample
would have to satisfy

* if `d` is odd, at least **13 distinct odd primes actually occur** in the
  squarefree kernels of the odd terms; each is below `k` and does not divide
  `d`, and the prime 2 is also missing (so at least 14 primes are missing);
* if `d` is even, at least **22 odd primes actually occur** in the
  squarefree kernels of the terms, each below `k` and not dividing `d`.

At `k=110` there are 28 odd primes below `k`, so in the latter case `d`
could be divisible by at most six of them.  Similarly, at every `k>=320`
a putative square product requires at least 32 missing primes when `d` is
odd, and at least 51 missing odd primes when `d` is even.  These are
necessary conditions, not an exclusion of all steps.

The table is proved below using finite, exact arithmetic and Fermat's
theorem.  The verifier `Erdos672SquareclassesCheck.py` checks all the
listed rows and the finite four-AP hitting statements, without Sage, floating
point, probabilistic search, or use of the conjecture.  The general sieve
criterion itself is a pen-and-paper proof and also applies to any larger
values for which its finite inequalities can be certified.

### Proof: the squareclass support

Write each `T_i=a_i x_i^2`, where `a_i` is its positive squarefree kernel.
If `p|d`, primitivity gives `p∤T_i`.  If `p>=k`, it divides at most one
term: two such divisibilities imply `p|(i-j)d`, hence `p|i-j`, impossible
for distinct indices in the range.  As `F` is square, its exponent in that
one term is even.  Therefore each `a_i` is a product of primes `<k` not
dividing `d`.  For an odd `T_i`, only the odd primes in `Q` occur.

The odd terms themselves form a primitive AP

\[
 U_j=A+j\Delta\quad(0\le j<L),\qquad A\text{ odd},\quad
 \Delta>0\text{ even},\quad (A,\Delta)=1.
\]

If `d` is even, take `(A,Delta)=(n,d)`; otherwise take the first odd term
and `Delta=2d`.  Primitivity makes every prime in `R` coprime to `Delta`.
If the full product is square, `R` is contained in `Q` by the preceding
support argument.  In that case every prime of `R` occurs to odd exponent
in at least *two* terms, since the total exponent is even.  The following
lemma gives the table for `R` even without a square-product assumption.

**Odd-AP lemma.**  Let `U_j` be such a primitive odd AP, and suppose its
squarefree kernels are all supported on a set `Q` of at most `b` odd
primes, each coprime to `Delta`.  Then `L < B_b` for every certified row.

If `Q` is empty, all the terms are squares, and four terms contradict
Fermat.  Otherwise put `p=min Q`.  If `p>=L`, every prime in `Q` divides at
most one term, so at most `b` positions can be nonsquares.  With
`L>=4(b+1)`, one of `b+1` disjoint consecutive blocks of four contains only
squares.  For the small improved bounds in the table we use the exact
finite alternatives

\[
\begin{array}{c|rrrrrrrrr}
 b&0&1&2&3&4&5&6&7&8\\
 \beta_b&4&7&11&12&14&16&18&20&22
\end{array}
\]

where every set of at most `b` bad positions in `[0,beta_b)` misses some
four-term index AP.  The program verifies every set of exactly `b` bad
positions; a smaller bad set can be enlarged.  For example, for `b=4` this
is only `binom(14,4)=1001` cases.  The remaining rows use the elementary
`4(b+1)` bound, not this finite computation.

Now suppose `p<L`.  The first `p` terms take all residues modulo `p`.  Put
`r=(p-1)/2`.  Each of the `r` nonzero **nonresidue** terms has squareclass
containing some prime `q` in `Q\{p}` with Legendre symbol `(q/p)=-1`.
Indeed `p` does not divide such a term, and a product of quadratic residues
and a square cannot be a nonresidue.  Since every `q>p` divides at most one
of the first `p` terms, `r<=b-1`; hence

\[
 p\le 2b-1.                                                    \tag{1}
\]

For any `N<=L`, the first `N` terms contain at least `r floor(N/p)`
nonresidues modulo `p`.  A fixed eligible `q>p` accounts for at most

\[
 C(N,p,q)=\min\!\left(\left\lceil\frac Nq\right\rceil,
 r\left\lceil\frac N{pq}\right\rceil\right).                    \tag{2}
\]

The first bound counts all `q`-divisible indices.  For the second, for
**each** nonresidue class modulo `p`, CRT gives one index class modulo
`pq`; the step is a unit at both primes.  If `q_1<...<q_{b-1}` are the
first `b-1` primes *greater than `p`* with `(q_i/p)=-1`, then `C` is
nonincreasing in `q`, so the following is necessary:

\[
 r\left\lfloor\frac Np\right\rfloor
 \le \sum_{i=1}^{b-1} C(N,p,q_i).                               \tag{3}
\]

Padding by eligible primes that are not actually in `Q` only makes the
right-hand side larger.  By (1), it suffices for each odd prime
`p<=2b-1` to exhibit one `N<=B_b` that violates (3), and to ensure
`B_b>=beta_b` (or `4(b+1)` for the later rows).  This is exactly what the
finite checker does.  As examples, for `b=12` its witnesses are:

| p | N | left side of (3) | upper bound in (3) |
|---:|---:|---:|---:|
| 3 | 45 | 15 | 14 |
| 5 | 55 | 22 | 21 |
| 7 | 49 | 21 | 20 |
| 11 | 55 | 25 | 23 |
| 13 | 39 | 18 | 15 |
| 17 | 34 | 16 | 14 |
| 19 | 38 | 18 | 14 |
| 23 | 46 | 22 | 13 |

For `b=21` it verifies all 12 odd primes through 41, and the largest
witness length is 105.  This proves the lemma, the `B_b` table, and the
displayed consequences.

For the improved `C_b` table, assume `d` even and `F` square.  Then
`L=k` and every active prime in `R` is less than `k`, so the case
`p>=L` cannot arise for the actual support `R`.  If `R` is empty, four
squares contradict Fermat; otherwise (1) and (3) apply with `Q=R`.  The
same checker verifies a violating `N<=C_b` for every odd prime `p<=2b-1`;
for `b=0,1` there are no such primes.  No finite hitting-set hypothesis is
needed in this even-step case.  Notice that the argument uses *individual
local unit conditions*, not just even total valuations.

For arbitrary fixed `b`, even without a table, van der Waerden's theorem
also gives a uniform bound: among `W(2^b,4)` terms whose kernels are
supported on `b` primes, four have the same kernel at AP indices.  Dividing
by that kernel gives four squares in a nonconstant AP.  Thus the number of
missing odd primes in any hypothetical sequence of counterexamples with
`k -> infinity` must itself tend to infinity.  This qualitative result is
not an assertion of a uniform bound independent of `b`.

### A short additional mod-8 restriction

For `d` odd and at least four odd terms (`k>=8` is sufficient), four
consecutive odd terms form an index step-2 AP and represent all four odd
residues modulo 8.  Every odd square is 1 modulo 8.  If at most two odd
primes `q,r` occurred in their odd terms' squareclasses, those classes would
lie in a group of size at most four mapping onto the four units mod 8; the
map must be an isomorphism.  Hence the four odd terms have all four classes,
whose product is square.  Euler's four-term theorem gives a contradiction.
Thus, **without assuming `F` square**, `t>=3` whenever `d` is odd and
`L>=4`.  If `F` is square, these are three odd missing primes, plus 2.

In fact **every** primitive square product at `k>=8`, whether `d` is odd
or even, must have at least four missing primes.  To see the even-step case,
assume at most three odd missing primes and let `p` be the smallest.  If
`p>=7`, the first `p` terms have at least three nonresidues mod `p`, and
each of at most two larger primes divides at most one.  If `p=5`, the
first five terms rule out at most two missing primes; with three, the other
primes are at least 7 and 11, so `k>=12`, where the table already applies.
If `p=3` and `k>=9`, the first nine terms contain three indices in the
unique nonresidue class mod 3, and a prime larger than 3 can divide at most
one of them.  At `k=8` the only remaining triple is `{3,5,7}`.  Modulo 8,
the kernel of its three-dimensional squareclass group is generated by 105.
Every four consecutive terms have product 1 mod 8 and nonsquare product,
so each has class 105.  Comparing consecutive blocks gives equal classes at
indices `i` and `i+4`; indices `0,2,4,6` then have square product,
contradicting Euler.  Fewer than three missing primes are covered by the
same counting (or the length-four theorem).

Moreover, suppose **`d` is odd** and there are at least seven odd terms
(`k>=14` is sufficient).  Even without assuming `F` square, `t>=4`.
Indeed, if the odd terms' squareclasses used at most three odd primes, the
first four terms would represent every odd unit modulo 8; hence the mod-8
map from their generated squareclass group would be surjective, with a
kernel of dimension at most one.  Every four consecutive odd terms have
product 1 mod 8; the squareclass of each such block product must equal the
unique nonzero kernel class, because Euler forbids the zero class.  Comparing successive
blocks gives `class(U_i)=class(U_{i+4})`, `i=0,1,2`.  Thus the four terms
`U_0,U_2,U_4,U_6` have square product, another Euler contradiction.  The
surjectivity justification here uses the hypothesis that `d` is odd.

Consequently **for every primitive square product at `k>=14`, at least five
primes below `k` fail to divide `d`**: the odd-step case follows from the
preceding paragraph, and the even-step case follows from the sieve above,
with the `k=14` edge case as follows.  If at most four odd primes are missing and their smallest is
5, only 7 and 13 below 14 are eligible nonresidues mod 5; in the first ten
terms there are four nonresidues, but these primes can cover at most two
and one respectively.  The other possible smallest primes 3, 7, and >=11
are excluded by the same calculations used for `b=4` (at `N=12`, 14, and
`p`, respectively).  The case of no missing prime is immediate from
Fermat.

## Factor grouping: eight terms produce four square AP terms

Put `V_i=x+iD` for positive `x,D`.  The following **four pair products**
are an AP:

\[
\begin{array}{ll}
 P_0=V_0V_9=x^2+9xD, & P_1=V_3V_{10}=P_0+(4xD+30D^2),\\
 P_2=V_5V_{12}=P_0+2(4xD+30D^2), &
 P_3=V_6V_{15}=P_0+3(4xD+30D^2).
\end{array}                                                    \tag{4}
\]

Their common difference is positive.  Thus **the product of the eight
original terms at indices**

\[
 \{0,3,5,6,9,10,12,15\}                                      \tag{5}
\]

is never a square.  If it were, Euler's four-factor-to-four-squares map
would explicitly construct four nonconstant integer squares in AP.  The
same holds after every translation and positive dilation of the indices.
Among groupings into four disjoint pairs whose products are an AP as
polynomials in `x,D`, with a positive common difference for **all** positive
`x,D`, exact enumeration shows that index span 15 is the minimum and (4) is
the unique grouping on `[0,15]`.  Indeed the pair sums and pair products
must separately form APs, so this is a short finite search.  This minimality
claim is not about groupings valid only at special values of `x,D`.

This is not merely the ordinary obstruction for four AP indices: the set
(5) is not itself a four-term AP, and its complement in `[0,15]` contains
no four-term AP.  In a square product of length at least 16, the product of
the complementary terms has **the same nonzero squareclass** as (5); it is
not automatically square.  If the complement happens to be square, that
extra hypothesis gives a contradiction.

`Submission/Erdos672Grouping.lean` kernel-checks (4), the resulting
non-square product, the explicit map to four integer squares, all shifts
and dilations, and the square-complement criterion.  It also proves a
separate arbitrary-length criterion in the actual `Erdos672With` finset
format: if **four index-AP terms are each coprime to the product of all
other terms**, the whole product is not an even power.  It does not require
the remaining terms to be pairwise coprime.  For example the progression
`1,106,211,316,421,526,631,736` has four isolated terms at indices
`0,2,4,6`, whereas `gcd(106,316)=2`.  This instance is also checked in Lean;
its step 105 is not divisible by the 7-primorial 210.

For a primitive AP the isolation hypothesis has a useful **exact arithmetic
characterization**.  At an index `i<k`, the following are equivalent:

* `T_i` is isolated from all the other terms;
* `gcd(T_i, i! (k-1-i)!) = 1`;
* every prime divisor `p` of `T_i` satisfies `p > max(i,k-1-i)`.

Indeed, `gcd(T_i,d)=1`, so `gcd(T_i,T_j)=gcd(T_i,|i-j|)` for `j!=i`,
and the product of those positive index distances is
`i!(k-1-i)!`.  Equivalently, another index congruent to `i` mod `p` exists
exactly when `p<=i` or `p<=k-1-i`.  This elementary equivalence is a
pen-and-paper corollary; the Lean theorem takes the equivalent isolation
hypothesis directly.

This also yields a step-only, arbitrary-length criterion requiring no
factorization of the individual terms: if

\[
 \sum_{\substack{p<k\ \mathrm{prime}\\p\nmid d}}
   \left\lceil\frac{k}{p}\right\rceil
   <\left\lfloor\frac{k}{4}\right\rfloor,                       \tag{6}
\]

then no primitive positive length-`k` AP with step `d` has an even-power
product.  For if a term is not isolated, a prime `p<k` not dividing `d`
divides it and another term.  Since the step is invertible modulo `p`, at
most `ceil(k/p)` indices contain that prime.  Thus the left side of (6)
bounds the number of non-isolated positions.  Among the `floor(k/4)`
disjoint consecutive blocks of four, one is entirely isolated, and the Lean
four-isolated theorem applies.  More generally, the right side can be
replaced by `tau_4(k)`, the minimum size of a set of indices meeting every
four-term index AP: fewer than `tau_4(k)` non-isolated positions leave a
four-term AP of isolated ones.  The finitely verified `beta_b` bounds above
are examples of lower bounds on `tau_4`.  These counting deductions are
mathematical, not separate formalized Lean theorems.

For example, at `k=100`, let `d` be **any** multiple of the product of
primes at most 50.  At most the ten primes from 53 through 97 can fail to
divide `d`; each contributes at most 2, so the left side of (6) is at most
20, strictly less than 25.  Hence every primitive `n` is excluded for every
even exponent.  This covers steps such as the product of primes at most 50,
which are not multiples of the product of *all* primes below 100.

### Two squareclasses and an affine plane of four squareclasses

Call a squareclass a class in `Q_{>0}^*/Q_{>0}^{*2}`.  If a positive AP
is contained in **two** fixed classes and has seven terms, its class
sequence is binary.  If a four-term AP has an even number of either class,
its product is square and Euler forbids it.  Thus every consecutive
four-block has odd parity, and comparing adjacent blocks gives
`class(V_i)=class(V_{i+4})` for `i=0,1,2`.  The product at indices
`0,2,4,6` is then square, a contradiction.  This theorem, with explicit
squareclass coefficients, is kernel-checked as
`two_squareclasses_cannot_seven`.

More generally, if all classes lie in a single **affine two-dimensional
F_2-plane**, there cannot be 26 positive AP terms.  This uses (5) as well as
the four-AP obstruction.  The exact finite search represents the plane by
colours `0,1,2,3` with XOR as addition.  It fixes the first colour to 0,
which does not change the sum on any even-cardinality pattern.  When adding
position `i`, it forbids exactly the colours that would make a newly
completed four-AP or translated/dilated (5) have XOR zero.  Every forbidden
pattern is checked when its last index is added, so the recursion is
exhaustive.  The checker visits 286,054 nodes, has 96 normalized survivors
at length 25, and none at length 26.  The displayed length-25 witness
`0001021222011303202333023` is checked separately.  Thus a zero-sum pattern
is forced; either case gives four nonconstant squares in AP by the
already-proved Euler/Fermat map.  This finite 26-term claim is verified by
the Python certificate, **not** claimed as a Lean theorem.

## Required tests and the remaining global gap

1. The actual nonprimitive AP `120,240,360,480,600` has product
   `1728000^2`, gcd 120, and kernels `[30,15,10,30,6]`.  Neither of its two
   four-term AP subproducts is square, and there are no four equally
   squareclassed terms.  The primitive normalization `1,2,3,4,5` has
   nonsquare product 120: for odd `k`, removing the gcd changes the square
   class.  The identity and this normalization are kernel-checked in Lean.
   Hence an **unqualified** implication from an entire square product to a
   four-term square subproduct or to four original squares is false.
2. The full primitive local-unit boundary model at `k=6` from
   `Erdos672LocalModels.md` has fixed kernels `[30,1,2,3,1,5]`, square
   total kernel product, and no proper square-product AP of length >=4.
   The analogous `k=7` boundary kernels are `[5,1,2,3,1,5,6]`; they also
   have square total and no such proper AP.  Each has actual primitive
   nonzero solutions over every `Q_p` and a positive real solution, as in
   the cited construction; neither is claimed to be a global positive
   solution.  Their lengths are below our odd-term sieve thresholds.
3. At `k=35` the fixed-kernel boundary model and the finite-support
   valuation model in `Erdos672LocalModels.md` pass **every** four-index AP
   and every shifted/dilated eight-index test above.  The former has all
   coupled local unit equations soluble at every place, but its only proper
   square-product AP of length >=4 is the five-index set
   `10,15,20,25,30`; its forced gcd 5 destroys the square after
   normalization.  The latter model is not a global AP and its displayed
   actual progression has `v_37(F)=1`.  The checker reconfirms the relevant
   four- and eight-index claims.  Thus neither our new grouping nor the
   local covering criteria forces the desired global reduction.

In short, the proof gives substantial necessary conditions and new
four-square-producing subsets, but does **not** force their hypotheses from
an arbitrary square product.  In particular, primitive progressions with
many small primes missing from the step remain outside the numerical sieve
criteria.  An actual global simultaneous-squareclass obstruction, or a
counterexample, is still needed.  The even-exponent results do not address
odd exponents.

## Verification and scope

* `lake env lean Submission/Erdos672Grouping.lean` checks all theorems
  listed above.  `#print axioms` reports only `propext`, `Classical.choice`,
  and `Quot.sound`; no `sorryAx`, conjecture, or specification placeholder.
* `python3 Submission/Erdos672SquareclassesCheck.py` checks the finite
  sieve, hitting, colouring, grouping-minimality, and adversarial-model
  certificates.  The prime-count sieve theorem and its tables are
  mathematical/computer proofs, **not Lean formalizations**.  As a secondary
  independent check, a Z3 encoding of the colouring constraints was
  satisfiable at 25 positions and unsatisfiable at 26; Z3 is not needed by
  the standard-library certificate.
* An independent sample tested the active-prime and odd-step mod-8 bounds on
  67,672 actual primitive APs, and the isolation equivalence on 232,050
  positions.  These samples are diagnostics, not proofs.
* `Submission/Spec.lean` has not been modified.
