# Erdős 672: fifth and seventh powers at lengths 35--37

## Result and status

This is a **computer-assisted mathematical proof**, using the published
Darmon--Merel theorem on three powers in arithmetic progression and the
explicit finite certificates described below.  It is not a Lean proof and
it does **not** resolve the unrestricted conjecture.  No counterexample is
constructed and `Submission/Spec.lean` is not modified.  No claim is made
about prior novelty in the literature.

> **Theorem.** Let `k` be 35, 36, or 37.  For all positive integers `n,d`
> with `gcd(n,d)=1`, the product
> \[
> F_k(n,d)=\prod_{i=0}^{k-1}(n+id)
> \]
> is neither a fifth power nor a seventh power.

In particular, it is not an `L`th power if `5|L` or `7|L`.  There is **no
restriction on `d`**: in particular, primes splitting in the relevant
cyclotomic field are allowed with arbitrary multiplicity.  The proof avoids
the large-height and two-anchor hypotheses in the previous notes.  It still
does not settle prime exponents at least 11 at these lengths, and it says
nothing by itself about products of other lengths.

The proof has two parts.  First, the small-prime seventh/fifth-free cores are
reduced by two simultaneous finite-field character conditions to just the
zero vector and `k` explicit *boundary-distance* profiles.  Second, a
length-dependent, anchor-dependent pair grouping rules out every one of these
profiles globally by Darmon--Merel.  The field conditions are only **necessary
conditions**; the argument does not assume independently chosen local points
glue to a global point.

## 1. Exhaustive small-prime valuation rows

Fix `ell` in `{5,7}` and `k` in `{35,36,37}`, and suppose for contradiction
that `F_k=q^ell`.  Write uniquely

\[
 T_i=n+id=a_i x_i^\ell,\qquad
 a_i=\prod_p p^{r_{p,i}},\qquad 0\le r_{p,i}<\ell.
\]

If `p|d`, then `p` divides none of the `T_i`.  If `p>=k`, it divides at
most one `T_i`; the full-product condition makes its exponent there
multiple of `ell`.  Thus every `a_i` is supported on the same 11 primes

\[
 (2,3,5,7,11,13,17,19,23,29,31).                              \tag{1}
\]

For `p` in this list and `0<=j<k`, define the row `R(p,j)` over
`Z/ell Z` by

\[
 R(p,j)_i=v_p(|i-j|)\ (i\ne j),\qquad
 R(p,j)_j=-\sum_{i\ne j}v_p(|i-j|).                            \tag{2}
\]

The zero row is also allowed.  **Every actual p-row is one of these
rows.**  This assertion is checked exhaustively as follows; it is crucial
not to assume it merely from maximality.

If `p` does not divide `d`, put `z=-n/d in Z_p`.  Let `H` be minimal with
`p^H>k-1`.  If `z mod p^H` is an index `j`, then the valuation at `j` is
strictly larger than at every other index, and the row is (2); the entry at
`j` is forced by `sum_i r_{p,i}=0 mod ell`.  Otherwise every valuation is
already determined by the representative `z` in `k,...,p^H-1`.  Enumerate
these *shallow* residues, keep precisely those with valuation sum divisible
by `ell`, and compare their rows to the zero row and the rows (2).  All
kept rows agree with (2), as verified independently by the C++ program and
the Python program.  The numbers of retained shallow residues, by prime,
are

| `k` | `ell=5` | `ell=7` |
|---:|:---|:---|
| 35 | `2:5, 3:6, 7:14` | `2:5` |
| 36 | `2:8, 5:9, 7:12` | `2:8` |
| 37 | `2:8, 3:2, 5:18, 7:10` | `2:8` |

All omitted primes have zero retained shallow residues.  For example, for
`k=35, ell=7` the five are `z mod 64 = 40,42,49,56,58`, with respective
strict maxima `8,10,17,24,26`.  For `k=35, ell=5`, the shallow 7-rows have
five tied maxima; they nevertheless equal the corresponding row (2) modulo
5.  **The proof does not falsely assume uniqueness of such maxima.**

After removing duplicates, the numbers of possible rows, in the prime order
(1), are

| `k,ell` | numbers of possible rows |
|:---|:---|
| `35,5` | `36,34,36,8,36,36,36,33,25,13,9` |
| `36,5` | `37,37,34,13,37,37,37,35,27,15,11` |
| `37,5` | `37,36,32,18,38,38,38,37,29,17,13` |
| `35,7` | `36,34,26,36,36,36,36,33,25,13,9` |
| `36,7` | `37,37,29,37,37,37,37,35,27,15,11` |
| `37,7` | `37,38,32,38,38,38,38,37,29,17,13` |

## 2. Two finite-field constraints

For a prime `Q>k-1` with `Q=1 mod ell`, put

\[
 \chi_Q(u)=u^{(Q-1)/\ell}\in\mu_\ell(\mathbf F_Q),\qquad u\ne0.
\]

If `Q` does not divide `d`, set `t=n/d mod Q` and `c=chi_Q(d)`.
For every index with `t+i!=0`, the core equations force

\[
 \prod_{p<k}\chi_Q(p)^{r_{p,i}}=c\,\chi_Q(t+i).             \tag{3}
\]

There is at most one zero index, which is omitted from (3).  If `Q|d`,
primitivity gives `Q` not dividing `n`; then all the left sides of (3) are
equal.  We denote that case by `t=infinity`.  The two projective residues
`t` at the two primes are allowed to be completely independent.  These are
therefore necessary conditions even when `Q|d` or one term is 0 mod `Q`;
no unproved assertion of local sufficiency is used.

For `ell=5` use first `Q=41`, then `Q=61`.  Since `chi_41(3)=1`, the
41-condition is independent of the 3-row.  For `ell=7` use first `Q=71`,
then `Q=43`; here `chi_71(5)=chi_71(17)=1`, so the 71-condition is
independent of the 5- and 17-rows.

> **Finite character lemma.**  Subject only to the row choices in Section 1
> and (3) at both indicated primes, the complete exponent-row array is
> either the all-zero array or `R(p,j)` at every `p<k` for one and the same
> `j` in `0,...,k-1`.

This is an exact finite lemma.  Its complete enumeration data are:

| `ell,k` | first-prime matches | extensions at invisible primes | mixed extensions | two-prime survivors |
|:---|---:|---:|---:|---:|
| `5,35` | 54 | `54*34=1836` | 1732 | 36 |
| `5,36` | 57 | `57*37=2109` | 2000 | 37 |
| `5,37` | 54 | `54*36=1944` | 1834 | 38 |
| `7,35` | 50 | `50*26*36=46800` | 46564 | 36 |
| `7,36` | 49 | `49*29*37=52577` | 52332 | 37 |
| `7,37` | 54 | `54*32*38=65664` | 65410 | 38 |

A *mixed extension* here means an array for which **no** index `j` makes
each row either zero or `R(p,j)`.  Every mixed extension fails the second
field condition.  The separate Python certificate also checks every
non-mixed extension and establishes that exactly the `k+1` arrays in the
lemma survive both conditions.  These `k+1` arrays indeed pass: use
`t=infinity` for the zero array, and `t=-j` for the boundary array, omitting
index `j`; the sign of `i-j` is irrelevant because `ell` is odd and
`chi_Q(-1)=1`.

### Why the finite certificate is exhaustive

The two C++ programs for each exponent implement **different**
meet-in-the-middle decompositions of the visible prime rows and independently
list the exact first-prime matches.  They enumerate every projective value
`t` (including infinity), normalize at any nonzero reference index, and
include every row combination.  The primary implementation samples 28
coordinates modulo 5, respectively 22 modulo 7, using exact packed-digit
arithmetic; the independent implementation samples 26, respectively 22,
coordinates in the opposite index order and uses ordinary integer base-5 or
base-7 keys.  For every hash-key match, **all** nonzero coordinates are
rechecked.  Thus hashing only accelerates an exact necessary-condition
sieve; neither hash collisions nor unexamined coordinates can omit a genuine
match.  The independent implementation additionally checks the first-field
matches by direct arithmetic in the appropriate group of roots of unity and
tests the second field by direct modular powers.

The plain-text `Erdos672OddRows{ell}_{k}.txt` files are the match lists
produced by both independent programs.  `Erdos672OddRowsCheck.py` checks
those lists, the shallow classification, every invisible-prime extension,
and the last column of the table, using Python integers and direct modular
powers.  It also checks the grouped identities in Section 3.  The Python
program does not claim to prove that the first-prime match lists are
exhaustive; that is exactly the role of the two C++ enumerators.

Reproduction, running the memory-intensive fifth-power checks sequentially:

```sh
for ell in 5 7; do
  for k in 35 36 37; do
    for v in '' Independent; do
      c++ -O3 -std=c++17 -fopenmp -DTEST_K=$k \
        Submission/Erdos672OddRows${ell}${v}.cpp -o /tmp/e672rows
      OMP_NUM_THREADS=8 /tmp/e672rows --list > /tmp/e672rows.out
      grep '^ROW ' /tmp/e672rows.out | LC_ALL=C sort > /tmp/e672rows.sorted
      LC_ALL=C sort Submission/Erdos672OddRows${ell}_${k}.txt > /tmp/e672rows.expected
      diff -u /tmp/e672rows.expected /tmp/e672rows.sorted
    done
    python3 Submission/Erdos672OddRowsCheck.py "$ell" "$k"
  done
done
```

For `ell=5,k=37`, each C++ run can use roughly 10 GB or more; running the
two implementations simultaneously needs substantially more.  The use of
OpenMP is optional for the mathematical argument.  All calculations are
finite exact integer and finite-field calculations.

## 3. A nonconstant triple of grouped power classes

Here is the global input, independent of the finite enumeration.

**One-anchor class lemma.**  Let `ell` be an odd prime and `k>=22`.  If the
`ell`-free p-row of each term, for every prime `p<k`, is either zero or
`R(p,j)` for one common index `j`, and every prime `p>=k` occurs in the
terms to exponents divisible by `ell`, then no positive primitive AP with
these cores exists.

Indeed, write `T=T_j`.  If at least four indices lie on both sides of `j`,
use relative index pairs

\[
 (-4,1),\qquad(-2,2),\qquad(-1,4).
\]

Their products are all `-4`, and their sums are `-3,0,3`.  Thus the three
positive grouped products `T_{j+a}T_{j+b}` are a strictly increasing AP
with common difference `3Td`.  For any nonzero row (2), their p-valuations
are congruent to the valuations of `|ab|=4`; for zero rows they are all
zero.  The three grouped products therefore lie in a common `ell`th-power
class.

If `j<=3`, then `k-1-j>=18`; use instead

\[
 (9,10),\qquad(6,15),\qquad(5,18).
\]

Their products are all 90 and their sums are `19,21,23`, giving common
difference `2Td` and again a common power class.  If `j>=k-4`, reflect
these pairs to the left; the AP is strictly decreasing and can be reversed.
The three cases cover all `j` for `k>=22`.

Dividing a common positive `ell`th-power class yields three **distinct
positive rational `ell`th powers** in AP.  After clearing denominators this
contradicts the published theorem of **Darmon--Merel** forbidding nontrivial
three-term APs of odd prime powers.  The all-zero profile is included:
every row is allowed to be zero for any chosen `j`.  This proves the
one-anchor class lemma and, combined with Section 2, the theorem in Section 0.

## 4. Exact residual gap

The full unrestricted odd-exponent problem remains open in this work.  In
particular, these six length/exponent cases do not imply the corresponding
statement at length 38, at an arbitrary larger length, or at prime exponents
`ell>=11` even for lengths 35--37.  A perfect-power product of a longer AP
does not make its first 35--37 terms a perfect power.  The separate root
congruence results in `Erdos672OddRoot.md` impose split-prime and height
restrictions in several infinite families, but they also do not control
arbitrary splitting parts or all length/exponent ratios.  No global
counterexample or complete proof for all `k>=35` was found.
