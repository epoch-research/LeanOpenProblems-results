# Erdős 672: collision splits, step restrictions, and a new length-110 family

This is **not** a proof or disproof of the unrestricted conjecture.  No
counterexample was found, and `Spec.lean` was not edited.  No claim of novelty
relative to the literature is made.  This note uses actual integer square
roots and coprimality, not a hypothetical inference from valuation models.
All square exclusions below also exclude every positive even exponent.

Put

\[
 T_i=n+id=a_i x_i^2\quad(0\le i<k),\qquad
 K=k-1,\quad n,d>0,\quad(n,d)=1,
\]

with `a_i` positive and squarefree.  Let `H` be the number of distinct
`a_i`, and let

\[
 P=\#\{(i,j):0\le i<j\le K,\ a_i=a_j\}.
\]

Here `P` counts **all** pairs, not only disjoint ones.  A value of
multiplicity `m` contributes `m-1` to `k-H` and `binom(m,2)` to `P`, so

\[
 P\ge k-H.                                                      \tag{1}
\]

Set

\[
 g=\gcd(d,4),\qquad D=d/g,\qquad t=\omega(D),
\]

where `omega` counts distinct prime factors and `omega(1)=0`.  The removal
of `g` handles the common factor of 2 in a difference and a sum of odd roots;
using `D=d` unconditionally would be wrong.

## Main results

1. **All-length rigidity, actual APs.** If `K>=4`, `D` is a prime power,
   and `D>K`, then `P<=4`, without assuming the product is a square.  This
   applies to *both* odd and even `d`.  The odd-`d` case is Lean-proved as
   `Erdos672CollisionSplits.odd_prime_power_collisionPairs_card_le_four`;
   the even-`d` extension is proved mathematically below, not in Lean.

2. If `k>=27`, `D` is 1 or a prime power, and `F_k` is a square, then

   \[
   D\le K,\quad d\le4K,\quad n<4K^4.                            \tag{2}
   \]

   Thus this entire unbounded-step family has an **effective finite search
   for each length**, with explicit polynomial bounds.  The last inequality
   uses the Lean-proved strict height bound `4n<K^2 d^2`.
   To see the collision input, the exact Lean-checked incidence comparison
   in the new file gives `P>=5` for `27<=k<=200`.  For every `k>=49`, the
   all-length `r=3` comparison in Section 3 of `Erdos672Audit.md` gives
   `H<=k-5` and hence `P>=5`.  The latter includes a separately verified
   analytic tail; it is not a finite extrapolation.  For `D=1`, (2) is
   immediate.  The even-step portion of (2) is a mathematical consequence,
   not a Lean declaration.

3. **First untreated square length, at most four reduced prime factors.**
   For `k=110`, no square product exists when `omega(D)<=4`.  This includes
   every odd prime power, twice or four times an odd prime power, every power
   of 2, and `d=1,2,4`, with no upper bound on the original `d` or `n`.
   For prime-power `D>109`, item 1 gives `P<=4`, while the Lean-proved
   `H<=94` gives `P>=16`; for smaller `D` an exact finite certificate covers
   all 108 steps.  A sharper sparse-split count reduces `omega(D)=2,3,4`
   to explicit finite lists, which are then exhaustively checked below.
   The infinite large-step **odd prime-power** subfamily is entirely
   Lean-proved by `length_110_no_square_for_large_odd_prime_power` and its
   even-power counterpart.  The full `omega(D)<=4` statement is a
   mathematical proof with exact Python/C++ certificates, not a Lean theorem.

4. **All steps, including differences with many prime factors.** For an
   arbitrary odd or even step, if `D>K^4` then

   \[
   P\le 2^{\omega(D)-1}\qquad(D>1).                            \tag{3}
   \]

   Consequently a hypothetical square product of length `k>=99` with
   `omega(D)<=4` has `D<=K^4`, `d<=4K^4`, and `n<4K^10`.  Indeed the
   all-k audit table gives `P>=9` for `k>=99`, while the right side of (3)
   is at most 8.  Similarly, `omega(D)<=3` gives `D<=K^4` for `k>=49`, and
   `omega(D)<=2` gives it for `k>=26`.  These are **effective**, uniform in
   `n,d`, fixed-length reductions, not Faltings finiteness claims.

5. A further global incidence argument below strengthens `P>=16` to
   **`P>=18` at length 110**, for all square-product witnesses.  Combined
   with (3), this gives

   \[
   \omega(D)=5\quad\Longrightarrow\quad
   D\le109^4=141158161,\quad d\le564632644,\quad
   n<4\cdot109^{10}.                                               \tag{3a}
   \]

   Hence any hypothetical square product has `omega(D)>=5`, and if
   `D>141158161` it has **at least six** distinct reduced-step prime
   factors.  The `P>=18` proof and (3a) are mathematical, not Lean claims.

The all-length odd-prime-power collision bound and the numeric incidence
comparison further give a kernel-checked exclusion of square/even products
for `27<=k<=200`, **every** odd prime-power step `d>K`, and every positive
primitive `n`.  The more general Lean theorem
`no_square_odd_prime_power_of_incidence` works for any length where its
explicit incidence-budget hypothesis holds.

## The divisor-split identity

If `a_i=a_j=a`, put `h=j-i` and `x=x_i<y=x_j`.  The new Lean theorem
`repeated_core_divided_gap` proves the key division, rather than merely
using `a<=h`:

\[
 a\mid h,\qquad b=h/a\in\mathbb Z_{>0},\qquad y^2-x^2=b d.    \tag{4}
\]

The first divisibility follows because `a` divides both terms and is
coprime to `d`.  Every root `x_i` is coprime to `d`; this is also
kernel-checked as `squarePart_coprime_of_step`.

Define two positive integer factors as follows:

\[
 (L,M)=\begin{cases}(y-x,y+x),&d\text{ odd},\\
                    ((y-x)/2,(y+x)/2),&d\text{ even}.
                    \end{cases}
\]

For even `d`, all terms, cores, and roots are odd.  In either case
`D | LM`.  In the even case, this follows from `4LM=bd`; when `g=2`,
`D` is odd, so the extra factor 2 can be canceled.  No prime dividing `D`
divides both `L` and `M`: in the odd case such a prime would divide `2x`,
and in the even case it would divide `M-L=x`; both contradict
`(x,D)=1`.

Every full prime-power divisor of `D` is therefore assigned to exactly one
of `L,M`.  Write these coprime allocated parts as `u,v`, so
`uv=D`, and write `L=u r`, `M=v s`.  Normalize the unordered split by
`U=min(u,v), V=max(u,v)`, and rename `r,s` to be the multipliers of `U,V`.
Even if this swaps the difference and the sum, the next formulas are
symmetric.  There are `2^(t-1)` unordered coprime splits when `D>1`.
For this collision,

\[
 h=z a r s,\qquad N+c(i+j)UV=a\bigl(U^2r^2+V^2s^2\bigr),   \tag{5}
\]

with

\[
 (N,c,z)=\begin{cases}
 (4n,2,1),&d\text{ odd},\\
 (n,g/2,4/g),&d\text{ even}.
 \end{cases}
\]

In the even case `z=2` if `g=2` and `z=1` if `g=4`.  The second equation
is the exact difference-of-squares / sum-of-squares identity; it can also
be viewed as a restricted integral conic.  The two equations and
`1<=c<=2`, `z>=1`, `h<=K` imply

\[
 1\le a r^2\le K^2,\quad 1\le a s^2\le K^2,\quad
 r,s\le K.                                                       \tag{6}
\]

`actual_collision_scaled_split` kernel-checks the scaled algebra behind
(5), for specified integral factor witnesses.  In particular, no rational
point is converted into an integer one without the needed divisibility.

## Proof of the all-length prime-power rigidity

Assume `K>=4`, `D>K`, and `D` is a prime power.  Its only unordered
coprime split is `(1,D)`.  In (5), `r<=K<D<=D s`, so the factor `D s` is
necessarily the *larger* factor `M`.  Consequently `D | x_i+x_j` for
every collision (indeed `2D | x_i+x_j` in the even-step case).

A core cannot occur at three indices.  If its unit roots are `x,y,z`, then
`D` divides all three of `x+y,x+z,y+z`; subtracting gives `D | 2x`, so
`D|2`, contrary to `D>K>=4`.  This elementary step is Lean-checked as
`three_unit_roots_force_dvd_two`.  Thus distinct collisions have distinct
squarefree coefficients `a`, and therefore distinct positive integers
`A=a s^2`.

For a pair write `S=i+j`, `B=a r^2`.  Equation (5) with split `(1,D)` is

\[
 N+cSD=B+AD^2,\qquad B\le K h\le cK h,\quad h\le S\le2K.     \tag{7}
\]

For two pairs, `B_2<=cK h_2<=cD S_2`; subtract their equations and use
`S_1<=2K` and `c<=2`.  This yields

\[
 (A_1-A_2)D^2\le4KD<4D^2.
\]

The same inequality with the pairs exchanged shows that all the distinct
integer `A` values lie in an interval of width strictly less than 4.  There
are at most four, proving `P<=4`.  The proof does **not** say that a
collision itself is impossible, nor that every pair has coefficient 1.
Lean checks the interval step and finite-set count as
`signature_coefficient_spacing` and `card_le_four_of_spread`.

## The per-split counting lemma and the table

Fix any normalized coprime split `U<=V` of `D` and suppose `V>4K`.
For all collisions using this split, put `B=a r^2`.  Reducing (5) modulo
`V` and canceling the unit `U^2` shows that all `B` have the same residue
modulo `V`.  They lie in `[1,K^2]` by (6).

Moreover, **one value of `B` gives at most one collision pair**.  Equality
`a r^2=a' r'^2` implies `a=a'` and `r=r'` by uniqueness of squarefree
parts.  Comparing the two identities then gives

\[
 V\mid c\bigl((i+j)-(i'+j')\bigr).
\]

The absolute value is `<4K<V`, so the index sums agree.  The identities
then force `a s^2=a' s'^2`, hence `s=s'`; (5) gives equal gaps, and equal
sums and gaps give the same `i,j`.  This uniqueness proof does not assume
that different pairs are disjoint.  The closely related general statement
`same_split_rigidity` is kernel-checked in the new Lean file when
`V>K^2`; the sharper `V>4K`/fixed-`B` counting above is a mathematical
corollary of the same cancellation.

It follows that the number of collisions assigned to the split is at most

\[
 1+\Bigl\lfloor\frac{K^2-1}{V}\Bigr\rfloor.                   \tag{8}
\]

If `D>K^4`, every `V>=sqrt(D)>K^2>=4K`, and (8) is 1.  This proves
(3).  More generally, when `D>16K^2`, every `V>4K`; the special split
`(1,D)` has at most one collision, since `D>K^2`.  If `P>=P0` and
`N_s=2^(t-1)>1`, some other split carries at least

\[
 m=\left\lceil\frac{P_0-1}{N_s-1}\right\rceil                 \tag{9}
\]

pairs.  For `m>=2`, (8) forces

\[
 V\le\left\lfloor\frac{K^2-1}{m-1}\right\rfloor,
 \qquad D=UV\le V^2.                                            \tag{10}
\]

At `k=110`, `K=109`, `P0=16`, and `16K^2=190096`.  For `t=2,3,4`,
(9) gives `m=15,5,3` and (10) gives respectively
`848^2=719104`, `2970^2=8820900`, `5940^2=35283600`; each also exceeds
`16K^2`, so the case `D<=16K^2` is included.  These are genuine
integer bounds, not asymptotic estimates.

## Sharpening prime incidence to 18 collisions at length 110

The square-product hypothesis implies each core prime is `<110`, and the
number of indices whose core is divisible by a prime `p` is at most
`U_p=2 floor(ceil(110/p)/2)`.  The exact sum for `7<p<110` is 78, already
part of the Lean-checked budget `16+78=94`.  Thus at least `110-78=32`
indices have cores supported on `2,3,5,7`.  There are exactly 16 such
squarefree cores, the divisors of 210.  Let their multiplicities be `m_a`.

The gap-divisibility lemma gives `m_210<=1`, since 210 exceeds the index
span.  Moreover, `m_70` and `m_105` cannot both be at least 2.  If they
were, their pair gaps would be 70 and 105 respectively.  Write the earlier
indices as `j<=39` for core 70 and `i<=4` for core 105.  Both corresponding
terms are divisible by 35, and primitivity gives `35 | (j-i)`.  Hence
`j=i` or `j=i+35`, causing the two pairs to share respectively their first
or last endpoint, impossible for different cores.

For every integer `m>=0`, `binom(m,2)>=2m-3`, and for `m<=1` it is at
least `2m-2`.  Applying the extra unit for core 210 and for whichever of
70,105 has multiplicity at most 1 gives

\[
 P\ge\sum_{a|210}\binom{m_a}{2}
   \ge 2\sum_{a|210}m_a-3\cdot16+2\ge18.                    \tag{11}
\]

The small exact checks are reproducible with `python3 Submission/Erdos672Incidence18Check.py`.
This uses actual common term divisibility, not a formal incidence model.
With five reduced-step prime factors, (3) would give `P<=16` if `D>K^4`;
therefore (3a) follows.  The finite programs below use only `P>=16`, so
this improvement is independent of their correctness.

## Sparse split count at length 110

For fixed split `U<=V` write `B=a r^2` and `S=i+j`.  From `h=zars<=K`
we have `ar<=K`, so `B` belongs to

\[
 \mathcal B=\{ar^2:a\text{ squarefree},\ ar\le109\},
 \qquad |\mathcal B|=395,\quad \max\mathcal B=11881.       \tag{12}
\]

Furthermore `(B,V)=1`: `(a,D)=1`, and a prime dividing both `r` and `V`
would divide both normalized root factors.  The norm identity puts all the
`B` values on a fixed split in one unit residue class modulo `V`.  Let
`m(V)` be the largest population of a unit residue class modulo `V` in
`mathcal B`.  The same `B` determines `a,r`.  Comparing two identities
with that same `B` gives `V | c(S-S')`.  Put `W=V/gcd(V,c)`.  Since
`1<=S<=2K-1`, there are at most `1+floor((2K-2)/W)` possible sums.  Given
`B,S`, the norm identity determines `a s^2`, hence `s`, then (5) gives the
gap and therefore the pair.  **For any `V`**, the number of collisions on
the split is at most

\[
 m(V)\left(1+\left\lfloor{216\over V/\gcd(V,c)}\right\rfloor\right).
                                                                    \tag{13}
\]

For `V>11881`, `m(V)<=1` and `V/gcd(V,c)>216`, so (13) is at most 1.
The following exact integer scans are implemented in
`Erdos672SparseSplitCheck.py` and `Erdos672FourSplitCheck.py`.

* **Two prime factors.** If `D>11881`, the special split `(1,D)` contributes
  at most 1, so the other split needs at least 15 pairs.  It has a larger
  factor `V>109`, itself a prime power.  Scanning every prime power
  `110<=V<=11881` and both `c=1,2` gives exactly one possible score >=15:
  `(V,c,m,number of sums,score)=(128,2,6,4,24)`.  Since `D` is even,
  `g=4`; the complementary factor must be one of
  `97,101,103,107,109,113,121,125,127`.  Direct complete collision
  generation for the resulting nine steps `d=512U` gives at most two
  pairs in each.  Thus `D<=11881` for any square witness with two prime
  factors.  The remaining 10,715 steps are checked below.

* **Three prime factors.** If `D>11881`, the special split contributes at
  most 1 and one of the other three splits must contribute at least 5.  Its
  larger factor has at most two prime divisors.  The exact scan of (13)
  gives `V<=671` and hence `D<=450241`.  For every three-prime `D` in this
  range, sum (13) over all four splits, using `c=2` for `g=1,4` and `c=1`
  for `g=2`.  Only 1,780, 1,780, and 4,988 steps respectively can reach 16;
  their largest possible `D` values are 45,365, 45,365, and 83,978.  It
  therefore suffices to check the **larger**, easier-to-enumerate set of
  all 57,569 steps with `omega(D)=3` and `D<=83978`.

* **Four prime factors.** If `D>11881`, the special split contributes at
  most 1 and one of the seven other splits must contribute at least 3.
  Its larger factor `V` has at most three prime factors.  Exactly 1,033
  integers `110<=V<=11881` can have score >=3, the maximum being 5,673.
  Enumerate every `2<=U<=V` coprime to `V` with
  `omega(U)+omega(V)=4`, together with all four-prime `D<=11881`; this
  yields 201,792 candidate values of `D`.  Summing the eight bounds (13)
  leaves exactly 29,147 steps, with `D<=619333`, after enforcing the
  correct `g` and `c`.  Their complete step list is written by
  `Erdos672FourSplitCheck.py` for the finite collision checker.  The
  construction enumerates all possible `D`, not merely all `D` below an
  empirically guessed cutoff.

## The finite certificate at length 110

Run

```
python3 Submission/Erdos672CollisionSplitsCheck.py
```

For `D=1` or a prime power, rigidity reduces to `D<=109`, hence
`d<=436`.  There are exactly 108 eligible positive steps: 34 with
`g=1`, 34 with `g=2`, and 40 with `g=4`.  The program generates every
possible collision and therefore every possible square-product candidate:

* choose `1<=h<=109`, a **squarefree divisor** `a|h`, and factor
  `(h/a)d=L M` with `0<L<M` and `L≡M (mod 2)`;
* put `x=(M-L)/2`, choose `0<=i<=109-h`, set `n=a x^2-i d`, and keep
  `n>0`, `(n,d)=1`.

Conversely every equal-core pair has exactly such an entry by (4), so
counting entries for a given `(n,d)` gives its **exact** `P`.  The script
finds 1,665,166 pair entries and 1,434,795 distinct `(d,n)` candidates;
only 1,424 have `P>=16`.  For every one it finds a prime `<110` at which
`v_p(F_110)` is odd.  The first witnesses are all at most 29; their counts
are `{2:351, 3:438, 5:232, 7:178, 11:203, 13:8, 17:9, 19:4, 29:1}`.
Thus there are zero survivors.  Each of the 1,424 pair counts is
independently recomputed by direct factorization of all 110 terms; the
factor-pair generator is also compared with direct squarefree-core counts
on 44,910 smaller primitive progressions.  The previous separate audit's
`d<=500` prime-parity sieve independently covers these 108 finite steps.
The finite calculation is exact Python arithmetic, **not** a Lean proof.

## Exhaustive finite two-, three-, and four-prime certificates

Build and run, with a suitable thread count (the four-prime run sieves
integers through `109*2477332` and uses about 1.1 GB for its shared sieve):

```
python3 Submission/Erdos672SparseSplitCheck.py
python3 Submission/Erdos672FourSplitCheck.py /tmp/e672_four_steps.txt
python3 Submission/Erdos672FourSplitAudit.py /tmp/e672_four_steps.txt
c++ -O3 -std=c++17 -pthread Submission/Erdos672CollisionFiniteCheck.cpp -o /tmp/e672finite
/tmp/e672finite 24
/tmp/e672finite --three 24
/tmp/e672finite --four /tmp/e672_four_steps.txt 24
python3 Submission/Erdos672TwoPrimeVerify.py /tmp/e672finite 24
python3 Submission/Erdos672ThreePrimeVerify.py /tmp/e672finite 24
python3 Submission/Erdos672FourPrimeVerify.py /tmp/e672finite 24 /tmp/e672_four_steps.txt
```

For any one `d`, the C++ checker enumerates every `b=h/a`, every factor
pair `(y-x)(y+x)=bd`, every squarefree `a` with `ab<=109`, and every index
`0<=i<=109-ab`; it sets `n=a x^2-i d`.  It retains precisely the positive
primitive values: equivalently `(a,d)=(x,d)=1`.  Each generated entry is
one actual equal-core pair, and conversely every such pair occurs exactly
once.  All root-term arithmetic is bounded strictly below `2^63`, and the
sieve indices fit in signed 32-bit integers; the code checks these bounds.
No floating point, unproved prime testing, or unsound extrapolation occurs.

| `omega(D)` | finite steps | collision entries | distinct `(d,n)` | `P>=16` | survivors of prime parity |
|---:|---:|---:|---:|---:|---:|
| 2 | 10,715 | 360,260,851 | 358,553,301 | 1,870 | 0 |
| 3 | 57,569 | 3,461,452,671 | 3,443,865,259 | 2,338 | 0 |
| 4 | 29,147 | 2,964,606,768 | 2,920,420,237 | 1,561 | 0 |

For every candidate with `P>=16`, a prime `<110` has odd valuation in the
full product.  The verifier scripts independently factor **all 110 terms
of each of the 5,769 candidates**, recompute the full collision counts,
and independently recheck the odd valuation.  Complete event maps also
agree with the independently structured Python generator for 47, 23, and
17 selected steps (including the maximum four-prime step 2,477,332); 522
additional direct full-AP squarefree-core counts were checked.  In total
3,508,113 individual collision entries were compared across these complete
maps.  An independent reverse-order enumeration reconstructs all 201,792 possible
four-prime `D` values and confirms the entire 29,147-step list.  These are
exact, reproducible computer certificates, not Lean proofs.

## Local-model audit and the remaining barrier

The new global inference explicitly uses **one actual primitive `(n,d)`
and integer roots simultaneously**.  It does not apply to formal kernel
rows, independent local starts, or real square roots of a fixed coefficient
system.

* The actual progression `n=1225,d=79,k=26` has two distinct collisions,
  `(0,9)` with core 1 and `(23,25)` with core 2, even though `D=79>K=25`.
  This shows why the correct bound is `P<=4`, not `P<=1`.  It is not a
  counterexample: `T_1=8*163` and 163 divides no other term.
* The audited actual AP `44+5i` has three square terms at indices
  `1,25,49`, but `D=5<=109`, so it does not satisfy the large-step
  hypothesis.  The audited `n=212274,d=1,k=5` local product model also has
  small `D` and has an exponent-one 7, so is not a square product.
* The actual primitive AP `289+2520i` begins with the three squares
  `17^2,53^2,73^2`.  Here `k=5`, `D=630>4^4`, and its three collision
  pairs use the distinct coprime splits `(10,63),(14,45),(18,35)`.  Thus
  a blanket ban on triples or on multiple collisions for **composite** `D`
  is false; the split count allows them.
* The `k=110` valuation tuple with 31 disjoint formal pairs in
  `Erdos672PairGrouping.md` is not an actual square-product AP and fails
  fixed-unit solubility at 3.  Its formal small-prime labels are not the
  actual squarefree cores required above.  The all-place boundary tuple in
  `Erdos672Audit.md` has separately chosen local points and real roots, not
  one positive primitive integer progression; it was also excluded as a
  positive rational system by the newer eight-index grouping.  Neither is
  contradicted or silently assumed to glue.

What remains is still global: for `k=110`, steps with `omega(D)=5` remain
within the large finite bound (3a), and steps with `omega(D)>=6` are
unbounded.  The split bound alone allows at least 32 pair signatures for
six prime factors, versus the proved lower bound of 18; it supplies no
contradiction.  The five-prime finite range has not been exhaustively
checked.  For arbitrary `k`, even `D` prime power leaves finitely many
steps and starts **per length**, but (2) does not give a uniform upper bound
on `k` or show the finite sets empty.  The large-genus curves, prime
incidence, the two 8-index grouping obstructions, and these split counts
have not supplied that missing global rational/integer step.

## Verification and scope

* `lake env lean Submission/Erdos672CollisionSplits.lean` succeeds.  All
  displayed `#print axioms` use only `propext`, `Classical.choice`, and
  `Quot.sound` (some use fewer); none uses `sorryAx`.  In particular the
  all-k odd-prime-power `P<=4`, the 27--200 even-power exclusion for such
  large steps, the gap division, and `P>=16` at 110 are kernel-checked.
* The even-step divisor splitting, improved incidence, sparse split
  calculations, and finite Python/C++ certificates are explicitly
  mathematical/computer results, not additional Lean claims.  The finite comparison and all-k tail used from the audit
  were rerun separately.
* `Submission/Spec.lean` retains SHA-256
  `3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
