# Erdős 672: cyclotomic lifting and fixed-defect rigidity

`Submission/Spec.lean` has not been changed. **This does not settle the
question for every `k >= 35` and every prime exponent.** No mixed
all-place model at `k >= 35` and no positive integer counterexample have
been found; the known mixed `k=4` model is discussed below.

There are three new results here:

1. A uniform, elementary rigidity theorem for **all** lengths and
   exponents when one split prime satisfies an explicit cyclotomic-norm
   inequality. In particular, this gives a completely explicit huge prime
   exponent for which the desired rigidity holds at all lengths 35--50.
2. For every fixed exponent and every fixed finite set of possible defects,
   all sufficiently long profiles with that defect set are rigid, with
   explicit detecting-prime criteria. This includes shifts by arbitrary
   powers of the defective prime, zero rows, and exponent 2.
3. Exact ramified-place sieves give the desired classification for
   `k=35,36,37` and `ell=19,23,29,31`, in addition to the cases in the
   earlier notes. These are computer-assisted finite statements, not Lean
   proofs.

The large-prime theorem and the fixed-defect theorem do **not** cover
arbitrary `ell` and `k`. The precise residual gap is given at the end.

## 1. Definitions and a balanced integer lift

For a prime `p<k`, write `R_ell(p,j)` for the row in `F_ell` (or in
`Z/ell Z` if `ell` is composite) defined by

\[
 R_\ell(p,j)_i=\begin{cases}v_p(|i-j|)&i\ne j,\\
 -\sum_{h\ne j}v_p(|h-j|)&i=j.\end{cases}
\]

A permitted profile consists of positive `ell`-power-free coefficients
`a_0,...,a_{k-1}`, supported on primes below `k`, with each valuation row
zero or `R_ell(p,j_p)`. The anchor `j_p` may depend on `p`. A **complete
boundary profile at `j`** has row `R_ell(p,j)` for every `p<k`; the
all-zero profile is separate. A *common-anchor* profile permits each row
to be zero or `R_ell(p,j)` for the same `j`.

For a chosen permitted row, use the following integer lift `E_{p,i}`:
it is identically zero for a zero row, and otherwise

\[
 E_{p,i}=v_p(|i-j_p|)\ (i\ne j_p),\qquad
 E_{p,j_p}=-v_p(j_p!(k-1-j_p)!).                       \tag{1}
\]

Put

\[
 c_i=\prod_{p<k}p^{E_{p,i}},\qquad M=(k-1)!.
\]

Then every `c_i` is positive rational, `prod_i c_i=1`, and
`a_i/c_i` is an `ell`th power in `Q`. Moreover, both numerator and
denominator of `c_i` divide `M`: for each prime the magnitude of the
corresponding exponent is at most `v_p(M)`. Consequently

\[
 C_i=M c_i\in\mathbb Z,\qquad 1\le C_i\le M^2.         \tag{2}
\]

## 2. Uniform cyclotomic theorem

> **Theorem A.** Let `k>=4`, `ell>=2`, and let `q` be a prime with
> `ell | q-1`. Put
> \[
> m=(q-1)/\ell,\qquad B_k=2(k-1)((k-1)!)^2.
> \]
> If
> \[
> q>B_k^{\varphi(m)},                                      \tag{3}
> \]
> then any permitted coefficient profile for which the simultaneous
> equations `n+i d=a_i x_i^ell` have a nontrivial `Q_q`-point has either
> the all-zero profile or a complete boundary profile.
>
> This is valid even for composite `ell`. For a prime `ell` it proves the
> desired common-anchor conclusion under the explicit extra hypothesis (3).
> It uses just this **one** local place; the other places and the real
> condition are unnecessary for the necessity statement.

Here nontrivial means `(n,d)` is not `(0,0)`; zero coordinates are allowed
in the proof. The conclusion therefore also applies to the nonboundary
local points in the question.

### Proof

First normalize the local point. Since `q>B_k>=k`, the coefficients are
`q`-units. The valuations of the two terms `n` and `n+d` are multiples of
`ell` (with valuation infinity allowed), and
`min(v_q(n),v_q(d))=min(v_q(n),v_q(n+d))`. Scaling `n,d` by a common
`ell`th power therefore makes them `q`-integral and primitive; the `x_i`
become integral as well. Use the `c_i` from Section 1, absorbing the
rational `ell`th power `a_i/c_i` into `x_i`.

The image of `x -> x^ell` on `F_q^*` is its subgroup `mu_m` of order `m`.
Pick a reduction homomorphism
`Z[zeta_m] -> F_q` sending a primitive `m`th root to a generator of that
subgroup. For each `i`, choose `eta_i in mu_m` if the reduced term is
nonzero, and `eta_i=0` otherwise, so that

\[
 C_i\eta_i\equiv M(n+i d)\pmod{\mathfrak q},
\]

where `mathfrak q` is the kernel. Because `q>k` and `(n,d)` is primitive,
at most one `eta_i` is zero.

For every `i>=2`, the algebraic integer

\[
 H_i=C_i\eta_i-C_0\eta_0-i(C_1\eta_1-C_0\eta_0)
\]

lies in `mathfrak q`. Every complex conjugate has absolute value at most
`2i M^2 <= B_k`, using (2). If `H_i!=0`, its nonzero integer norm is
both divisible by `q` and at most `B_k^phi(m)`, contrary to (3).
Therefore the algebraic numbers

\[
 z_i=c_i\eta_i                                                   \tag{4}
\]

form an **exact** arithmetic progression in `Q(zeta_m)`.

Fix `p<k`. In a nonzero integer-lift row (1), only the center can have
negative `p`-valuation. If its center `b` has `eta_b!=0`, then all other
`z_i` are integral at every prime over `p`. For `k>=4` there are two
consecutive indices other than `b`; their difference and hence the entire
progression is integral, contradicting the negative valuation at `b`.
Thus every nonzero row must be centered at a zero `eta`.

If no `eta_i` is zero, all rows are zero, so `c_i=1`. The `z_i` are then
roots of unity in an arithmetic progression. At any complex embedding,
three points on the unit circle in AP have zero common difference, since
the second difference of squared moduli is `2|d|^2`. Thus the progression
is constant and the profile is zero.

If `eta_j=0`, every nonzero row has center `j`. Therefore the adjacent
`c_{j+1}` or `c_{j-1}` equals 1. Since `z_j=0`, the common difference is
plus or minus a root of unity; taking complex absolute values gives
`c_i=|i-j|` for each `i!=j`. The product identity gives
`c_j=1/(j!(k-1-j)!)`. Thus every row is exactly the complete boundary
row at `j`, including the primes whose row is zero because no distance is
multiple of that prime. This proves the theorem. If `m` is odd, the same
argument also forces `j` to be an endpoint: an internal anchor would need
both `+1` and `-1` in `mu_m`.

### An explicit exponent for every `35<=k<=50`

For the safe-prime case `q=2ell+1`, condition (3) is simply `q>B_k`.
The following are prime:

\[
 \ell_*=2^{424}+150913,\qquad q_*=2\ell_*+1=2^{425}+301827.
\]

A PARI ECPP certificate for `ell_*` is stored in
`Erdos672Safe424.cert`. It verifies with `primecertisvalid`. For `q_*`,
the exact relations `2^(q_*-1)=1 mod q_*`, `gcd(3,q_*)=1`, and
`ell_*^2>q_*` prove primality using the known prime divisor `ell_*` of
`q_*-1` (Pocklington, or the order of 2 modulo every prime divisor).
Moreover

\[
 B_{50}=36260668959074310425328052350846640348099882850938557918080659423937374372120529030141421955105570039844044800000000000000000000
 <2^{424}<q_*.
\]

Thus for this explicit exponent, **every** `35<=k<=50` locally soluble
permitted profile is zero or complete boundary. In fact this is true for
any prime `ell` with `2ell+1` prime and `2ell+1>B_k`. No claim is made
that there are infinitely many such prime pairs.

As a global corollary, if `ell` is odd and `k>=13`, condition (3) rules
out a positive primitive `ell`th-power product, using the published
Darmon--Merel theorem. In the zero profile, three consecutive terms are
odd powers. In a complete boundary profile, one side of the anchor has
length at least 6; dividing the terms at distances 2, 3, 6 by those
distances gives three positive rational `ell`th powers in a nonconstant
AP. This corollary uses that external theorem; Theorem A does not.

For odd exponents, the zero and complete boundary profiles genuinely have
nonboundary points at every finite place and a positive real point. For the
zero profile take `n=1,d=p^N`. For the boundary at `j`, take
`n=-j+a_j epsilon^ell,d=1` and `epsilon=p^N` sufficiently small. At each
other index, `(i-j)/a_i` is an odd `ell`th power and the perturbation is
an `ell`th power by Hensel. Take `n=d=1` at the real place. Thus at
`ell_*`, Theorem A gives the **exact** `k+1` all-place arrays.

The size condition cannot simply be dropped. The known mixed signed model
`k=4, ell=3, a=(9,4,1,6)` has a point at the safe prime `q=7`, but
`7<B_4=216`. Its balanced coefficients are `(1/3,1/2,1,6)`; one reduced
choice gives scaled values `(-2,3,-6,-36)`, whose second difference is
`-14`, zero modulo 7 but not over `Q`.

## 3. Fixed finite sets of defects

> **Theorem B.** Let `ell` and `p` be primes, and let `Q>p` be a prime
> satisfying `Q=1 mod 2ell` and
> `chi_Q(p)=p^((Q-1)/ell) != 1`. Suppose `k>=2Q`. Fix an anchor `b`, and
> suppose the `Q`-row is `R_ell(Q,b)`. At `p` allow either zero or an
> arbitrary centered row, and at every other prime `r != Q` with nontrivial
> `chi_Q(r)` use the complete row `R_ell(r,b)`; rows invisible to `chi_Q`
> may be arbitrary. A primitive `Q`-adic solution of the fixed-coefficient
> equations forces the p-row to equal `R_ell(p,b)`.

This applies to `ell=2` as well as odd prime exponents, and to **all**
shifts, including `p | (j_p-b)`. It strengthens an isolation lemma that
only covered odd `ell` and shifts nonzero modulo `p`.

### Proof

Because `k>=2Q`, the row `R(Q,b)` has entry 1 at some `b+Q` or `b-Q`.
Primitivity then forces `Q` not to divide `d`, and `Q|n+bd`. For each
`i` not congruent to `b mod Q`, the coefficient and term are units and

\[
 \chi_Q(a_i)=\chi_Q(d)\chi_Q(i-b).
\]

Since `chi_Q(-1)=1`, and all other visible rows are complete at `b`,
this says `chi_Q(p)^{w_i}` is constant on the nonbranch indices, where
`w_i` is the difference between the selected p-row and `R(p,b)`. As
`ell` is prime and `chi_Q(p)!=1`, the `w_i` themselves must be constant.

This is impossible unless the p-row equals the baseline. Here is a
uniform combinatorial proof. Let `L=max(b,k-1-b)>=Q`. For the zero row,
indices `b±1` and `b±p` on a longest side give `w=0,-1` and are outside
the Q-branch. For `R(p,j)` with `j!=b`, put `s=v_p(j-b)`.

* If `s=0` and `p>=3`, use `b±p` (giving `w=-1`) and an offset
  `u in {1,...,p-1}` avoiding the residue of `j-b` modulo `p` (giving
  `w=0`). Both offsets are below `Q`. If `p=2`, use offsets 2 and 4,
  giving `w=-1,-2`; both are outside the Q-branch.
* If `s>=1`, an offset 1 gives `w=0`. If `p^(s+1)<=L`, the offset
  `p^(s+1)` gives `w=-1` and is outside the Q-branch. Otherwise, if the
  two rows differ, their zero sums give a nonzero `w_i` at some `i!=b`.
  The ultrametric identity forces `v_p(i-b)=s`, and the inequality
  `|i-b|<=L<p^(s+1)` gives `i-b=p^s u` with `0<|u|<p<Q`.
  Thus this index is also outside the Q-branch and has `w_i!=0`.

In each case the required constancy fails. QED.

As a concrete instance, for every `k>=35`, `ell=3`, take the 2-row
`R(2,2)` and every other row `R(p,0)`. At 7 the boundary row pins `7|n`;
indices 1 and 4 have coefficients 1 and 2. They would require
`chi_7(4)=chi_7(2)`, but these values are 2 and 4. This shift is divisible
by 2 and is not covered by the earlier `p not dividing j-b` hypothesis.

> **Finite-defect corollary.** Fix a prime `ell` and a finite set `S` of
> rational primes. There exists `K(ell,S)` such that for all `k>=K`:
> 
> * any locally soluble profile agreeing with one complete boundary profile
>   outside `S` agrees with it at every prime; and
> * any locally soluble profile supported only on `S` is the all-zero
>   profile.

For each `p in S`, Kummer theory and Chebotarev give a prime
`Q_p>max(S)`, `Q_p=1 mod 2ell`, at which `p` is an `ell`th-power
nonresidue and every other member of `S` is an `ell`th power. Set
`K=2 max_p Q_p`. The first assertion is Theorem B. For the second, the
`Q_p`-row is zero; if `Q_p` did not divide `d`, two terms `Q_p` apart
would both have positive valuations divisible by `ell`, contradicting
that their difference has valuation 1. Hence `Q_p|d`, so all coefficient
characters at `Q_p` are equal. The chosen `p`-row cannot be nonzero:
indices at distances 1 and `p` from its center have distinct characters.

For the Kummer independence, work over `Q(zeta_ell)` for odd `ell`:
each rational prime other than `ell` has ramification index 1, while
`ell` has ramification index `ell-1`, so their classes are independent
modulo `ell`th powers. For `ell=2`, use `Q(i)`; odd primes are detected
by valuations and 2 is not a square in `Q(i)`. Chebotarev realizes the
prescribed zero/nonzero character vector and allows `Q_p` arbitrarily
large.

For example, for `ell=3`, `S={2,3,5}`, suitable detectors are
`Q_2=67`, `Q_3=127`, `Q_5=307`, with respective nontrivial characters
`37,107,289`; all other S-primes have character 1. Hence `K=614` works.
For `ell=2`, the corresponding detectors are 61, 41, 73, so `K=146`.
These are uniform in all larger `k`, but only for a **fixed** defect set.

## 4. New finite ramified-place certificates

For `k=35,36,37` and `ell in {19,23,29,31}`, imposing only the full
primitive local equations at the ramified place `ell` already leaves
precisely the all-zero array and the `k` complete boundary arrays:

| ell | k=35 | k=36 | k=37 |
|---:|---:|---:|---:|
| 19 | 36 | 37 | 38 |
| 23 | 36 | 37 | 38 |
| 29 | 36 | 37 | 38 |
| 31 | 36 | 37 | 38 |

All these arrays are in fact everywhere locally soluble, by the odd-power
boundary construction in Section 2. Thus the table is an exact
classification of all-place profiles for those twelve cases. The same
one-anchor grouping and the published Darmon--Merel theorem used in the
prior notes also exclude positive primitive `ell`th-power products at
these twelve length/exponent pairs. This is not a Lean proof.

Combining these computations with `Erdos672Geometry.md`,
`Erdos672UniformOddSieve.md`, `Erdos672Odd35to37.md`, and
`Erdos672PeriodicLocal.md` gives a complete all-place profile classification
for every prime `ell<=31` when `k=35,36,37`: the zero array and the two
endpoint arrays for `ell=2`, and the zero array and all `k` boundary arrays
for each odd prime `ell<=31`. These small-exponent calculations do not
cover any prime exponent at least 37; Section 2 gives a separate huge one.

Here `ell<k<2ell`. If `ell|d`, the ell-row is zero and the unit character
`Theta(u)=u^(ell-1) mod ell^2` must satisfy
`Theta(a_i)/Theta(a_0)=Theta(1+ell*u*i)` for one `u mod ell`. If `ell` does
not divide `d`, a root residue among the indices exists. A repeated root
class forces a unique center `j` of valuation at least `ell-1`; a singleton
with zero ell-row has valuation at least `ell`. Thus `ell^2|n+jd`, the
ell-row is `R(ell,j)`, and the usual unit equations apply off the branch.
If the branch is repeated, the stronger inequality `v_ell(n+jd)>=ell-1>=3`
also gives `ell^3|n+jd`. That extra factor is essential after stripping one
factor of `ell` from the repeated-branch term. Consequently, for **all**
`i!=j`, including the repeated branch index,

\[
 \Theta(a_i/\ell^{v_\ell(i-j)})
 =\Theta(d)\Theta((i-j)/\ell^{v_\ell(i-j)}).             \tag{5}
\]

The exact C++ searches enumerate all zero/centered rows for the ten
remaining primes. They use meet-in-the-middle joins of prime-row character
vectors, and recheck every hit on all necessary unit coordinates. Two
independent enumerators use different prime splits and branch samples; the
second rechecks (5) using actual multiplicative units modulo `ell^2`.
The ordinary Python audit directly checks all listed full arrays but does
not itself re-enumerate the meet-in-the-middle search.

For `ell=19`, the two independent searches instead use the 16, 17, or 18
periodic differences at `(i,i+19)`, split into two disjoint hash keys; the
remaining branch units are fully rechecked. Their exact first-stage counts
are 224, 169, 102, respectively, with exactly 36, 37, 38 full survivors.
For `ell=23,29,31`, each search divides the index residue classes modulo
`ell` into two groups; the group not containing the branch residue has at
least 15 indices. Fourteen character differences make a necessary hash
key. The final comparison is always at **all** indices, so hash collisions
cannot discard or add a genuine full solution.

## 5. A signed square-product candidate and its 3-adic obstruction

There is an instructive infinite family of *signed product* solutions, but
it does **not** give the desired fixed-positive-coefficient countermodel.
For every `k` divisible by 4, put `n=-(k-1)`, `d=2`, and
`a_i=sf(|2i-(k-1)|)`, the squarefree part of the absolute term. Then
`gcd(n,d)=1`, all terms are nonzero, and pairing opposite terms gives

\[
 \prod_{i=0}^{k-1}(n+id)=((k-1)!!)^2.
\]

The `a_i` are symmetric under `i -> k-1-i`, their row sums are zero, and
each row is zero or centered: the usual maximal-valuation proof applies to
these nonzero signed terms just as to positive ones. At `k=36` the profile
is genuinely mixed. The 3-row has exactly the centers `{4,31}` and the
5-row exactly `{5,30}`; their supports are respectively
`{1,4,7,10,16,19,25,28,31,34}` and `{0,10,15,20,25,35}`. In particular,

\[
 n=-35,\quad d=2,\quad y=35!!=221643095476699771875
\]

is a signed rational point on the square-product equation with this mixed
row profile. It is **not** a rational point of
`n+id=a_i x_i^2` for the positive `a_i`: signs cannot be absorbed into
rational squares. More decisively, those fixed-coefficient equations have
no primitive `Q_3`-point. Around the middle, the four coefficients are
`3,1,1,3`. If `j=k/2-2`, the first equation implies `3 | n+jd` and
primitivity implies `3` does not divide `d`. The next two terms are then
`d` and `2d` modulo 3, but both must be nonzero squares modulo 3, an
impossibility. This is an exact local obstruction for every `k=0 mod 4`,
including `k=36`. This symmetric construction cannot instead yield an odd
prime power: Bertrand's theorem supplies a prime `k/2<p<k`, which divides
exactly the two terms `-p,p` once each, so the product has p-valuation 2.

More generally, if `p=3 mod 4`, `a_i` are squarefree,
`a_i=a_{k-1-i}`, and one coefficient is divisible by `p`, the equations
cannot have a primitive `Q_p`-point. To see this, the two reflected terms
with that coefficient are both divisible by `p`, forcing `p` not to divide
`d` and `2n+(k-1)d=0 mod p`. Choose an index whose term is a unit; its
reflected term is its negative modulo `p`. Equal coefficients would make
their ratio a square, contradicting that `-1` is a nonsquare. The local
normalization makes the `x_i` integral because the coefficients are
squarefree. Thus this signed square-product construction emphatically does
not refute the all-place rigidity statement.

## 6. Reproduction and remaining gap

```sh
python3 Submission/Erdos672CyclotomicAudit.py
python3 Submission/Erdos672FixedDefectAudit.py
python3 Submission/Erdos672Ramified19to31Audit.py

gp -q -s 64M <<'GP'
C=read("Submission/Erdos672Safe424.cert");
print(C[1][1] == 2^424+150913);
print(primecertisvalid(C));
GP
```

The first Python checker exhausts small rational/Gaussian/Eisenstein
root-of-unity models, including fields of cofactor 2, 4, and 6, and checks
the cutoff and Pocklington arithmetic. These finite checks are sanity
checks, not the proof of Theorem A. The second checks explicit detectors
and sample row identities, not the proof of Theorem B. The first checker
also verifies the explicit mixed signed square-product candidate and its
mod-3 obstruction. To **re-enumerate**, rather than only
check the listed finite certificates, use the two independent C++ programs
for each case. For example, the following Bash commands compare every
`RESULT`/`REJECT` line with the stored, sorted exact output:

```sh
set -euo pipefail
for k in 35 36 37; do
  for v in Explore Independent; do
    c++ -O3 -std=c++17 -DTEST_K=$k \
      Submission/Erdos672Ramified19${v}.cpp -o /tmp/e672r19
    /tmp/e672r19 --list | grep -E '^(RESULT|REJECT) ' |
      LC_ALL=C sort > /tmp/e672rows
    diff -u Submission/Erdos672Ramified19_${k}.txt /tmp/e672rows
  done
done
for ell in 23 29 31; do
  for k in 35 36 37; do
    for v in '' Independent; do
      c++ -O3 -std=c++17 -DTEST_K=$k -DTEST_ELL=$ell \
        Submission/Erdos672RamifiedLarge${v}.cpp -o /tmp/e672large
      /tmp/e672large --list | grep -E '^(RESULT|REJECT) ' |
        LC_ALL=C sort > /tmp/e672rows
      diff -u Submission/Erdos672Ramified${ell}_${k}.txt /tmp/e672rows
    done
  done
done
```

The large searches can use several GB each; run them sequentially if memory
is limited. Assertions should remain enabled. The exact unresolved assertion
is still the original one: for arbitrary
`k>=35`, prime `ell`, and a mixed allowed row array, must **some** place
fail the full simultaneous equations? Theorem A requires an additional
small-cofactor prime satisfying (3); neither existence of a safe prime
`2ell+1` for arbitrary `ell` nor infinitude of such pairs is known.
Theorem B handles only a fixed finite defect set with detecting primes
below `k/2`; for a general mixed array the number and size of defects may
grow with `k`, and visible rows can cancel. The finite certificates do not
extend automatically to longer progressions or to all prime exponents.
No all-place mixed array or unrestricted uniform proof is asserted.
