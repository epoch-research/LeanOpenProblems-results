# Erdős 672: periodic and ramified local unit equations

`Submission/Spec.lean` is unchanged. **The unrestricted problem remains
open in this investigation.** In particular, this note does not prove that
all everywhere-local row arrays have a common anchor for all `k >= 35`, does
not construct an everywhere-local mixed array at such a length, and does not
produce a positive integer counterexample.

There are nevertheless three concrete results.

1. For `k=35,36,37`, the product of a positive primitive arithmetic
   progression is not an 11th, 13th, or 17th power. The proof below is
   computer-assisted and uses Darmon--Merel as an external theorem. Together
   with the earlier cubic, fifth, seventh, and square certificates in
   `Erdos672UniformOddSieve.md`, `Erdos672Odd35to37.md`, and
   `Erdos672Geometry.md`, this excludes every exponent with a prime divisor
   at most 17 at these lengths. It does not exclude exponents all of whose
   prime divisors exceed 17.
2. For **every** `k >= 35` there is an explicit genuinely mixed 13-free
   coefficient array for which the *full fixed-coefficient equations*, not
   merely valuations, have primitive nonzero local solutions at every prime
   `p < 131`, as well as a positive real solution. It fails at 131, so it is
   **not** an everywhere-local countermodel. In particular, when
   `35 <= k <= 131`, even all complete local tests confined to `p < k`
   cannot by themselves force a common anchor. More generally, for any
   odd prime exponent and any fixed finite set of primes `S`, a mixed
   full-unit model exists at all `p in S` for **every sufficiently large**
   `k`; see Section 3.1.
3. A uniform isolation lemma in Section 5 rules out an arbitrary one-visible-
   prime anchor displacement under stated size and character hypotheses.
   It applies to all sufficiently large `k` for fixed primes, but it does
   not handle arbitrary multi-prime cancellations.

The computations concern exact finite integer and modular arithmetic, not a
bounded search in `n,d`. They are independently checked by the programs in
Section 6; they are not Lean proofs. The universal row theorem they use is
kernel-checked in `Erdos672PrimeRows.lean`; the separate three-index modular obstruction is
kernel-checked in `Erdos672PeriodicWitness.lean`.

## 1. The genuinely periodic local equations

Let `ell` be an odd prime and write `T_i=n+id=a_i x_i^ell`, with `a_i`
positive and ell-power-free. A primitive perfect-power product has
`a_i` supported on primes below `k`. Its p-row is zero or

\[
 R(p,j)_i=\begin{cases}
 v_p(|i-j|)\pmod\ell,&i\ne j,\\
 -\sum_{h\ne j}v_p(|h-j|)\pmod\ell,&i=j.
 \end{cases}                                                \tag{1}
\]

The anchor may depend on `p`, and a zero row is allowed. In the following
local tests, solutions of `n+id=a_i x_i^ell` are required to be primitive:
`n,d` are p-adic integers and not both divisible by `p`. The `x_i` are then
integral automatically, because `0 <= v_p(a_i) < ell`.

### 1.1 A split prime `Q < k`

Suppose `Q=1 mod ell`, and put `chi_Q(u)=u^((Q-1)/ell)` on `F_Q^*`.
If `Q` does not divide `d`, set `z=-n/d mod Q`. **Every** index in the
class `i=z mod Q` is omitted; they are not a single exceptional index. For
all other indices,

\[
 \chi_Q(a_i)=\chi_Q(d)\,\chi_Q(i-z).                         \tag{2}
\]

The `Q`-row is supported in the omitted class. In particular, for every
`i,i+Q` outside it,

\[
 \chi_Q(a_i)=\chi_Q(a_{i+Q}).                                  \tag{3}
\]

If `Q|d`, primitivity makes all terms units, the `Q`-row is zero, and all
`chi_Q(a_i)` are equal. Conversely, if the `Q`-row is zero and `Q` does not
divide `d`, the omitted class must contain **only one** index: otherwise
both terms `Q` apart have positive valuations divisible by `ell`, forcing
their difference to be divisible by `Q^ell`, while it is exactly `Qd`.
Thus, when `k >= 2Q`, a zero Q-row forces `Q|d`. This includes the zero-row
and repeated-branch cases in the finite certificates.

### 1.2 The ramified prime `Q=ell`

For an ell-adic unit define

\[
 \Theta_\ell(u)=u^{\ell-1}\pmod{\ell^2},\qquad
 F_\ell(u)=\frac{u^{\ell-1}-1}{\ell}\pmod\ell,                \tag{4}
\]

where the latter uses the representative modulo `ell^2`. `Theta` has
kernel exactly the ellth powers among units modulo `ell^2`, and `F` is an
additive character. If `ell|d`, then `n` is a unit; writing
`d/n=ell*u mod ell^2` gives

\[
 F_\ell(a_i)-F_\ell(a_0)=-ui\pmod\ell.                         \tag{5}
\]

There is also a useful *full branch-unit* condition. Suppose the ell-row
is `R(ell,j)`, its center valuation is at least `M+2`, and
`M=max_{i != j} v_ell(|i-j|)<ell`. Then `ell` does not divide `d`, and for
**every** `i != j`, including those congruent to `j mod ell`, put
`e_i=v_ell(|i-j|)`. The exact ultrametric equality gives
`v_ell(T_i)=e_i`, so `x_i` is a unit, and division by `ell^e_i` followed by
reduction modulo `ell^2` yields

\[
 \Theta_\ell(a_i/\ell^{e_i})
 =\Theta_\ell(d)\,
  \Theta_\ell((i-j)/\ell^{e_i}).                              \tag{6}
\]

This condition uses the **units at the repeated branch indices**; omitting
all of them needlessly loses information. The center itself is not used.
For `ell=11,13,17` and `35 <= k <= 37`, all nonzero ell-rows have a unique
center; their center residues are respectively `{8,9}`, `{11,12}`, and
`{15,16}`, while `M=1`. A zero ell-row forces `ell|d` in these cases.

## 2. Three new finite local-rigidity certificates

Let `P=(2,3,5,7,11,13,17,19,23,29,31)`. For each `k=35,36,37`, the
following **necessary** local tests leave precisely the zero profile and the
`k` complete boundary profiles `(R(p,j))_{p in P}`. The profiles are
actual arrays, not just character images. No gluing of local points is
assumed.

### 2.1 `ell=11`: both useful places are below `k`

First use (2)--(3) at `Q=23`. Every `p in P` other than 23 is visible:
`chi_23(p)=p^2` is not 1. Use the 12 pairs `(i,i+23)`, `0 <= i < 12`.
At most one pair meets the omitted residue class. A meet-in-the-middle
search partitions the ten visible primes into five and five; two exact
six-coordinate hash joins find every vector with at most one exceptional
pair. All other non-omitted coordinates are then checked directly.

The first-place matches are exactly the projections of the zero profile
and the `k` boundary profiles, together with their forced residue `z`.
Extending the 23-row by all allowed options gives

| `k` | periodic pair candidates | projected matches | 23-row extensions | survive the 11-unit test |
|---:|---:|---:|---:|---:|
| 35 | 98,286 | 36 | 60 | 36 |
| 36 | 196,665 | 37 | 63 | 37 |
| 37 | 444,641 | 38 | 66 | 38 |

The extra extensions have the following transparent form. If the common
visible anchor is `j` and its 23-residue has a second index `h=j±23`, the
23-row may be `R(23,h)` rather than `R(23,j)`. The 11-row pins
`T_j` modulo `11^2`; for a neighbor `s=j±1`, the flipped profile has
`a_s=1`, `a_h=23^10`. Hence the two 11-unit equations require

\[
 (x_h/x_s)^{11}\equiv \pm23^{-9}\pmod{121},
\]

which is impossible: `23^10=100 != 1 mod 121`, so 23 has nontrivial order
11 in the quotient of units by 11th powers, and `-9` is nonzero modulo 11.
The sign is an 11th power. Thus the 24, 26, and 28 mixed extensions are all
excluded. This argument uses the full ramified local unit equation at 11,
not an additional large auxiliary prime. The code also independently checks
that the surviving arrays are exactly those passing the ordinary character
condition at 67.

### 2.2 `ell=13`: ramified 13, followed by 131

At 13 the ell-row is zero if `13|d`, and otherwise has a unique center `j`
with residue 11 or 12. In the latter case `n+jd=0 mod 169`, so on the
13-unit offsets (4) gives

\[
 F_{13}(a_i)-F_{13}(a_{i_0})
 =F_{13}(i-j)-F_{13}(i_0-j).                                  \tag{7}
\]

In the former case (5) applies for each of the 13 values of `u`. The primes
19 and 23 are invisible to this test because `19^12=23^12=1 mod 169`;
all eight other primes besides 13 are visible. The exact first-place search
finds only the projected boundary and zero profiles. Exhaust all rows at
19 and 23, and test the ordinary character `u -> u^10` at 131 (including
infinity and the possible one zero index). The counts are

| `k` | projected matches | all 19/23 extensions | 131 survivors |
|---:|---:|---:|---:|
| 35 | 36 | 29,700 | 36 |
| 36 | 37 | 34,965 | 37 |
| 37 | 38 | 40,774 | 38 |

The last survivors are exactly the zero and complete boundary profiles.
The small-place countermodel in Section 3 shows why some place at least `k`
is really needed for a proof restricted to complete local tests at these
lengths.

### 2.3 `ell=17`: one complete ramified-place test suffices

Here the other ten primes in `P` all have nontrivial `F_17`-character.
For the 17 pairs `(i,i+17)`, `0 <= i < 17`, an active center `j` with
residue `r` gives, for `i != r`,

\[
 F_{17}(a_{i+17})-F_{17}(a_i)
 =-(i-r)^{-1}\pmod{17}.                                       \tag{8}
\]

This follows from `F_17(1+17u)=-u`. If `17|d`, the left side is zero.
Split the 17 coordinates into 8 and 9: the half not containing the branch
residue is an exact hash key. Every hit is then checked on all nonbranch
coordinates and finally against the **full** stripped unit conditions
(6), including other indices congruent to `j`.

| `k` | periodic-pair candidates | after nonbranch units | after all units |
|---:|---:|---:|---:|
| 35 | 80 | 38 | 36 |
| 36 | 139 | 37 | 37 |
| 37 | 322 | 38 | 38 |

Again the final arrays are exactly the zero and complete boundary profiles.
At `k=35` the two extra nonbranch matches are mixed, with 17-centers 14 and
20. They fail specifically at the other 17-divisible indices 31 and 3,
respectively. Thus this is a concrete case where the periodic nonbranch
equations alone are weaker than the full local unit equations.

### 2.4 Global elimination of the survivors

The following grouping applies to any odd prime `ell`, `k>=22`, and even to
arrays where each row is either zero **or** `R(p,j)` for one common `j`.
Let `T=T_j`. If there are at least four indices on each side of `j`, use
relative pairs

\[
 (-4,1),\quad(-2,2),\quad(-1,4).
\]

Their products are `-4` and sums are `-3,0,3`. If `j<=3`, use

\[
 (9,10),\quad(6,15),\quad(5,18),
\]

whose products are 90 and sums are 19, 21, 23; reflect at the right edge.
The three grouped positive products form a nonconstant AP. At every prime
their valuation residues agree, because each pair has the same product of
relative offsets. Thus they have one common ellth-power class. Dividing by
that class gives three distinct positive rational ellth powers in AP,
contradicting the published Darmon--Merel theorem. The zero array is
included. This proves the three new exclusion statements in the opening
paragraph.

## 3. A uniform mixed model at every prime below 131

Fix `ell=13` and **any** `k >= 35`. Choose the row `R(23,1)` at 23,
and `R(p,0)` at every other prime `p<k`. Let `a_i` be the associated
positive 13-free coefficients. Every row sum is zero, so `prod_i a_i` is
an exact 13th power.

The array is genuinely mixed for every such `k`. By Bertrand's postulate
there is a prime `r` with `k/2 < r < k` and `r != 23`: for `35<=k<=45`
one may use 29, and for `k>=46` any Bertrand prime is greater than 23.
The row `R(r,0)` has only anchor 0, since its two nonzero entries are 12 at
0 and 1 at `r`. But `R(23,1)_24=1` whereas `R(23,0)_24=0`, so anchor 0
is impossible for the 23-row.

The full equations `n+id=a_i x_i^13` have a primitive nonzero local solution
at **every prime `p<131`**, independently of `k`, and have a positive real
solution. In fact all of those finite local solutions can use `d=1`.

* The only primes below 131 congruent to 1 modulo 13 are 53 and 79. At a
  prime `p<131` other than 13, 53, 79, raising p-adic units to the 13th
  power is bijective. If `p<k`, use the chosen row `R(p,j)` and take
  `d=1`, `n=-j+p^E`, where `E` is large and congruent to the center
  exponent mod 13. Every valuation of `(n+i)/a_i` is then divisible by 13,
  so all roots exist. If `p>=k`, use `n=p^13,d=1`; all `a_i` are p-units,
  the first term has p-valuation 13, and the others are units.
* At `p=13,53,79`, 23 is a 13th power in `Q_p`:
  `23^12=1 mod 169`, `23^4=1 mod 53`, and `23^6=1 mod 79`. Compare
  `a_i` to the complete boundary coefficients `c_i` at anchor 0. Every
  ratio `a_i/c_i` is a power of 23 and hence a local 13th power. The
  boundary system itself has a primitive point arbitrarily close to its
  zero-index boundary: write `i=c_i b_i^13`, take
  `n=c_0 epsilon^13`, `d=1`, `x_0=epsilon`, and choose nonzero epsilon
  sufficiently p-adically small that `1+n/i` is a 13th power for every
  `1<=i<k`. Then `(n+i)/c_i=b_i^13(1+n/i)`.
* At the real place take `n=d=1` and positive 13th roots of `(1+i)/a_i`.

By prescribing sufficiently many p-adic digits at the finite set of primes
`p<131` and applying CRT, the same **positive integer** `n` and `d=1` may
be used at all of these places and at the real place. Openness of the
unit-power conditions preserves the local roots. This is not a global
rational point: its roots are chosen separately at each prime.

**Why this is not an everywhere-local model.** If `35<=k<=131`, then
`Q=131>=k`, and `a_2=2`, `a_23=1`, `a_24=552`. Their 13th characters
`a_i^10 mod 131` are `(107,1,99)`. Exhausting `t in P^1(F_131)` on indices
`2,23` leaves precisely

\[
 t\in\{2,3,41,52,58,87,89,97,99,108,115,129\};
\]

index 24 excludes all twelve, including one-zero cases. The absence of any
finite-residue match, including each possible omitted index, and the
indicated character values are also kernel-checked in
`Erdos672PeriodicWitness.lean`. If `k>=132`, the 131-row is `R(131,0)`; its entry at 131 forces `131|n` and `131` not
 dividing `d`. Comparing unit equations at indices 2 and 24 would force
`chi_131(23)=1`, but `23^10=112 mod 131`. Thus the same family fails at
131 for **every** `k>=35`.

At `k=35`, the 19-row is uniquely anchored at 0 and the 23-row at 1; the
coefficient product is `2406725881560^13`. For every `k`, all nonsplit
places `p != 13,23` are locally soluble by the bijective-unit argument;
more generally every place where 23 is a local 13th power is soluble by
comparison with the boundary profile. Therefore the model fails only among
split places detecting 23, with 131 the first such place.

### 3.1 No fixed finite set of local places works uniformly in `k`

Let `ell` be any odd prime and let `S` be **any fixed finite set of primes**.
There is an integer `K=K(ell,S)` such that, for every `k>=K`, some genuinely
mixed ell-free row array has primitive full-equation points at all primes
in `S` and a positive real point. Indeed, Dirichlet's theorem gives a prime
`p>max(S union {2})` with

\[
 p\equiv1\pmod{\ell^3\prod_{q\in S}q}.                         \tag{9}
\]

For every `q in S` with `q!=ell`, Hensel at 1 makes `p` an ellth power in
`Q_q`; for `q=ell`, the congruence modulo `ell^3` gives the same conclusion
by the strong Hensel inequality. Put `K=max(35,4p+1)` and, for every `k>=K`,
choose `R(p,1)` at `p` and `R(r,0)` at all other primes `r<k`. Since `p` is
an ellth power at each `q in S`, all coefficient ratios to the complete
anchor-0 boundary array are ellth powers there, so the boundary local point
construction in Section 3 gives full primitive local points. Take a
positive real point as before; CRT even permits one positive integer `n` and
`d=1` for all the finitely many p-adic tests.

The array is mixed: by Bertrand choose `k/2<r<k`; then `r>p`, its row
`R(r,0)` has unique anchor 0, but `R(p,1)_{p+1}=1` and
`R(p,0)_{p+1}=0`. Taking `S` to be all primes up to any chosen bound shows
that no **fixed** finite prime cutoff can prove uniform common-anchor
rigidity in the requested range, even when all individual local unit
equations and a positive real point are imposed. This does not give an
all-place mixed model: the missing detecting prime may depend on `k` and on
the array. The use of Dirichlet constructs a countermodel to a fixed-cutoff
inference; it is not an unlimited-Chebotarev rigidity test.

## 4. A general ramified branch-flip obstruction

For use beyond the nine enumerated cases, let `ell` be odd, let `q` be a
prime with `(k-1)/2 < q < k` and `q != ell`, and take every row other than
`q` to be `R(p,j)`. Suppose there is a second index `h=j±q` and the q-row
is instead `R(q,h)`. Put

\[
 S=v_\ell\big(j!(k-1-j)!\big),\qquad r=(-S\bmod\ell).
\]

If `r>=2` and `q^(ell-1) != 1 mod ell^2`, the fixed-coefficient system has
no primitive ell-adic solution. Indeed, `ell^2|T_j` and `ell` does not
divide `d`. A neighbor `s=j±1` has `a_s=1`, while `a_h=q^(ell-1)` because
the q-residue class has exactly the two members `j,h`. The same calculation
as in Section 2.1 would make `q^(2-ell)` an ellth power modulo `ell^2`;
its class is nontrivial because `2-ell` is nonzero modulo the odd prime
`ell`.

For example, if `q=1 mod ell` and `q<k<=ell(ell-1)`, both hypotheses on
`r` and on `q^(ell-1)` hold automatically: `1<=S<=ell-2`, and
`q=1+m ell` with `0<m<ell`. This removes a whole family of flipped large
prime rows uniformly, but it assumes all other rows are already complete
boundary rows.

## 5. Uniform isolation of one visible shifted row

Let `ell` be an odd prime, let `p` be an odd prime, and let `Q != p` be a
prime with `Q=1 mod ell` and `chi_Q(p) != 1`. Assume

\[
 k\ge\max(4p+1,2Q).                                           \tag{10}
\]

Suppose the Q-row is `R(Q,b)`, the p-row is `R(p,j)` with
`p` not dividing `j-b`, and every other row whose prime has nontrivial
`chi_Q` is the complete row `R(r,b)`. Rows at primes invisible to
`chi_Q` may be arbitrary. Then the fixed-coefficient system has **no**
primitive Q-adic solution.

To prove this, the Q-row has a nonzero entry at some `b±Q`, so the Q-step
is a unit and `Q|T_b`. For any nonbranch index `i` distinct from `b,j`,
(2) and the row formula give

\[
 \chi_Q(a_i)/\chi_Q(i-b)
 =\chi_Q(p)^{v_p(i-j)-v_p(i-b)}.                              \tag{11}
\]

Choose `i_0=b±p` inside the interval. Its exponent in (11) is `-1` and
it is not in the Q-branch class. From `j` choose a side of length at least
`2p`, and choose one of `i_1=j±p` or `j±2p` on that side not congruent to
`b mod Q`; at least one exists because `Q != p`. Its exponent is `+1`.
Equations (2) require the two values in (11) to agree, hence
`chi_Q(p)^2=1`, impossible for a nontrivial character of odd prime order.

In the particularly simple family `R(11,1)` at 11 and `R(p,0)` at all
other primes, no large length bound is needed. For all `k>=35`, use
`Q=7,31,29,23` for `ell=3,5,7,11`, respectively. These primes are below
`k`, their 11-characters are respectively `2,4,25,6`, and the coefficients
at indices 2 and 12 are always 2 and 132. The Q-row forces `Q|n`; comparing
the two unit equations forces `chi_Q(11)=1`, a contradiction. Thus the
large-prime-blind example from `Erdos672UniformOddSieve.md` is eliminated
by a genuinely small local place throughout these four exponent families.

## 6. Verification and precise remaining gap

The two C++ enumerators for each exponent use different prime splits and
independent representations:

* 11: packed base-11 pair differences versus direct multiplication in
  `F_23`; the second independently enumerates 11th powers modulo 121.
* 13: packed Fermat-quotient digits versus actual unit characters mod 169,
  different 12/16-coordinate samples, and independent mod-131 tests.
* 17: packed Fermat-quotient differences versus multiplicative units mod 289
  and different prime splits; both check all stripped branch units.

Every hash hit is rechecked on all necessary coordinates. The first-field
lists agree exactly between independent programs. The Python audit checks
those lists by direct modular powers and independently exhausts every 23-row
extension for 11 and every 19/23-row extension for 13; it does **not** claim
to re-enumerate the large first-field search. The Lean witness proves only
the indicated finite modular equations, not the local-field or global
inferences. The Python audit also checks representative lengths in the
uniform small-place family and checks the grouped-index identities over a
finite range; their uniform validity is established by the arguments above.

From the project root, run the C++ searches **sequentially** to limit memory;
the 17-power searches can use several GB:

```sh
lake env lean Submission/Erdos672PrimeRows.lean
lake env lean Submission/Erdos672PeriodicWitness.lean
for k in 35 36 37; do
  for stem in Erdos672Periodic11 Erdos672Ramified13 Erdos672Periodic17; do
    for suffix in '' Independent; do
      c++ -O3 -std=c++17 -DTEST_K=$k Submission/${stem}${suffix}.cpp -o /tmp/e672local
      /tmp/e672local --list > /tmp/e672local.out
      case "$stem" in
        Erdos672Periodic11) pattern='^(FIRST|FINAL11) ';;
        Erdos672Ramified13) pattern='^(FIRST|FINAL) ';;
        Erdos672Periodic17) pattern='^(RESULT|REJECT) ';;
      esac
      grep -E "$pattern" /tmp/e672local.out | LC_ALL=C sort > /tmp/e672local.rows
      LC_ALL=C sort Submission/${stem}_${k}.txt > /tmp/e672local.expected
      diff -u /tmp/e672local.expected /tmp/e672local.rows
    done
  done
done
python3 Submission/Erdos672PeriodicAudit.py
sha256sum Submission/Spec.lean
```

The hash of `Spec.lean` remains
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.

The exact unresolved inference is: for an **arbitrary** `k>=35`, arbitrary
odd prime `ell`, and a mixed allowed row array, must *some* finite place
violate the full simultaneous unit equations? The examples in Section 3
show that, at least for `35<=k<=131`, the answer cannot be established by
using only places `<k`. The theorem in Section 3.1 rules out every fixed
finite set of places uniformly in `k`.
Section 5 isolates one visible deviation, but several visible deviations
can cancel and invisible rows and zero rows remain; the locally chosen
projective parameters need not agree between primes. The saturation theorem
in `Erdos672UniformOddSieve.md` shows that arbitrarily large auxiliary primes
cannot by themselves supply the missing uniform forcing. No claim is made
that the present partial tests yield an everywhere-local mixed array.
