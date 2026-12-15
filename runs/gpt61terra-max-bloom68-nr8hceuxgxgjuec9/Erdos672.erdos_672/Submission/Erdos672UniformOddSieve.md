# Erdős 672: how far can the odd character sieve be made uniform?

## Results and scope

No proof for **all** `k>=35` and odd prime exponents is obtained, and no
counterexample to Erdős 672 is constructed.  In particular, the mixed
profiles below are **not** claimed to pass every auxiliary prime.  We prove
an explicit obstruction to the suggested Chebotarev/abstract-coding route,
with an exact finite cutoff, and give two numerical mixed-profile examples
in the requested length range.  The examples do not refute the possibility
that **some** small auxiliary prime rules out every mixed profile.

As a separate finite result, the same method as in
`Erdos672Odd35to37.md` gives the following computer-assisted theorem.  It
uses the published Darmon--Merel theorem on three distinct positive odd
prime powers in arithmetic progression; it is **not** a Lean proof.

> **Cubic theorem.**  If `35<=k<=50` and `n,d` are positive integers with
> `gcd(n,d)=1`, then `prod_{i=0}^{k-1}(n+id)` is not a cube.  Consequently
> it is not an `L`th power for any exponent `L` divisible by 3.

The new calculations cover all sixteen lengths; no claim is made about
novelty relative to other literature.  They use two auxiliary primes for
`k=35,36,37` and three for `k=38,...,50`.  They do **not** imply any other
length or settle prime exponents other than 3.

The main uniform obstruction is stronger than a failed numerical search:

> **Large-prime saturation.**  Fix `k>=2`, a prime `ell>=2`, and any
> nonzero integer coefficients `a_0,...,a_{k-1}`.  For every prime
> `Q≡1 (mod ell)` with `Q∤prod a_i` and
> 
> \[
> Q>B(k,\ell):=4k^2\ell^{2(k-1)},                              \tag{1}
> \]
> there are `t,c` over `F_Q` satisfying **all** character equations, with
> `t+i != 0` for every index.  This holds for every coefficient profile,
> mixed or not.  When the coefficients are supported on primes `<k`, the
> coprimality with `Q` is automatic.  In fact the full fixed-coefficient
> equations have a primitive `Q`-adic solution with `d` and every `x_i`
> units.

Thus, for fixed `k,ell`, *all* auxiliary-prime tests are equivalent to the
finite list `k<=Q<=B(k,ell)`, `Q=1 mod ell`.  Qualitative Chebotarev,
which supplies arbitrarily large primes, cannot by itself force a failure.
In fact **every possible Kummer/Frobenius character vector is represented
by infinitely many arbitrarily large primes at which every profile passes**.
The local `t` may and generally will vary with `Q`; no gluing is asserted.
This is a precise obstruction to a purely asymptotic or abstract linear-code
proof, not a disproof of a small-prime rigidity theorem.

## 1. Uniform row classification

For any prime exponent `ell` and any hypothetical primitive power product,
write `n+id=a_i x_i^ell` with `0<=v_p(a_i)<ell`.  As usual, a prime `p|d`
divides no term, and `p>=k` divides at most one term, so its core row is
zero.  For `p<k`, define

\[
 R(p,j)_i=\begin{cases}
 v_p(|i-j|) & i\ne j,\\
 -\sum_{h\ne j}v_p(|h-j|) & i=j,
 \end{cases}\qquad\text{in }\mathbf F_\ell.                   \tag{2}
\]

**Lemma.** Every actual row is zero or `R(p,j)` for some index `j`.
This is uniform and includes all shallow and tied-maximum cases.

If `p∤d`, select an index `j` maximizing `e=v_p(n+jd)`.  If `e=0`, the
row is zero.  Otherwise, `p^(e+1)>k`: if not, the `k` consecutive indices
contain a solution of `n+id=0 mod p^(e+1)`, contrary to maximality.  Hence
`v_p(i-j)<=e` for `i!=j`.  If this valuation is `<e`, the ultrametric
identity gives `v_p(n+id)=v_p(i-j)`; if it equals `e`, both summands are
divisible by `p^e` and maximality forces equality.  The product valuation
sum is `0 mod ell`, which forces the entry at `j`.  If `p|d`, the row is
zero.  No uniqueness of the maximum is used.

At every auxiliary `Q>=k`, `Q=1 mod ell`, the actual rows necessarily
satisfy

\[
 \chi_Q(a_i)=c\chi_Q(t+i)                                    \tag{3}
\]

for nonzero `t+i`, with a single zero omitted; `t=infinity` means all left
sides equal.  The `t,c` at different `Q` are independent.  For odd `ell`,
all-zero and complete boundary profiles `R(p,j)` at every `p<k` satisfy
(3): use `t=infinity` and `t=-j` respectively.  The latter uses
`chi_Q(-1)=1`.

## 2. Proof of large-prime saturation

Put `L=ell^(k-1)` and assume `Q>=k`, `Q∤prod a_i`, `Q=1 mod ell`.  Fix
arbitrary targets `gamma_i in mu_ell(F_Q)` for `1<=i<k`, and count `t` with
all `t+i` nonzero and

\[
 \chi_Q\left(\frac{t+i}{t}\right)=\gamma_i\quad(1\le i<k).  \tag{4}
\]

The character-orthogonality expansion has `L` terms.  Its trivial term is
`Q-k`.  For a nonzero exponent vector `h=(h_1,...,h_{k-1})`, write
`h_0=-sum h_i mod ell`, `0<=h_i<ell`, and consider

\[
 f_h(t)=t^{h_0}\prod_{i=1}^{k-1}(t+i)^{h_i}.
\]

The indicated ratios differ from `f_h` only by an `ell`th power on the
summation domain.  The roots are distinct and at least one `h_i` for `i>0`
is nonzero, so `f_h` is not an `ell`th power over the algebraic closure.
The standard multiplicative Weil bound is at most `(k-1)sqrt(Q)` for its
complete character sum; omitting the `k` forbidden values costs at most
`k`.  Therefore the number `N` of solutions of (4) satisfies

\[
 N\ge\frac{Q-k-(L-1)((k-1)\sqrt Q+k)}{L}.                    \tag{5}
\]

If `sqrt(Q)>2kL`, the numerator is positive: writing `s=sqrt(Q)`, it is
`s^2-(L-1)(k-1)s-kL`, and
`s-(L-1)(k-1)>(k+1)L+(k-1)`.  This proves (1).  Choose
`gamma_i=chi_Q(a_i/a_0)`, then a `c` with
`c*chi_Q(t)=chi_Q(a_0)` gives all the equations (3), with no omitted index.

Moreover `c` can be written as `chi_Q(d)` with `d` a nonzero residue.
Choose `n=td mod Q`.  Each `d(t+i)/a_i` is a nonzero `ell`th power mod
`Q`, so its nonzero root lifts by Hensel, independently for every `i`.
Thus the **full** equations `n+id=a_i x_i^ell` have a `Q`-adic solution
with `d,x_i` all units.  If `Q>k`, `Q!=ell`, and `Q` is *not* `1 mod ell`,
the `ell`th-power map is an automorphism of `Z_Q^*`; taking `n=1,d=Q`
gives a local solution for any `a_i` supported on primes `<k`.  Hence the
full coefficient system is automatically locally soluble at all
sufficiently large finite places, not only at split ones.

There is also a geometric explanation.  For good `Q`, adjoining the
`ell`th roots of `(a_0/a_i)(t+i)/t`, `1<=i<k`, gives a geometrically
connected Kummer cover of `P^1` of degree `ell^(k-1)`, with `k` branch
points and inertia `ell` at each.  Its genus is

\[
 g=1+\frac{\ell^{k-2}}2\bigl((\ell-1)k-2\ell\bigr).          \tag{6}
\]

For `k=35,ell=3`, this is `177889938129776737`, and the explicit cutoff
in (1) is

```
1362829108274098205160700303535628900.
```

The large genus and the independent choice of a local point are the
relevant obstacles; finiteness of bad primes is not a Hasse principle.

## 3. Chebotarev does not control the small-prime window

Let `P` be the primes `<k`, `r=|P|`, and

\[
 K=\mathbb Q(\zeta_\ell),\qquad
 L_K=K(p^{1/\ell}:p\in P).
\]

The rational primes in `P` have independent classes in
`K^*/K^{*ell}`.  For `p!=ell`, the valuation at a prime above `p` is 1;
if `p=ell`, the ramification index is `ell-1`, coprime to `ell`.
Consequently `Gal(L_K/K)=(F_ell)^r`.  By Chebotarev, for **every**
`h in (F_ell)^r` there are infinitely many rational primes `Q=1 mod ell`
with a choice of generator `zeta_Q in mu_ell(F_Q)` satisfying

\[
 \chi_Q(p)=\zeta_Q^{h_p}\quad(p\in P).                       \tag{7}
\]

The generator choice is important: over `Q`, conjugation scales `h` by a
common nonzero scalar.  Choose any number of these primes above (1), for
each `h`.  Equation (5) provides a separate `t_Q` for **every** one of
them, for **every** profile.  Therefore a family can contain arbitrarily
many primes of every possible Frobenius type and still exclude no profile.
This is an actual arithmetic countermodel to the proposed inference from
"enough independent character weights" to a common anchor.  It does not
say all primes, including the finitely many below (1), pass.

Here is a fixed mixed profile for every `k>=35` and odd prime `ell`:
choose `R(11,1)` at 11 and `R(p,0)` at every other prime `p<k`.
By Bertrand, a prime `p` with `k/2<p<k` exists; it is not 11.  Its
`R(p,0)` has entries `-1,+1` at `0,p` and zero elsewhere, so, since `ell`
is odd, it has the unique anchor 0.  But `R(11,1)_12=1` whereas
`R(11,0)_12=0`, so no common anchor exists.

For *every* `Q>=k` with `Q=1 mod ell` and `chi_Q(11)=1`, the profile
nevertheless passes (3) with `t=0,c=1`, omitting index 0: at all `i>0`,
its character equals `chi_Q(i)`.  Chebotarev gives these primes positive
natural density `1/(ell(ell-1))`.  As well as the large-prime theorem,
this supplies a very simple infinite family of blind primes.

## 4. Concrete obstructions and what they do not prove

### 4.1. A mixed `k=35, ell=3` profile

For the preceding profile at `(35,3)`, the coefficients are

```
83568116793575050, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 1,
132, 13, 14, 15, 2, 17, 18, 19, 20, 21, 2, 253, 3, 25,
26, 1, 28, 29, 30, 31, 4, 3, 374.
```

Their product is `60649492215312000^3`.  The 19-row has only anchor 0,
whereas the 11-row has only anchor 1.  Primes `37,43,61,193` have
`chi_Q(11)=1`, so all four tests pass at `t=0`.  At `Q=67` they do **not**
pass: just indices `1,2,22,24` have character targets
`(1,37,37,1)`.  Exhausting `t in P^1(F_67)` on the first three indices
leaves `t=3,8,9,20,26,40,63`; the fourth excludes all seven.  The checker
verifies all of this directly.

The checker also gives one **common positive primitive** progression with
these small-prime valuation rows and the full fixed-coefficient equations
locally soluble at `37,43,61`.  Its product has valuation 1 at 193, however,
so it is not a cube.  The weaker character test at 193 still passes because
index 0 is omitted.  Moreover the fixed coefficient system above is
already impossible at 7: the 7-row forces `7∤d` and `7|n`, while the unit
equations at indices 1 and 11 would require 11 to be a cube mod 7.  It is
not.  Hence this is not an all-place countermodel.

### 4.2. A nontrivial cancellation, not just an invisible row

Take `k=39, ell=3`, and use the four nonzero rows

\[
 R(17,23),\quad R(23,0),\quad R(31,37),\quad R(37,0),
\]

with all other rows zero.  The only nonunit coefficients are

\[
 a_0=724201,\quad a_6=527,\quad a_{23}=6647,\quad a_{37}=35557,
 \qquad \prod_i a_i=448477^3.                                \tag{8}
\]

There is no common anchor: the 23-row has unique anchor 0 and the 31-row
unique anchor 37.  At `Q=163` all four active primes are invisible.  At
`Q=97` **none** is invisible, but

\[
 (\chi_{97}(17),\chi_{97}(23),\chi_{97}(31),\chi_{97}(37))
 =(61,61,35,35),\quad 61\cdot35=1\pmod{97}.
\]

The four row contributions cancel coordinatewise along the cycle
`0 --23-- 23 --17-- 6 --31-- 37 --37-- 0`, so every `chi_97(a_i)=1`.
Both fields therefore pass with `t=infinity`.  This explicitly defeats a
naive assertion that two fields suffice once every active prime is visible
in at least one of them.  It fails at `Q=43`: indices `0,16,24` leave only
`t=1,2,7,19,23`, and index 37 eliminates those.  Again it is **not** an
all-auxiliary-prime countermodel.

## 5. The cubic finite certificates

For `k=35,36,37`, use `Q=37,67`.  Exactly 11 small primes occur; at 37,
`11,23,29,31` are invisible.  The exact counts are

| `k` | matches at 37, before invisible rows | all invisible-row extensions | survivors at 37 and 67 |
|---:|---:|---:|---:|
| 35 | 42 | 2,211,300 | 36 |
| 36 | 41 | 3,835,755 | 37 |
| 37 | 40 | 6,152,640 | 38 |

For `k=38,...,50`, use `Q=163,97,61` in that order.  At 163 the invisible
primes are exactly `5,13,17,23,31,37`.  The first-column records have not
yet chosen those rows.  The second column counts full, distinct profiles;
the third counts those with no common anchor, and the last counts survivors
of all three fields.

| `k` | 163 matches | 163/97 survivors | mixed at 163/97 | all three survivors |
|---:|---:|---:|---:|---:|
| 38 | 53 | 49 | 10 | 39 |
| 39 | 62 | 60 | 20 | 40 |
| 40 | 57 | 69 | 28 | 41 |
| 41 | 50 | 68 | 26 | 42 |
| 42 | 43 | 71 | 28 | 43 |
| 43 | 52 | 78 | 34 | 44 |
| 44 | 79 | 91 | 46 | 45 |
| 45 | 108 | 96 | 50 | 46 |
| 46 | 121 | 93 | 46 | 47 |
| 47 | 124 | 82 | 34 | 48 |
| 48 | 175 | 77 | 28 | 49 |
| 49 | 206 | 74 | 24 | 50 |
| 50 | 209 | 69 | 18 | 51 |

In every row of both tables, the final survivors are **exactly** the
all-zero array and the `k` complete boundary arrays.  For each `k`, two
independent exact C++ programs produce the same first-field match list.  In
the extended range, one uses full-coordinate packed ternary keys and tests
fields in order `163,97,61`; the other uses a different row split, sampled
base-3 keys followed by **full-coordinate** rechecks, and tests the fields
in the independent order `163,61,97`.  Both compare their final arrays with
the expected boundary arrays.  The Python audits directly verify the
listed field matches and all final arrays; for `k=35,...,37` the Python
audit independently exhausts the hidden-row extensions.  The extended
Python audit does not claim the first/two-field lists are exhaustive; the
C++ enumerators certify that.

To finish the cubic theorem, use the one-anchor grouping from
`Erdos672Odd35to37.md`, which works for every `k>=22` and odd prime
exponent.  Writing `T=T_j`, if `j` has four indices to both sides, take
relative pairs `(-4,1),(-2,2),(-1,4)`.  They all have product `-4` and
sums in a nonconstant AP.  Near the left edge use `(9,10),(6,15),(5,18)`,
whose products are 90 and whose sums are `19,21,23`; reflect at the right
edge.  The three positive grouped products form a nonconstant AP and have
the same `ell`th-power class.  Dividing by that class contradicts
Darmon--Merel.  The audits verify the grouping identities and all required
indices.  This gives the theorem, not merely a claim that local points glue.

## 6. Reproduction and remaining question

Run from the project root.  The finite-field C++ certificates require a
C++17 compiler; OpenMP is used for speed.

```sh
python3 Submission/Erdos672UniformOddCheck.py
for k in 35 36 37; do
  for suffix in '' Independent; do
    c++ -O3 -std=c++17 -fopenmp -DTEST_K=$k \
      Submission/Erdos672CubicRows${suffix}.cpp -o /tmp/e672cubic
    OMP_NUM_THREADS=8 /tmp/e672cubic --list > /tmp/e672cubic.out
    grep '^ROW ' /tmp/e672cubic.out | LC_ALL=C sort > /tmp/e672cubic.rows
    LC_ALL=C sort Submission/Erdos672CubicRows$k.txt > /tmp/e672cubic.expected
    diff -u /tmp/e672cubic.expected /tmp/e672cubic.rows
  done
  python3 Submission/Erdos672CubicRowsAudit.py "$k"
done
for k in 38 39 40 41 42 43 44 45 46 47 48 49 50; do
  for suffix in '' Independent; do
    c++ -O3 -std=c++17 -fopenmp -DTEST_K=$k \
      Submission/Erdos672CubicExtended${suffix}.cpp -o /tmp/e672cubic
    OMP_NUM_THREADS=8 /tmp/e672cubic --list > /tmp/e672cubic.out
    grep -E '^(ROW|FINAL) ' /tmp/e672cubic.out | LC_ALL=C sort > /tmp/e672cubic.rows
    grep -E '^(ROW|FINAL) ' Submission/Erdos672CubicExtended$k.txt | LC_ALL=C sort > /tmp/e672cubic.expected
    diff -u /tmp/e672cubic.expected /tmp/e672cubic.rows
  done
  python3 Submission/Erdos672CubicExtendedAudit.py "$k"
done
```

In particular, it remains open **in this investigation** whether, for
*every* `k>=35`, odd prime `ell`, and mixed row array, **some** prime
`Q<=B(k,ell)` fails the character condition.  A negative answer would be a
countermodel to this particular local-rigidity strategy, not automatically a
counterexample to Erdős 672; a positive answer would still need a uniform
proof.  The saturation theorem shows why choosing arbitrary large
Chebotarev primes, or treating character weights alone as independent code
coordinates, cannot establish it.

`Submission/Spec.lean` was not modified; its SHA-256 remains
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
