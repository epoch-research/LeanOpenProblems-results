# Mixed-anchor search: ramified exponents 43 and 71, and cubic lengths 51–70

## Status and scope

**No everywhere-locally-soluble mixed-anchor profile at any `k>=35` was found.**
This is a reasoned failure of the construction attempt, **not** a proof of
uniform local rigidity and not a positive global counterexample to Erdős 672.
In particular, none of the finite-cutoff profiles in §2 is an adelic model:
each fails at the explicitly identified first split prime.

The concrete new checks are:

* At `(k,ell)=(35,43),(36,43),(37,43),(35,71)`, the only permitted profiles
  with points at all places are the all-zero profile and the `k` complete
  boundary profiles. The ramified-place enumeration is computer-assisted,
  separately implemented twice; the last invisible row is eliminated by a
  short exact field argument.
* For every `51<=k<=70`, **no mixed permitted cubic profile has primitive
  local points at the three places 7, 13, and 19**. The ordinary CNF and a
  DRAT unsatisfiability proof for each length were checked by `drat-trim`;
  a separate program replays and checks every generated clause. In
  particular, no mixed cubic all-place model exists at those lengths. The
  three tests are only necessary local conditions, not assumed sufficient.
* Three explicitly described mixed profiles, valid for **every** `k>=35`,
  pass all finite places below respectively 173, 569 and 823, and have a
  positive real point. They fail, respectively, at 173, 569 and 823. The
  first is displayed as a complete coefficient tuple in §2. This makes the
  difference between a finite-place near miss and an actual adelic model
  explicit.

The SAT result and ramified enumerations are not Lean proofs. `Spec.lean`
was not edited. Standard arithmetic and the exact logical reduction, as
well as the trust boundary of the executable certificates, are stated below.

## 1. Profiles and local normalization

For `p<k`, let

\[
R_\ell(p,j)_i=\begin{cases}
 v_p(|i-j|)\pmod\ell,&i\ne j,\\
 -\sum_{h\ne j}v_p(|h-j|)\pmod\ell,&i=j.
\end{cases}
\]

A **permitted profile** is a tuple of positive `ell`-power-free integers
`a_i` supported on primes `<k`, such that each valuation row is either
zero or `R_ell(p,j)` for some `j`. Its coefficient product is automatically
an `ell`th power. A common anchor means an index `j` such that **every**
row is zero or `R_ell(p,j)`; a profile is mixed if no such `j` exists.
Rows with multiple possible centers and rows which happen to be zero are
compared as vectors, not by their chosen labels.

Primitive `q`-adic solubility means `n,d in Z_q` not both divisible by `q`
and `n+i*d=a_i*x_i^ell` for all `i`, with `x_i in Q_q`. The constructed
local points below have nonzero `d` and nonzero roots. The real condition is
imposed separately; it does not assert a common rational point.

For odd `ell`, the zero and every **complete boundary** profile, whose rows
are all `R_ell(p,j)` for one `j`, genuinely have nonboundary local points
at every finite prime and a positive real point. For the boundary profile,
write its center coefficient as `a_j`, take `d=1` and
`n=-j+a_j*q^(ell*N)`. At `i!=j`, `(i-j)/a_i` is a signed rational `ell`th
power, and a sufficiently small perturbation is an `ell`th power in `Q_q`;
for `i=j`, the root is `q^N`. At the real place take `n=d=1`. The zero
profile is similar, with `n=1,d=q^N`.

## 2. Explicit mixed profiles that pass long initial windows, but fail

### A fully specified example

Take `k=35`, `ell=43`, and

\[
 a_0=\prod_{\substack{p<35\\p\ne19}}p^{43-v_p(34!)}
 =2^{11}3^{28}5^{36}7^{39}11^{40}13^{41}17^{41}23^{42}29^{42}31^{42},
\]
\[
 a_1=19^{42},\qquad a_{19}=1,\qquad a_{20}=380,\qquad
 a_i=i\quad(2\le i\le34,\ i\ne19,20).
\]

All `a_i` are positive and 43-power-free, use only primes `<35`, and

\[
 \prod_{i=0}^{34}a_i=(200560490130)^{43}.                 \tag{1}
\]

The 19-row is `R_43(19,1)` and every other row is `R_43(p,0)`. The 23-row
has unique anchor 0, whereas the 19-row has unique anchor 1, so the profile
is genuinely mixed. The usual pairwise divisibilities
`gcd(a_i,a_h) | |i-h|` also hold.

It has a primitive nonboundary point at **every prime `q<173`**, and a
positive real point. Indeed

\[
 19^{42}\equiv1\pmod{43^2}, \qquad
 2\cdot43+1=87=3\cdot29, \qquad 4\cdot43+1=173\text{ is prime}.
\]

Thus 19 is a 43rd power in `Q_43`, so the tuple transfers the local point
of the complete boundary profile at 0. At any `q<173`, `q!=43`, one has
`43∤q-1`; the 43rd-power map is an automorphism of `Z_q^*`. For a zero
q-row choose `n=1,d=q`; otherwise choose its center `j`, an `E` larger than
every `v_q(i-j)` with `E` congruent to the center row entry modulo 43, and
`n=-j+q^E,d=1`. All the prescribed valuation residues match, and the unit
parts have 43rd roots. This includes `q=2`. At the real place take
`n=d=1`.

However, **the fixed-coefficient equations have no primitive `Q_173` point**.
Let `H=(F_173^*)^43`, of size 4. At indices `2,...,7`, the coefficients
are `2,...,7`, and at 19 the coefficient is 1. If `173|d`, the six distinct
numbers 2 through 7 would lie in a single coset of `H`, impossible. If
`d` is a unit and `z=-n/d mod 173` is nonzero, then
`i -> (i-z)/i` is injective. At most one of the six indices is omitted,
so five distinct images would have to lie in one size-4 coset, impossible.
Thus `z=0`, and the first six equations force `chi(d)=1`, where
`chi(u)=u^4`. Index 19 then forces `chi(19)=1`, contrary to

\[
 19^4\equiv52\not\equiv1\pmod{173}.                        \tag{2}
\]

This is the **first** bad finite place. The finite-place points, and the
separate positive real point, do not make a global point or an all-place
model.

### A uniform family and two additional exponents

For any `k>=35`, define the rows by

\[
 R_\ell(p_0,1)\text{ at }p_0,\qquad R_\ell(p,0)\text{ for }p<k,\ p\ne p_0.
\]

Each of the following three choices has the displayed first bad place:

| `ell` | `p_0` | first split `Q` | `m=(Q-1)/ell` | `p_0^m mod Q` | unmodified indices `S` |
|---:|---:|---:|---:|---:|:---|
| 43 | 19 | 173 | 4 | 52 | 2,3,4,5,6,7 |
| 71 | 11 | 569 | 8 | 80 | 2,3,4,5,6,7,8,9,10,13 |
| 137 | 19 | 823 | 6 | 732 | 2,3,4,5,6,7,8,9 |

Here `p_0^(ell-1)=1 mod ell^2`, the listed `Q` is prime, and all smaller
possible split primes are composite. The same nonsplit/ramified argument
proves solubility at every finite `q<Q`; `n=d=1` works over the reals.
For each row in the table the coefficients at `S` are the indices
**themselves**, and `a_{p_0}=1`, for every `k>=35`. Since `|S|=m+2`, the
argument above, with `|H|=m`, proves failure at `Q`. Thus none is all-place.

They are mixed at every stated length: a prime `r` with `k/2<r<k` and
`r!=p_0` has the directed two-point row `R_ell(r,0)`, whose unique anchor
is 0 for odd `ell`; the defective row differs from `R_ell(p_0,0)` at
index `p_0+1`. For `35<=k<=37` take `r=23`; for larger `k`, Bertrand's
postulate gives a suitable prime. At `k=35`, all three products are the
`ell`th power of `200560490130`. Exact arithmetic, the ramified point, the
pairwise gcds, and the first-bad-field tests are checked by
`Erdos672MixedProfilesCheck.py`.

## 3. The ramified 43- and 71-adic classifications

For a unit at the odd prime `ell`, put

\[
 F_\ell(u)=\frac{u^{\ell-1}-1}{\ell}\pmod\ell.
\]

It is additive under multiplication, and its kernel is the `ell`th powers
of `Z_ell^*`. For `ell=43`, among the primes `<35` only 19 has
`F_43(p)=0`; the same prime list applies at `k=36,37`. For `ell=71` at
`k=35`, only 11 is invisible. In each case ignore the invisible row and
exhaust the ten other rows.

Because `k<ell`, every coefficient is an ell-adic unit. In an ell-adic
solution with `d` a unit, write `z=-n/d mod ell`.

* If `z=j<k`, the `j`th term is divisible by `ell`, hence its valuation is
  at least `ell`; therefore `n/d=-j mod ell^2`. For all `i,h!=j`, the
  necessary unit equations are
  \[
   F_\ell(a_i)-F_\ell(a_h)=F_\ell(i-j)-F_\ell(h-j).       \tag{3}
  \]
* If `z>=k`, write `n/d=-z+ell*u`. With arbitrary `c,u in F_ell`,
  \[
   F_\ell(a_i)=c+F_\ell(i-z)-u/(i-z).                     \tag{4}
  \]
* If `ell|d`, the necessary equations have the form
  `F_ell(a_i)=c-u*i`.

The two programs use different five/five prime splits and different sets of
15 sampled independent differences, and finally check **all** coordinates.
For `ell=43` they use 7-bit and 8-bit packed arithmetic, respectively; for
`ell=71` both use 8-bit packing. The second checks the final hits by
multiplicative unit equations modulo `ell^2`. The full-coordinate results
are:

| `ell` | `k` | branch samples, primary / independent | branch profiles | nonbranch finite profiles | infinity profiles |
|---:|---:|---:|---:|---:|---:|
| 43 | 35 | 97,440 / 93,900 | 35 | 0 | 1 |
| 43 | 36 | 464,645 / 787,252 | 36 | 0 | 1 |
| 43 | 37 | 1,510,003 / 2,960,187 | 37 | 0 | 1 |
| 71 | 35 | 187,265 / 139,627 | 35 | 0 | 1 |

The infinity profile is zero; the branch profile at `j` is exactly the
projection of the complete boundary profile at `j`. The primary search
splits have respectively 15,163,200/15,116,544, 20,514,465/20,615,771,
27,051,896/27,106,768, and 13,899,600/15,116,544 combinations. The
independent outputs list the same actual projected row vectors.

It remains to restore the invisible prime `p_0`. For ell=43 use
`(p_0,Q,m)=(19,173,4)`; for ell=71 use `(11,569,8)`. In both cases
`Q>k`, `p_0^m !=1 mod Q`, and `H=(F_Q^*)^ell` has size `m`. Each permitted
`p_0` row has support at most `s=2` (43 case) or `s=4` (71 case).

* If the other rows are zero, any nonzero `p_0` row leaves at least
  `k-s-1>m` nonbranch indices with coefficient character 1. They cannot
  all be in one `H` coset if `d` is a unit. If `Q|d`, the character at a
  nonzero row entry differs from that at a zero entry. Thus the `p_0` row
  is zero.
* If the other rows are complete at `j`, let `D` be the difference of the
  `p_0` row from `R(p_0,j)`. Its support has size at most `2s`. Outside it
  and `j`, the coefficient character equals `chi(i-j)`. If `Q|d`, more
  than `m` distinct `i-j` would lie in a single `H` coset. If `d` is a
  unit with `z=-n/d !=j`, the injective map
  `i -> (i-z)/(i-j)` gives more than `m` images in one coset, even after
  omitting a branch index: the count is at least `k-2s-2>m`. Thus `z=j`.
  An unaffected index forces `chi(d)=1`, and every noncenter index forces
  `D_i=0`, since `chi(p_0)` has prime order `ell`. The row sum then forces
  `D_j=0` as well.

Consequently only the full boundary and zero profiles survive both places.
The local constructions in §1 prove that all these survivors are actually
soluble at every place. This establishes the stated finite classifications,
but says nothing about an arbitrary `ell>31` or an arbitrary length.

### A larger ramified test that remains inconclusive

At `k=51, ell=43`, a CP-SAT search imposed the full stripped-unit necessary
conditions at 43 and all projective character possibilities at 173. After
240 seconds it returned **UNKNOWN**, not SAT or UNSAT; this does not rule out
an all-place mixed profile. A separate exact restricted search held the
43-row at a zero or complete-boundary baseline and required the 43-unit
character difference from that baseline to vanish. It considered up to two
visible row defects, and arbitrary rows at the 43-invisible prime 19. There
were no cancelling pairs of visible defects, and all 2,550 resulting mixed
one-invisible-row cases failed at 173. This is only a restricted family,
not an exhaustive search at `(51,43)`. The exploratory sources and logs
are `Erdos672Mixed43LargerSearch.py/.log` and
`Erdos672Mixed43TwoDefect.py/.log`; both require SymPy, the first also
requires OR-Tools, and a timeout is not a certificate.

## 4. Cubic mixed profiles at lengths 51 through 70

For `q in {7,13,19}`, fix a cubic character with additive discrete log
`log_q: F_q^* -> F_3`. Given a row profile, set

\[
 H_{q,i}=\sum_{p<k,\ p\ne q}\log_q(p)\,R_p(i)\in F_3.
\]

Every primitive q-adic solution must satisfy one of the following, with an
independent choice at each `q`:

* If `q|d`, the q-row is zero and all `H_{q,i}` are equal.
* If `q∤d`, choose `z=-n/d mod q` and `c in F_3`. The q-row is supported
  in the **whole** branch residue class `i=z mod q`; for every other index,
  `H_{q,i}=c+log_q(i-z)`. A zero q-row cannot occur when that residue class
  has two indices: the two divisible terms would each have valuation at
  least 3, while their difference has q-valuation exactly 1.

The CNF chooses one of the **distinct actual row vectors** at every prime,
uses ternary one-hot modular-addition gates for the `H` vectors, and
includes the preceding disjunctions. For each candidate anchor `j`, a
clause requires at least one selected row not in `{zero,R_3(p,j)}`. Hence
any mixed profile locally soluble at the three places gives a satisfying
assignment. All these CNFs are UNSAT for `51<=k<=70`.

For each length a binary DRAT proof was produced with Kissat and independently
accepted by `drat-trim` (`s VERIFIED`); the exact source CNF was also
replayed clause-for-clause by `Erdos672MixedCubicAudit.py`, using direct
finite-field computations. Separately, 4,120 fixed-profile SAT-assumption
checks matched an independent evaluation of the three local predicates,
including boundary profiles and random one- to four-row perturbations. The
CNFs range from 8,455 variables / 75,778 clauses at `k=51` to 14,848 /
163,523 at `k=70`. This is a computer-assisted finite certificate, not a
formal Lean theorem and not a uniform conclusion for all lengths.

As an optional global consequence, a positive primitive cube-product AP in
this range would have such a permitted profile: all large-prime kernel rows
vanish, and the standard maximal-valuation argument gives centered rows.
Thus it must have a common anchor. If both sides of the anchor have at
least four indices, the offset pairs `(-4,1),(-2,2),(-1,4)` have equal
products and sums in AP; near an endpoint use `(9,10),(6,15),(5,18)` or
reflect. Their three positive term-pair products form a nonconstant AP and
have the same cubic class. Dividing by that class gives three distinct
positive rational cubes in AP, contrary to the classical Fermat theorem.
This consequence uses that external theorem. It is a finite cubic exclusion,
not a solution of `Spec.lean` for arbitrary `k,ell`.

## 5. Reproduction and verification boundary

From the project root:

```sh
python3 Submission/Erdos672MixedProfilesCheck.py

# Two independent ramified enumerators, for each of the three ell=43 lengths.
for k in 35 36 37; do
  c++ -O3 -std=c++17 -fopenmp -DTEST_K=$k Submission/Erdos672MixedRamified43.cpp -o /tmp/r43a
  c++ -O3 -std=c++17 -fopenmp -DTEST_K=$k Submission/Erdos672MixedRamified43Independent.cpp -o /tmp/r43b
  OMP_NUM_THREADS=8 /tmp/r43a --list > /tmp/r43a.out
  OMP_NUM_THREADS=8 /tmp/r43b --list > /tmp/r43b.out
  diff -u <(grep '^RECORD' /tmp/r43a.out) <(grep '^RECORD' /tmp/r43b.out)
done
c++ -O3 -std=c++17 -fopenmp Submission/Erdos672MixedRamified71.cpp -o /tmp/r71a
c++ -O3 -std=c++17 -fopenmp Submission/Erdos672MixedRamified71Independent.cpp -o /tmp/r71b
OMP_NUM_THREADS=8 /tmp/r71a --list > /tmp/r71a.out
OMP_NUM_THREADS=8 /tmp/r71b --list > /tmp/r71b.out
diff -u <(grep '^RECORD' /tmp/r71a.out) <(grep '^RECORD' /tmp/r71b.out)

# Stored certificates in this workspace; verify both hashes and proofs.
cd /workspace/erdos672_mixed_search/adaptive
sha256sum -c /workspace/leanproject/Submission/Erdos672MixedCubicCertificates.sha256
python3 /workspace/leanproject/Submission/Erdos672MixedCubicAudit.py --directory "$PWD"
for k in $(seq 51 70); do
  drat-trim "k${k}_A.cnf" "k${k}_A.drat" > "/tmp/e672_drat_${k}.log"
  tr '\r' '\n' < "/tmp/e672_drat_${k}.log" | grep -Fx 's VERIFIED'
done
```

To regenerate any cubic instance without `sympy`, run

```sh
python3 Submission/Erdos672MixedCubicCNF.py --k 51 --qs 7,13,19 --out /tmp/k51.cnf
kissat /tmp/k51.cnf /tmp/k51.drat  # UNSAT exit status is 20
drat-trim /tmp/k51.cnf /tmp/k51.drat
```

The 20 regenerated CNFs were compared byte-for-byte with the checked
instances. The optional `python3 Submission/Erdos672MixedCubicSamples.py`
repeats the independent fixed-profile comparisons and requires PySAT and
SymPy. `Erdos672MixedCubicAuditResults.txt`,
`Erdos672MixedCubicDRATResults.txt`, and the SHA-256 manifest preserve the
summary and exact inputs. Raw CNF/DRAT pairs occupy about 677 MB under the
workspace path above. The four C++ searches check all sampled joins against
all indices and compare their final output to the expected projected
profiles. The source `Submission/Spec.lean` still has SHA-256
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
