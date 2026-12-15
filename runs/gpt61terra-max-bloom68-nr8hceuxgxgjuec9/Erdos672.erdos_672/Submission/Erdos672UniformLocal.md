# Uniform local square-row rigidity and the remaining mixed-profile gap

## Status

This investigation **does not prove unrestricted Erdős 672** and does not
produce an everywhere-local mixed profile at a length at least 35.  It gives:

1. an elementary, uniform **common-anchor** classification for square rows,
   valid for every `k >= 4`, using local places below `k`;
2. a separate uniform exclusion of a visible one-row displacement for any
   exponent at an appropriate split coefficient prime;
3. explicit square-character cancellation and finite-cutoff countermodels,
   including a mixed profile soluble at every prime below 6,581,334,029 but
   failing exactly at that prime.

The missing step is the genuinely mixed, independently centered case.  The
square common-anchor theorem is a mathematical proof; its translation
from p-adic equations and Legendre symbols has **not** been formalized in
Lean.  `Erdos672UniformLocal.lean` kernel-checks its abstract label-induction
core, with the local/character inputs as explicit hypotheses, plus the
finite-field square ratio and mod-8 and mod-9 arithmetic.  `Spec.lean` is
unchanged and not used.

## 1. Definitions

Let `ell` be a prime (or, where explicitly stated, any integer at least 2).
For a prime `p<k` define the balanced row in `Z/ell Z` by

\[
 R_\ell(p,j)_i=\begin{cases}
 v_p(|i-j|),&i\ne j,\\
 -\sum_{h\ne j}v_p(|h-j|),&i=j.
 \end{cases}
\]

A permitted profile consists of positive `ell`-power-free coefficients
`a_i`, supported on primes `<k`, whose `p`-row is either zero or one
`R_ell(p,j_p)`.  A **common anchor** is a `j` for which each row is zero or
`R_ell(p,j)`; a zero row and a row with several possible centers must be
handled literally, not treated as having a unique selected center.

At `q`, a primitive local point means `n,d in Z_q`, not both divisible by
`q`, and `x_i in Q_q` satisfy `n+i*d=a_i*x_i^ell`.  For the profiles here,
the `x_i` are automatically integral.  Local pairs can vary with `q`.

## 2. Uniform common-anchor theorem for squares

> **Theorem.** For every `k>=4`, a permitted square profile with a common
> anchor and primitive local points at every prime `q<k` is exactly one of:
>
> * every row zero;
> * every row `R_2(p,0)`;
> * every row `R_2(p,k-1)`.
>
> Conversely, these three profiles have primitive, nonboundary local points
> at every finite prime and a positive real point.

The theorem includes all mixtures of zero and nonzero rows at a common
anchor.  It does **not** assert that arbitrary permitted profiles have a
common anchor.

### Proof: a character-label induction

Fix a common anchor `j`.  Let

\[
 L=\max(j,k-1-j),
\]

and choose a sign `sigma` such that `j+sigma*t` is an index for every
`0<=t<=L`.  For a prime `p<=L`, the row `R_2(p,j)` is nonzero, since it has
entry 1 at distance `p`.  Call it **active** if the actual row is this
row; otherwise call it inactive.  A prime `p>L` has `R_2(p,j)=0`, so it
cannot affect the profile.  The off-center coefficients give the crucial
identities

\[
 a_{j+\sigma}=1,\qquad
 a_{j+\sigma p}=\begin{cases}p,&p\text{ active},\\1,&p\text{ inactive}.
 \end{cases}                                                   \tag{1}
\]

First let `p<=L` be active and odd.  At a primitive `p`-adic point,
`T_{j+sigma*p}` is divisible by `p`, so `p` does not divide `d`, and
`T_j=n+jd` is divisible by `p`.  For an inactive prime `r<=L`, `r!=p`,
(1) makes both `T_{j+sigma}` and `T_{j+sigma*r}` `p`-adic unit squares.
Their ratio is `r mod p`.  Thus

\[
 p\text{ active},\quad r\text{ inactive},\quad p\text{ odd}
 \quad\Longrightarrow\quad \left(\frac r p\right)=1.          \tag{2}
\]

If 2 is active, `T_{j+sigma*2}=2x^2` is even; primitivity makes `d` odd and
`T_j` even.  For an inactive odd prime `r<=L`, both terms at offsets 1 and
`r` are odd squares.  They are 1 modulo 8, and their difference is
`sigma*(r-1)*d`.  Hence

\[
 2\text{ active},\quad r\text{ inactive}\quad\Longrightarrow\quad
 r\equiv1\pmod 8.                                              \tag{3}
\]

Every odd prime `p` has a **smaller prime** `r<p` with `(r/p)=-1`: take a
nonresidue integer in `1,...,p-1` and a prime factor with nonresidue
character.  If the active set were nonempty but did not contain 2, its least
member `p` would be odd.  The smaller nonresidue `r` would be inactive,
contradicting (2).

Now suppose 2 is active and some prime at most `L` is inactive.  Let `p` be
the least inactive prime.  By (3), `p=1 mod 8`.  Choose a smaller prime
`r<p` with `(r/p)=-1`.  Since `(2/p)=1`, this `r` is odd; by minimality it
is active.  Applying (2) at `r` says `(p/r)=1`.  Quadratic reciprocity,
using `p=1 mod 4`, instead gives

\[
 \left(\frac p r\right)=\left(\frac r p\right)=-1,
\]

a contradiction.  Consequently either no prime `p<=L` is active, or all
are active.  Since rows at `p>L` are zero, the **entire** profile is
respectively zero or the complete distance profile at `j`.  Only local
points at active coefficient primes were used in this part.

### Interior complete profiles fail at 3

If `j` is interior and `k>=4`, one side of `j` has length at least 2 and the
other has length at least 1.  Thus there are indices three apart with
coefficients `1` and `2`: either `j-1,j+2` or `j-2,j+1`.  In either order,
their equations imply, for primitive `N,D in Z_3`,

\[
 X^2=N,\qquad 2Y^2=N+3D
\]

(up to exchanging the two indices and replacing `D` by `-D`).  Modulo 3,
`X^2=2Y^2` forces `3|X,Y`; consequently `3|N` and `9|3D`, so `3|D` as
well, contradicting primitivity.  This applies even at `k=4,5`, when the
3-row at an interior anchor can be zero.  Its exact modulo-9 shadow is
`Erdos672UniformLocal.mod9_obstruction`.

Finally, all three stated profiles really are locally soluble.  For the
zero profile take `n=1,d=q^N` with `N` large.  For the left endpoint write
`a_0=sf((k-1)!)`, `a_i=sf(i)` for `i>0`, and choose
`n=a_0*q^(2N), d=1`.  The index-zero root is `q^N`; for `i>0`,
`i/a_i` is a rational square and `1+n/i` is a `q`-adic square for large
`N`, including `q=2`.  Reflect for the right endpoint.  At the real place
`n=d=1` gives positive roots.  All local roots can be chosen nonzero. QED.

### Global consequence, conditional only on a common anchor

If a positive primitive square-product progression has a common row anchor
and `k>=13`, it is impossible.  For the zero array four terms are squares
in AP.  For the left endpoint, `T_r/r` is a rational square at
`r=12,6,4,3`; these four values have common difference `n/12`.  Fermat's
four-squares theorem forces `n=0`.  Reflect for the right endpoint.
`Erdos672Reciprocal.lean` proves this reciprocal deduction.  The result
also applies to any even exponent after projecting its rows and equations to
squareclasses.  It does not rule out mixed square or odd-power rows.

## 3. A uniform mixed one-defect obstruction

This is independent of the common-anchor theorem.

> Let `ell>=2`, let `p>=5` be prime with `ell | p-1`, and let `k>p`.
> Use `R_ell(r,0)` for every `r!=p` and `R_ell(p,s)` at `p`.  If the
> latter row is nonzero and `p` does not divide `s`, the fixed-coefficient
> equations have no primitive `Q_p` point.

Indeed, the nonzero `p`-row forces `p|T_s` and `p` not to divide `d`.
Put `chi(x)=x^((p-1)/ell)`.  For `1<=i<p` with `i!=s mod p`, the
`p`-row is zero at `i` and all other rows are complete at 0.  Thus
`chi(a_i)=chi(i)`, whereas the local equations require

\[
 \chi\!\left(\frac{i}{i-s}\right)=\chi(d).                  \tag{4}
\]

As `i` ranges over `F_p^*` excluding `s`, the ratio covers
`F_p^*` excluding 1.  A fiber of `chi` has `(p-1)/ell` elements, strictly
less than `p-2`, so (4) cannot hold.  This treats all nonzero shifts modulo
`p`, not just shift 1, and does not assume `k>=2p`.  For `ell=2`, it applies
to every odd `p>=5`.

There is also a **periodic deep-shift extension**.  Keep all the hypotheses
and row choices above except allow `p | s`; put `a=v_p(s)>=1` and suppose

\[
 \max(s,k-1-s)\ge p^{a+1}.                                   \tag{4a}
\]

Then there is again no primitive `Q_p` point.  In particular, (4a) holds if
`k>=2*p^(a+1)`.  Choose one side of `s` of length at least `p^(a+1)`, and
write `i_t=s+sigma*p^t` for `1<=t<=a+1`.  The row at `i_1` forces `d` to
be a unit and `z=-n/d` to satisfy `z=s mod p`.  Inductively, if
`z=s mod p^(t-1)`, then `T_{i_t}` is divisible by `p^(t-1)`, whereas its
valuation is `t mod ell` by its row.  It must therefore be divisible by
`p^t` (also if the term is zero).  Hence `z=s mod p^t`, and finally
`z=s mod p^(a+1)`.

Put `b=s/p^a mod p`, which is nonzero, and consider the indices
`i=p^a*u`, `u in F_p^*` other than `b`, represented by `1<=u<p`.
They are all below `k`, different from `s`, and have
`v_p(T_i)=a=v_p(i-s)`.  If `e=a mod ell` and `a_i=p^e U_i` with `U_i` a
unit, the other complete rows give `chi(U_i)=chi(u)`.  Dividing the
local equation by `p^a` and removing the corresponding power from `x_i`
gives

\[
 \chi\!\left(\frac{u}{u-b}\right)=\chi(d).
\]

The same field-map argument gives a contradiction.  This extension uses
actual repeated `p`-adic branch indices, not merely the field residues
outside one branch.  It still leaves shifts with a deep `p`-power relative
to both sides of the interval, zero rows, nonsplit primes, and cancellation
from other defective rows.

The depth restriction is substantive.  For `k=38, ell=3`, take
`R_3(37,37)` at 37 and `R_3(r,0)` at every other `r<38`.  This profile is
mixed: its 37-row has unique anchor 37 and its 31-row has unique anchor 0.
It nevertheless has a full primitive `Q_37` point with `(n,d)=(1332,1)`.
For `1<=i<=36`, the coefficient is the cube-free part of `i`, so
`(1332+i)/a_i` is a cube modulo 37 and lifts.  At `i=37`, both the term
and coefficient equal `37^2`; at `i=0`, the coefficient is
`37*14325962878898580`, and the resulting unit ratio is a cube modulo 37.
The profile fails at 7 instead: the 7-row forces `7|n`, and the equations
at indices 2 and 37 require different cubic characters of `d`, since
`a_2=2`, `a_37=37^2`, and `2` is a noncube modulo 7.  Thus one cannot
extend the one-defect obstruction to all shifts by testing the defect
prime alone.

## 4. Visible rows really can cancel

At `k=39`, `ell=2`, take exactly these four nonzero rows:

\[
 R_2(29,0),\quad R_2(23,6),\quad R_2(37,0),\quad R_2(31,6).
\]

Each is an edge between the two indicated endpoints in the cycle
`0--29--6--37--0`.  The profile is mixed.  Its only nonunit coefficients
are

\[
 a_0=1073,\quad a_6=713,\quad a_{29}=667,\quad a_{37}=1147,
 \qquad \prod_i a_i=765049^2.
\]

At `Q=61` in `(k,2k)`, **all four active primes are quadratic
nonresidues**, but their row vectors cancel: every `a_i` is a square mod
61.  In fact `n=1,d=61` gives a full primitive 61-adic point by Hensel.
This is not an all-place model: the 3-row is zero, which forces `3|d`
when `k>=6`; then the 3-unit characters of `a_0=1073` and `a_1=1` would
have to agree, but they are opposite.  Thus even visibility of all active
rows at a field does not preclude exact cancellation.

There is also an explicit **uniform** two-place countermodel.  For every
`k>=75`, take `R_2(73,1)` at 73 and `R_2(p,0)` otherwise.  It is mixed:
choose a prime `k/2<r<k` different from 73.  Such an `r` exists by
Bertrand except possibly for `75<=k<=146`, where 71 works through `k=141`
and 79 works for `142<=k<=146`.  The `r`-row permits only anchors 0 and
`r`, and the nonzero 2-row excludes odd anchor `r`; the 73-row excludes 0
at index 74.  Since 73 is a square in both `Q_2` and `Q_3`, the full
primitive equations are locally soluble at both places for every `k`.

The family fails at 5: the 5-row forces `5|n` and `5` not to divide `d`;
indices 2 and 74 have coefficients `2` and `5402=2*37*73`.  Their unit
characters respectively require `(d/5)=1` and `(d/5)=-1`.  At `k=110`,
the full 2- and 3-adic witnesses `(n,d)=(1024,1)` and `(486,1)` are also
independently verified by
`/workspace/erdos672_k110_sat/verify_witnesses.py`.  Thus even complete
2- and 3-adic tests cannot force mixed rigidity uniformly.

## 5. Nonsplit places and finite-cutoff countermodels

### Every nonsplit place is automatically soluble

Let `ell` be any prime, and `q!=ell` with `ell` not dividing `q-1`.  **Every**
permitted profile has a primitive `Q_q` point with nonzero terms.  For a
zero `q`-row, or for `q>=k`, take `n=1,d=q`.  Otherwise take a center `j`
and choose `E` larger than every `v_q(|i-j|)` and congruent modulo `ell` to
the center row entry.  Set

\[
 n=-j+q^E,\qquad d=1.
\]

The valuation of each `(n+i*d)/a_i` is then a multiple of `ell`.  The
`ell`-power map is an automorphism of `Z_q^*`: it is bijective on
`F_q^*` because `gcd(ell,q-1)=1`, and Hensel applies because `q!=ell`.
Thus the roots exist.  In particular, for an odd prime `ell`, **all
primes `q<ell` are automatic**.  If `ell>2k`, every field in `(k,2k)` and
all places `q<k` are automatic for every profile; the ramified place
`ell` and split places `q=1 mod ell` are the only possible obstructions.

### No fixed finite list works, including for squares

For **any** prime exponent `ell` and finite set of primes `S`, there are
mixed permitted profiles, for every sufficiently large `k`, with full
primitive local points at all primes in `S` and a positive real point.
Choose a prime `g>max(S union {2})` satisfying

\[
 g\equiv1\pmod{8\ell^3\prod_{q\in S}q}
\]

by Dirichlet, and take `R_ell(g,1)` at `g`, with `R_ell(p,0)` at all
other `p<k`.  The ratios to the complete left endpoint coefficients are
powers of `g`, which are `ell`th powers at every `q in S`; transfer the
endpoint's local points.  For `k>=4g+1`, choose a Bertrand prime
`k/2<r<k`, so `r>g`.  If `ell` is odd, the row `R_ell(r,0)` has unique
anchor 0.  If `ell=2`, its possible anchors are `{0,r}`, but the nonzero
2-row `R_2(2,0)` has only even support while `R_2(2,r)` has only odd
support, excluding `r`.  Anchor 0 is excluded by the `g`-row at `g+1`.
Hence the profile is genuinely mixed in both cases.  CRT and local
openness even allow one positive integer `n` with `d=1` for all finitely
many local tests.  This is **not** an everywhere-local counterexample:
`ell | g-1`, so the one-defect lemma in Section 3 shows that it fails
at `g` itself.

### A concrete very large cutoff, with its first failure proved

For every `k>=35` choose the fixed exponent and split prime

\[
 \ell=1645333507,\qquad Q=6581334029=4\ell+1.
\]

Both are prime, `2ell+1=3290667015` is divisible by 5, and

\[
 5^{\ell-1}\equiv1\pmod{\ell^2}.                             \tag{5}
\]

Choose `R_ell(5,1)` at 5 and `R_ell(p,0)` at every other prime `p<k`.
The profile is mixed by the same Bertrand argument.  Every prime `q<Q`
except `ell` is nonsplit: an odd split prime below `4ell+1` would have to
be `2ell+1`, which is composite.  All these nonsplit places are locally
soluble by the preceding lemma.  At `q=ell`, (5) says 5 is an `ell`th
power in `Q_ell`; the profile differs from the complete endpoint only by
powers of 5, so it is locally soluble there too.  The profile also has a
positive real point.

Nevertheless it **fails at `Q`**, independently of `k`: at indices
`3,4,5`, its coefficients are `(3,4,1)`.  A primitive solution would give

\[
 3u-8v+w=0\pmod Q,
\]

where `u,v,w` are fourth roots of unity or zero, with at most one zero.
Lift the fourth roots through a square root of `-1` in `F_Q` to
`{+1,-1,+i,-i}` in `Z[i]`.  If the Gaussian integer `H=3u-8v+w` were
nonzero and vanished modulo `Q`, its positive norm would be divisible by
`Q`, but is at most `12^2=144<Q`.  If `H=0` and `v!=0`, complex absolute
values give `8<=3+1`; if `v=0`, both other roots are nonzero and
`|3u|!=|w|`.  Both cases are impossible.  Thus `Q` is the **first bad
finite place** for this profile.

In particular, for every `35<=k<=3290667014`, this mixed profile passes
**all** local tests at `q<k`, all fields in `(k,2k)`, and the ramified
`ell`-adic test, yet is not everywhere locally soluble.  This is an exact
countermodel to inferring uniform rigidity from that prescribed range of
places.  It is not a counterexample to Erdős 672.

More generally, if `Q=m*ell+1` is prime, `Q` does not divide the index step
`h`, and three coefficients at indices `i,i+h,i+2h` are positive integers
`A,B,C` with `2B>A+C` and `A!=C`, then

\[
 Q>(A+2B+C)^{\varphi(m)}
\]

already forbids a primitive `Q`-adic point.  The proof is the same
cyclotomic-norm and triangle-inequality argument, using roots of unity of
order `m`; it can be far smaller than the factorial-height bound for a
whole `k`-row profile.  The example uses `(A,B,C)=(3,4,1)`, `m=4`.

## 6. The k=4 cubic model and the exact remaining barrier

At `k=4, ell=3`, the positive coefficients `(9,4,1,6)` have rows

\[
 R_3(2,1)=(0,2,0,1),\qquad R_3(3,0)=(2,0,0,1),
\]

with no common anchor.  The exact primitive rational point

\[
 n=9,\quad d=-5,\quad (x_i)=(1,1,-1,-1),\quad
 (n+id)=(9,4,-1,-6)
\]

works at every finite place; separately, `n=d=1` gives positive real
cube roots.  It is therefore a genuine **all-place mixed** model, but not
a positive rational AP and not a model at `k>=35`.  Consequently the
unqualified assertion that *all* locally soluble profiles for `k>=4`
have a common anchor is false.  At the safe prime 7, cyclotomic congruences
do not lift to exact equalities without a size bound: the scaled progression
`(-2,3,-6,-36)` is an AP mod 7 but not over the rationals.

For odd `ell`, **complete profiles at interior anchors are also all-place**
for every `k`: for a fixed prime `q` and anchor `j`, choose
`n=-j+a_j*q^(ell*N), d=1` with `N` large.  At `i!=j` the unperturbed
ratio `(i-j)/a_i` is a rational `ell`th power, including its sign, and a
sufficiently small perturbation remains a `q`-adic `ell`th power; the
center has root `q^N`.  At the real place choose `n=d=1`.  For example,
when `k=35` and `j=1`, the 19-row distinguishes this profile from both
endpoint profiles.  Thus an odd-exponent boundary conclusion must allow
interior complete rows, not just endpoints.  They are nevertheless globally
forbidden for `k>=13`: on a side of length at least 6, divide the terms at
signed distances `6,3,2` by those positive distances to obtain three
positive rational `ell`th powers in a nonconstant AP.  This uses the
published Darmon--Merel theorem, not a new Lean axiom; compare
`Erdos672CyclotomicRigidity.md`.

For a general mixed square profile, each active odd prime `q` and each of
its possible centers `j_q` still gives the exact necessary equations

\[
 \chi_q\!\left(\frac{a_i}{i-j_q}\right)
 =\chi_q\!\left(\frac{a_h}{h-j_q}\right)
 \quad(i,h\not\equiv j_q\pmod q),                              \tag{6}
\]

with the local step a unit.  A zero `q`-row forces `q|d` when `k>=2q`;
repeated branch residues must not be treated as a single omitted index.
The common-anchor proof turns the coefficients at prime offsets in (6)
into `1` or that prime.  With independent centers this simplification is
false, and multiple visible rows can cancel as in Section 4.  There is no
proof here that (6), the 2-adic conditions, and the other full local tests
force the anchors to agree.

For fixed `k,ell`, the earlier character-sum argument in
`Erdos672UniformOddSieve.md` shows that every permitted profile is locally
soluble at each split `Q>4k^2 ell^(2(k-1))`; all sufficiently large
nonsplit places are automatic too.  Thus unbounded Chebotarev primes cannot
alone force rigidity: the informative prime must lie in a quantitatively
controlled window.  Fixed-defect isolation has detecting places depending
on the defects; in a general profile their number and size grow and their
characters can cancel.  The k=110 SAT results are finite exact certificates,
not a uniform argument.  The unresolved assertion is whether **every**
mixed profile at `k>=35` fails some full local test, with odd prime
exponents included.

## 7. Reproduction and trust boundary

From the project root:

```sh
lake env lean Submission/Erdos672UniformLocal.lean
python3 Submission/Erdos672UniformLocalCheck.py
python3 Submission/Erdos672LocalRigidityCheck.py
(cd /workspace/erdos672_k110_sat && python3 verify_witnesses.py)
sha256sum Submission/Spec.lean
```

The new Python checker uses deterministic trial division for the two large
primes, exact modular arithmetic, all 112 Gaussian-unit triples, and finite
regressions of the active-place label conditions; finite checks are not
substituted for the uniform proof.  Lean reports no `sorryAx` for the
abstract induction, finite-field ratio, mod-8 spacing, or mod-9 lemma.  It
does **not** formalize the passage from p-adic points to those hypotheses,
the Dirichlet construction, the large-exponent countermodel, or the global
square theorem.  `Spec.lean` retains SHA-256
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
