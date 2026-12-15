# Erdős 672: odd-exponent splitting and a close-power sieve

This is **not** a proof or disproof of the unrestricted specification.  It
produces no counterexample and does not edit `Spec.lean`.  The results below
are new relative to the other submission notes; no claim of novelty in the
literature is made.  In particular, the original `erdos_672` asserts the
existence of a counterexample, whereas its `.disproof` asserts universal
nonexistence.

Throughout, `n,d` are positive integers.  Put

\[
 T_i=n+id>0\quad(0\le i<k),\qquad F_k=\prod_{i=0}^{k-1}T_i,
 \qquad (n,d)=1.
\]

It suffices to study prime exponents: if `F_k` is an odd `l`th power with
`l>1`, it is an `ell`th power for every odd prime `ell | l`.

## Results

**Theorem A, elementary except for exact finite arithmetic.**  Let
`4 <= k <= 43`, `6 | d`, and let `ell` be an odd prime.  If `F_k` is an
`ell`th power, then

\[
 \boxed{\text{some prime }p\mid d\text{ satisfies }p\equiv1\pmod\ell.}
 \tag{1}
\]

No version of Darmon--Merel or Fermat's last theorem is used in Theorem A.
In particular, for **every odd** `l>1`, and every `a,b>=1`,

\[
 \boxed{F_k(n,2^a3^b)\ne q^l\quad(4\le k\le43,\ (n,6)=1).} \tag{2}
\]

More generally (1) excludes every step divisible by 6 all of whose prime
factors are `ell` or are not congruent to 1 modulo `ell`, not only
`2,3`-smooth steps.

**Theorem B, using an external published Diophantine theorem.**  The same
necessary condition (1), and hence (2), also holds for `44 <= k <= 54`.
This extension uses the theorem of **Darmon--Merel** that three distinct
positive `ell`th powers cannot form an AP for odd prime `ell`.  That theorem
is used as a published mathematical input; it is **not** in Mathlib, is not
introduced as a Lean axiom, and the extension is not claimed as a Lean proof.

**Theorem C, a quantitative, unconditional length-35 constraint.**  Suppose
`F_35=q^ell`, `6 | d`, and `ell>=3` is prime.  Define

\[
 \begin{aligned}
 W&=\ell^{\max(0,v_\ell(d)-1)}
   \prod_{\substack{p^a\parallel d\\p\ne\ell,\ p\not\equiv1\ (\bmod\ell)}}p^a,\\
 V&=d/W=\gcd(d,\ell)
   \prod_{\substack{p^a\parallel d\\p\equiv1\ (\bmod\ell)}}p^a.
 \end{aligned}
\]

The products are over prime powers.  Then

\[
 \boxed{\ell^\ell(n+6d)^{\ell-1}<(2V)^\ell,\qquad
       2V>\ell^\ell(3W)^{\ell-1}.}                         \tag{3}
\]

For the first untreated seventh-power length, `W>=6`, so

\[
 \boxed{V\ge 14005264494817,\qquad
        \prod_{p^a\parallel d,\ p\equiv1\ (7)}p^a
              \ge 2000752070689.}                            \tag{4}
\]

The second bound allows for a possible factor 7 in `V`; it is stronger by a
factor of 7 if `7` does not divide `d`.  For example, if 29 is the only
prime congruent to 1 modulo 7 that divides `d`, then `29^9 | d`.  For cubes,
`W>=2`, `V=3P` with `P=prod_{p^a||d,p=1 mod 3}p^a`, and (3) gives
`V>=487`, `P>=163`.  If 7 is the only prime `1 mod 3` dividing `d`, this
forces `7^3 | d`.  These are necessary conditions, not constructions.

`Submission/Erdos672OddHeight.lean` proves the exact root-gap reduction,
the weak height bound, the strict second inequality in (3), and its explicit
cube and seventh-power consequences **when supplied with the close pair and
`W | (y-x)`**.  It uses only `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx` or Darmon--Merel axiom.  The finite sieve and the
prime-order/valuation argument connecting those hypotheses to the original
product are mathematical proofs below, not Lean declarations.

## 1. Prime rows, deletion, and the finite sieve

Write the unique power-free decompositions

\[
 T_i=a_i x_i^\ell,\qquad a_i>0,\quad 0\le v_p(a_i)<\ell.
\]

If a prime divides `d`, it divides no `T_i`.  If a prime `p` divides two
terms, then `p` does not divide `d` and their index difference is a
multiple of `p`.  Consequently every prime `p>=k` divides at most one
term; under `F_k=q^ell` its exponent in that term is a multiple of `ell`.
Similarly, if a prime below `k` happens to divide only one term, its entire
row in the power-free coefficients is zero.

For every `p<k` not dividing `d`, the possible nonzero row is contained in
one index residue class modulo `p` that contains at least two indices.  All
such classes can be represented by

\[
 0\le r_p<\min(p,k-p),\qquad
 C(p,r_p)=\{i:0\le i<k,\ i\equiv r_p\pmod p\}.           \tag{5}
\]

If the actual row is zero, select any class (5) as a harmless **superset**.
This is the prime-anchor/deletion observation used here: the chosen class
contains the whole nonzero row, not just the maximally valued index.  Indices
outside the union of these classes have `a_i=1`, so their actual terms are
integer `ell`th powers.  The converse is not asserted.

Because `6 | d`, primes 2 and 3 are absent.  An exact finite check proves:

* for every `4<=k<=43`, every choice of (5) for all primes `5<=p<k` leaves
  two uncovered indices at distance 1 or 2;
* for `k=35`, there are such indices in the **central window 6,...,28**;
* for `44<=k<=54`, every such choice leaves either a pair at distance 1 or
  2, **or** three indices forming an AP of length 3.

The first two facts are used without a Diophantine theorem.  In the third,
three uncovered terms would be three distinct positive `ell`th powers in AP,
which is where Darmon--Merel is used for Theorem B.

The central check is particularly small and independent of the main
branch-and-bound: for indices `6,...,28`, a 29- or 31-divisible term has no
second companion in the 35-term AP, and cannot carry a nonzero 29- or
31-row.  For `p=5,7,11,13,17,19,23`, the numbers of candidate classes are
respectively `5,7,11,13,17,16,12`.  The Python program directly tests all

\[
 5\cdot7\cdot11\cdot13\cdot17\cdot16\cdot12=16336320
\]

choices with no pruning.  It checks that at least one close pair in the
central window is outside their union.  The independent C++ program checks
all the lengths above by bit masks and a sound pruning rule: a pair, or a
three-AP when enabled, is *forced* if it remains uncovered even after taking
the union of **all** still available residue choices.  Such a pattern
persists under every completion.  At `k=43` the C++ visits 17,378,187 nodes;
at `k=54`, with the three-AP test enabled, it visits 1,537,652,154 nodes.

As a second, independent certificate at the two range boundaries,
`Erdos672OddSatCheck.py` generates the covering formulas for `k=43` and
`k=44`, and also `k=54` with the `--full` option.  `kissat --plain` supplies
RUP proofs, `drat-trim -U` verifies them, and `lrat-check` independently
verifies the resulting LRAT proofs.  The formulas choose exactly one class
per prime and require every forbidden pattern to be hit.  Selecting a class
for an empty actual row only enlarges the model space, so unsatisfiability
is sufficient.

## 2. Why a close pair forces a splitting prime

For **any** positive primitive step `d`, suppose two of its terms are actual
`ell`th powers

\[
 x^\ell=T_i,\qquad y^\ell=T_j,\qquad 1\le h=j-i\le2.
\]

Then `x<y` and `(xy,d)=1`.  In fact `(x,y)=1`: if a prime `r` divided
both roots, then `r^ell | hd`; since `r` is coprime to `d`, this would force
`r^ell | h<=2`, impossible.  Thus the roots are not both even, and
\(\Phi_\ell(y,x)\) is odd: for two odd roots it is a sum of `ell` odd
terms, and for opposite parities only one summand is odd.  Moreover,

\[
 (y-x)\Phi_\ell(y,x)=hd,\qquad
 \Phi_\ell(y,x)=\frac{y^\ell-x^\ell}{y-x}.
\]

The second factor is odd, hence `Phi_ell(y,x) | d`.  Suppose a prime
`p | Phi_ell` does not equal `ell`.  Since `p | d`, neither `x` nor `y` is
divisible by `p`.  If `p | y-x`, the geometric sum is congruent to
`ell*x^(ell-1)` modulo `p`, contradiction.  Otherwise `y/x` has exact
multiplicative order `ell` modulo `p`, so `p=1 mod ell`.  For `p=ell`, if
`ell` divides the geometric sum then `y=x mod ell`, and the odd-prime LTE
formula gives `v_ell(Phi_ell)=1`.  Thus if no splitting prime in (1)
divides `d`, the geometric sum is either 1 or `ell`.  But `y>=2`, `x>=1`,
so it is at least `2^ell-1>ell`.  Contradiction.  This proves Theorem A
from the first sieve fact and Theorem B from the third.

For arbitrary `k` and **any** step `d`, the argument proves a necessary
condition: unless `d` has a prime divisor `1 mod ell`, its individual
`ell`th-power terms must be at pairwise index distance at least 3.  In
particular, if **every** selection (5) for `p<k, p not|d` leaves two
indices at distance at most 2, then an `ell`th-power product forces a
prime divisor `1 mod ell` of `d`.  A simple sufficient condition is

\[
 \sum_{\substack{p<k\\p\nmid d}}\lceil k/p\rceil
       < k-\lceil k/3\rceil.                                  \tag{6}
\]

Indeed, at least `k` minus that sum of terms are individual powers, while a
subset of `0,...,k-1` with pairwise distance at least 3 has at most
`ceil(k/3)` elements.  The finite length-35 central lemma is substantially
stronger than (6), which does **not** hold for all `d` divisible by 6.

As small sanity checks, the primitive two-term AP `1,343` has cube product,
step `342=2*3^2*19`, and the required splitting prime is `19=1 mod 3`.
Its inert part is `W=6`, exactly the root difference `7-1`; omitting the
loss of one factor 3 would give a false divisibility assertion.  The
primitive odd-step AP `1,128` has seventh-power product and step
`127=1 mod 7`.  These length-two examples do not satisfy the central-window
hypothesis and are not counterexamples to the specification.

## 3. The inert part of the step and the height inequality

With the close pair and `W,V` from Theorem C, `W | (y-x)`.  To see this,
fix `p^a || d`.  When `p!=ell` and `p!=1 mod ell`, the `ell`th-power map
on the finite unit group modulo `p^a` is injective because
`gcd(ell,phi(p^a))=1`.  Thus `x^ell=y^ell mod p^a` implies
`x=y mod p^a`.  When `p=ell`, reduction modulo `ell` gives `x=y mod ell`,
and LTE gives

\[
 v_\ell(y^\ell-x^\ell)=v_\ell(y-x)+1.
\]

Therefore at least `ell^(a-1)` divides `y-x`.  Multiplying these coprime
contributions proves `W | y-x`, including when `ell` divides `d`.

As `y-x>=W` and all quantities are positive, the binomial theorem gives

\[
 \ell W x^{\ell-1}<y^\ell-x^\ell=hd\le2WV,
 \quad\text{so}\quad \ell x^{\ell-1}<2V.
\]

The smaller index is at least 6, hence `x^ell=n+id>=n+6d`.  Raising to
`ell` yields the first strict inequality in (3).  Since `n>0` and
`d=WV`,

\[
 \ell^\ell(6WV)^{\ell-1}<(2V)^\ell.
\]

Cancel `V^(ell-1)` and simplify to obtain the second inequality in (3).
The Lean theorem `central_pair_bound` proves the same strict conclusion,
with a non-strict first height inequality; the strict first inequality above
uses the additional positive binomial terms.  The numerical conclusions are
integer arithmetic checked by the Python script.

## 4. Grouped odd powers and what the sieve does not prove

The three-power groupings in `Erdos672PairGrouping.md` can be combined with
this sieve for **arbitrary** `k`: for example, for pairs `(a_t,b_t)`,
`t=0,1,2`, if both `a_t+b_t` and `a_tb_t` form APs with nonnegative
increments, not both zero, then

\[
 Q_t=T_{a_t}T_{b_t}
 =n^2+(a_t+b_t)nd+a_tb_t d^2
\]

are a nonconstant positive AP.  A putative odd-power product cannot have
all indices appearing in the three pairs outside the prime-row union,
because then the three `Q_t` would be `ell`th powers, contradicting
Darmon--Merel.  This is a necessary **hitting condition**, not the assertion
that the grouped subproduct itself is a power.  It applies even if `d` has
splitting primes.  The cited theorem remains an external input.

The checker gives actual positive primitive progressions `n+6i` with
controlled small-prime rows.  They are deliberately **not** witnesses:

* At `k=44`, the small-kernel-one indices are
  `3,6,9,13,16,19,22,26,29,32,36,39`.  There is no close pair, but
  `3,6,9` is a three-AP, so the external three-powers theorem closes this
  cover model if all large-prime exponents were divisible by 7.
* At `k=65`, the 13 small-kernel-one positions have no close pair and no
  three-AP.  They contain the three *pair* groups
  `(7,26),(19,32),(22,47)`: their index sums are `33,51,69` and index
  products `182,608,1034`.  Thus the grouped products have common
  difference `18nd+426d^2>0`.  A second forbidden all-good grouping is
  `(14,47),(19,44),(26,39)`.  This shows the grouped obstruction really
  improves on just the close-pair and three-index tests for this model.
* At `k=70`, the 13 small-kernel-one indices have no close pair, no
  three-AP, **and no** three-pair polynomial AP of the universally positive
  form just described with all constituents in that 13-element set.
  This does not check groupings involving other coefficient classes and is
  not a full countermodel to all the results of `Erdos672PairGrouping.md`.

For the displayed `k=35,44,65,70` examples, the full product is a seventh
power in every `Q_p` with `p<k`, but has valuation 1 at `37,47,67,71`,
respectively.  The examples have 81, 110, 149, and 173 digits in `n`.  The
*fixed small-prime coefficient systems* also fail primitive 29-adic unit
solubility: e.g. the checked pairs of indices are `(0,1)`, `(0,2)`,
`(0,2)`, and `(0,1)`, respectively, with unequal seventh-power characters.
Thus they are neither global counterexamples nor full-unit adelic models.
The `k=44` example also shows that the close-pair-only cover lemma cannot be
extrapolated beyond 43.  The `k=70` example shows that **this particular
all-good-term sieve**, even augmented by all the stated pair groupings,
cannot simply be extrapolated to every length.

There is also no conflict with the earlier fixed boundary models.  Those
have coefficients divisible by 2 or 3 (for example at indices 2 and 3),
whereas when `6 | d` and `(n,d)=1` all `T_i` are 2- and 3-adic units.

### A separate all-places product-local countercheck

For each odd prime `ell`, the fixed-difference equation
`F_35(n,6)=q^ell` has a solution with `n` 2- and 3-adically primitive at
every completion separately, and has positive real solutions.  This does
not give a common integer or rational point.  At `p=2`, odd powers give an
automorphism of the unit group.  At `p=3`, the same holds for `ell!=3`;
for `ell=3`, take `n=7`, for which `F_35(7,6)=1 mod 9`, a 3-adic cube.
For `p>=5`, set `h=2v_p(ell)+1` and choose `E` with
`E>=max_{1<=i<=34}v_p(i)+h` and `E+v_p(34!)=0 mod ell`.  Set
`n=p^E u`, with `u` the inverse of the unit part of `6^34*34!` modulo
`p^h`; the unit part of the whole product is then 1 modulo `p^h`, and
Hensel gives the root.  At
the real place any positive `n` works.  Theorem A nevertheless excludes
all positive **integer** `n` with `(n,6)=1`.  This is an integral/local
comparison, not a claim of a rational Hasse-principle counterexample.

## Reproduction and scope

```
c++ -O3 -std=c++17 Submission/Erdos672OddSieve.cpp -o /tmp/e672odd
/tmp/e672odd
python3 Submission/Erdos672OddSieveCheck.py
python3 Submission/Erdos672OddSatCheck.py  # requires kissat, drat-trim, lrat-check
# Add --full to include the slower, larger k=54 SAT/LRAT check.
lake env lean Submission/Erdos672OddHeight.lean
```

The unrestricted problem remains open here: steps not divisible by 6,
steps with sufficiently large splitting part, and arbitrary lengths are
not excluded, and no actual witness is produced.  The C++/Python finite
certificates and the elementary prime-order argument are not claimed to be
kernel-checked Lean proofs.  `Spec.lean` retains SHA-256
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
