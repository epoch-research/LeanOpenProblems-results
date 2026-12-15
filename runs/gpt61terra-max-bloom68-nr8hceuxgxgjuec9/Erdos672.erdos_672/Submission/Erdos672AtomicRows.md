# Erdős 672: an atomic, rainbow obstruction to unrestricted shortening

**Status.** The unrestricted conjecture is **not proved or disproved**. No
transformation of an arbitrary genuine primitive witness to a shorter one was
found. The results below are unconditional obstructions to particular
shortening strategies, not counterexamples to Erdős 672. In particular, they
do not rule out a transformation that uses the common difference and the
simultaneous global power equations in an essential way. The range of prime
exponents at least five remains unresolved.

`Erdos672AtomicRows.lean` kernel-checks the general claims below except where
explicitly described as a paper explanation. Its audited theorems use only
`propext`, `Classical.choice`, and `Quot.sound`. The original `Spec.lean` is
unchanged; neither of its admitted declarations is used.

## 1. An atomic zero-sum profile, including large odd exponents

Take `k >= 4`, let `ell >= k-1` (it may be any prime >= k-1), and set
`F=(k-1)!`. For each prime `r<k`, form the endpoint columns

\[
 v_0(r)=-\nu_r(F)\pmod\ell,\qquad
 v_i(r)=\nu_r(i)\pmod\ell\quad(1\le i<k).
\]

The row sums vanish. The prime-index columns form a basis, so the rank is
`pi(k-1)` when `ell` is prime. The new exact result is considerably stronger
than merely maximal rank:

\[
 \sum_{i\in S}v_i=0\quad\Longleftrightarrow\quad
 S\subseteq\{1\}\quad\text{or}\quad
 \{0,\ldots,k-1\}\setminus S\subseteq\{1\}.                 \tag{1}
\]

Thus the only zero-sum subsets are the empty set, `{1}`, the full set, and
the full set without `{1}`. In particular, **no proper index AP of length at
least two** has zero column sum. To see (1), `prod_{i in S} i` for a set not
containing zero divides `F`. Legendre's inequality gives
`nu_r(F)<k-1<=ell` for every prime. Thus its being an `ell`th power implies
that it is 1, so `S` is contained in `{1}`. Sets containing zero are handled
by taking the complement, using row balance. A proper index AP of length at
least two is neither `{1}` nor the full set without `{1}`: the latter contains
0, 2, and 3 but not 1, whereas any AP containing 0, 2, and 3 has step 1.

Moreover all `k` columns are distinct. Positive indices are determined by
their prime valuations, which are all below `ell`; an upper-half prime
separates column 0 from each positive column. The canonical-Ramsey **rainbow**
branch can therefore occur together with total row balance and the exact
distance rows. These examples have `ell >= k-1`; the construction does not
assert that a fixed exponent permits arbitrarily long rainbow profiles.

Lean: `zero_sum_iff_atom`, `no_proper_zero_sum_AP`,
`endpoint_injective_on_range`.

## 2. All primes and full power product, but not an AP

The preceding profiles can be realized simultaneously by actual positive
integers that even have an `ell`th-power total product. Choose distinct
increasing primes `t_1<...<t_{k-1}` each greater than `max(k,F)`, and let

\[
 A_0=F^{\ell-1},\qquad A_i=i\,t_i^\ell\quad(1\le i<k).
\]

Then

\[
 \prod_{i=0}^{k-1}A_i=\bigl(F\prod_{i=1}^{k-1}t_i\bigr)^\ell.
\]

Each small-prime row is the endpoint row above, and every prime `r>=k` has
valuation divisible by `ell` in **each** factor. The numbers `A_i` are
strictly increasing and, for `i<j<k`, satisfy the same exact gcd identity as
a primitive AP:

\[
 \gcd(A_i,A_j)=\gcd(A_i,j-i),
\]

hence also `gcd(A_i,A_j) | j-i`. Indeed, for positive `i,j`, the gcd is
`gcd(i,j)`; for `i=0`, it is `j`. By (1), the only perfect-`ell`-power
subproducts have the four index sets listed above, and no proper index AP of
length at least two has power product. All column colors are distinct.

**Crucial limitation:** these factors are not a counterexample. They do not
have a common difference. In fact

\[
 2A_1=2t_1^\ell < 2t_2^\ell < A_0+2t_2^\ell=A_0+A_2.
\]

This supplies a precise fatal obstruction to deriving an unrestricted
zero-sum AP selection or prefix-cut descent from the full-product power,
prime-row, pairwise gcd, monotonicity, and rainbow/valuation data alone. It
does *not* exclude a new argument using the missing additive AP equations.

Lean formalizes an explicit infinite choice of the primes using `Nat.nth`.
`atomic_prime_countermodel` packages all the displayed properties and the
explicit failure of the AP equations into one theorem. Supporting results
include `atomicFactor_product`, `atomicFactor_small_profile`,
`atomicFactor_large_profile`, `atomicFactor_exact_pair_gcd`,
`atomicFactor_strictly_increasing`, `atomicFactor_rainbow`,
`atomicFactor_full_rank`, `atomicFactor_power_subset_classification`,
`atomicFactor_no_proper_power_AP`, and `atomicFactor_not_three_AP`.

For an independently checked concrete fifth-power instance, use `k=ell=5`,
`t=(29,31,37,41)`:

\[
 (A_0,A_1,A_2,A_3,A_4)=
 (331776,20511149,57258302,208031871,463424804).
\]

Their product is `(24*29*31*37*41)^5`; they are strictly increasing, satisfy
the displayed pairwise gcd identity, and have exactly the four fifth-power
subproduct masks in (1). They are not an AP. `example_perfect_fifth`,
`example_pair_gcd`, `example_power_subsets`, and `example_not_AP` check
these facts in Lean.

## 3. A genuine AP passing any finite prime bound

For the same `k,ell`, let `N=F^(2ell-1) z^ell` with `z>0`. The primitive
AP `N,N+1,...,N+k-1` has exactly the endpoint small-prime rows and hence no
proper zero-sum index AP of length at least two. Given any `B`, take `z`
divisible by `B!`; then every prime `k<=r<=B` has individual valuation zero
modulo `ell` in every term. The construction in
`Erdos672EscapingPrimes.lean` can choose `z` so that a prime `q>B` occurs
exactly once in the full product. Therefore the product is **not** a power.
This is an actual positive primitive AP, but not a witness.

Lean's `prime_buffer_atomic_countermodel` combines all of those facts,
including maximal small-prime rank for prime `ell`. A predetermined finite
set of large-prime tests cannot by itself force the desired shortening; all
large-prime conditions at once plus a single global AP remain the missing
witness-specific input.

## 4. Normalization fails for every prime larger than the target length

If an `m`-term AP has common gcd `g` and power-product `g^m P=z^p`, its
primitive normalized product `P` is a `p`th power exactly when
`g` is a `p/gcd(m,p)`th power. In particular, for prime `p>m`, the gcd must
itself be a `p`th power.

This extra condition is not automatic, even for a selected subprogression
of a positive primitive AP. For every prime `p>m>=2`, choose nonnegative
`a,b` with `ma+1=pb` and take `c=(m!)^a`. Then

\[
 \prod_{i=1}^{m}ic=(m!)^{ma+1}=((m!)^b)^p,
\]

while dividing out the common gcd `c` leaves `m!`, which is not a `p`th
power. The selected AP occurs inside the primitive progression
`1,2,...,mc`, which is not claimed to have power total product.

For the first odd prime case, `24,48,72,96` has fifth-power product `24^5`,
but its normalized product is `1*2*3*4=24`, not a fifth power. Therefore
one cannot extend the cube or square descents to arbitrary odd primes simply
by selecting a short power-product AP and dropping its gcd.

Lean: `nonprimitive_power_normalization_fails`,
`bad_normalization_occurs_inside_primitive_AP`. The exact general gcd
criterion is `Erdos672Shortening.normalized_AP_product_iff`.

## 5. Verification

```sh
lake build Submission.Erdos672AtomicRows
lake env lean Submission/Erdos672AtomicRows.lean
python3 Submission/Erdos672AtomicRowsCheck.py
sha256sum Submission/Spec.lean
```

The Python regression independently checks 30 profiles and increasing
synthetic sequences for `4<=k<=13`, all subsets, every proper index AP,
all displayed gcd identities, and a range of nonprimitive normalization
examples. It is finite and is not a substitute for the Lean theorems.
The specification hash remains
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
