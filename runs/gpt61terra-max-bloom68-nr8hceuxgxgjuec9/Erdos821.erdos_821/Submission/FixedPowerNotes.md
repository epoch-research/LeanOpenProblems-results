# Unconditional fixed-power inverse-totient multiplicity

## Result

`Submission/FixedPowerTheorem.lean` proves, for the unchanged `Erdos821.g`
from `Submission/Spec.lean`, the stronger explicit statement

```lean
Erdos821.infinitely_many_g_gt_explicit_fixed_power :
  {n : ℕ | (n : ℝ) ^ (1 / (1710001 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite
```

It also provides the requested existential formulation as
`Erdos821.exists_fixed_power_infinitely_often`.  This is a fixed-power partial
result; it does not prove the original all-epsilon endpoint.

## Quantitative proof

1. `PairSieve.lean` specializes the Selberg upper sieve to `q(kq+1)`.  For
   even `k`, the density at a prime `p` is `1/p` if `p | k` and `2/p`
   otherwise.  `PairRoots.lean` proves the local root count and its
   multiplicativity by the Chinese remainder theorem; `PeriodicRoot.lean`
   bounds the remainder by that root count.  For odd `k`, a prime pair has
   at most the exceptional first prime `q = 2`.
2. `PairDenomSpecial.lean` and `QuantDenom.lean` prove that the Selberg
   denominator at level `X^(1/8)` is at least
   `(φ(k)/k) (log X)^2 / 1024`.  The proof uses a finite harmonic-sum lower
   bound for integers coprime to `k`.  The squarefree error sum is at most
   `y(1+log y)^6`; this plus the small-prime exception is eventually bounded
   by `X^(1/2)`.  Consequently, uniformly for `1 ≤ k ≤ X^(1/4)`,

   ```text
   #{q prime : kq+1 prime and kq+1 ≤ X}
     ≤ 2048 X/(φ(k) (log X)^2) + X^(1/2).
   ```

   This is the theorem `Erdos821.PairSieve.pairSieveBound_2048`, not an
   assumed estimate.
3. `TotientAverage.lean` proves `∑_{k≤M} 1/φ(k) ≤ 6(1+log M)` and
   `∑_{k≤M} k/φ(k) ≤ 6M`.  `PrimePairBridge.lean` combines the first bound,
   the pair sieve, and Chebyshev's lower bound to show that if
   `12 · 2048 · δ ≤ log(2)/8`, then eventually at least
   `(log 2/2) X/log X` primes `p ≤ X` have `X^(1−δ)`-smooth `p−1`.
   The unconditional specialization is
   `Erdos821.PairSieve.eventually_explicit_smooth_primes` with `δ=1/285000`.
4. Take `K = 1710000` and `δ = 6/K`.  The budget holds because
   `576·2048 = 1179648 ≤ 1710000·(69/100) < 1710000·log 2`.
   For sufficiently large `X` the smooth-shifted prime count therefore
   exceeds `X^(1−1/K)`.  `FixedPower.lean` uses the finite product
   pigeonhole from `Pigeonhole.lean`, with `T = floor(X^(1/K))`, smoothness
   cutoff `T^(K−5)`, and subset size `T^(K−4)`.  It produces unbounded `n`
   with `g(n) > n^(1/(K+1))`.  The finite-fiber proof ensures `g` is the
   cardinality of the entire totient fiber.

## Verification

`lake build Submission` succeeds.  Independent `leanchecker --verbose` replays
succeeded for the final theorem module, the pair-sieve module, and the new
sieve/bridge dependency modules.  `#print axioms` for both final theorems and
for `pairSieveBound_2048` reports only `propext`, `Classical.choice`, and
`Quot.sound`; none uses `sorryAx` or a new axiom.  The original pre-existing
`sorry` declarations in `Spec.lean` are not dependencies of these results.
No Bombieri–Vinogradov theorem or unformalized published estimate is assumed.
