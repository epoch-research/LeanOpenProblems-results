import Submission.PeriodicRoot
import Submission.QuantDenom
import Submission.SieveErrorSum
import Submission.PrimePairBridge

/-!
# An unconditional fixed-power lower bound for inverse-totient multiplicities

For even `k`, a dimension-two Selberg sieve is applied to the polynomial
`q * (k*q+1)`.  The local roots and remainders, the positive denominator,
and all error estimates are proved in the imported modules.  Odd `k` has
at most the exceptional pair `q=2`.  This yields the uniform prime-pair
bound with constant 2048, and hence (through `PrimePairBridge` and
`FixedPower`) infinitely many `n` with `g(n) > n^(1/1710001)`.

This theorem is a fixed-power partial result, not the all-epsilon statement
in `Spec.lean`.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open Finset Nat ArithmeticFunction Filter
open Erdos821.PairRoots Erdos821.PairDensity Erdos821.PeriodicRoot
open Erdos821.QuantDenom Erdos821.SieveErrorSum Erdos821.PrimePairBridge
namespace Erdos821.PairSieve

/-- The polynomial is strictly increasing, so its image has unit weights. -/
theorem pairPolynomial_strictMono (k : ℕ) : StrictMono (pairPolynomial k) := by
  intro a b hab
  have hs : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
  calc
    pairPolynomial k a = k * a ^ 2 + a := by simp [pairPolynomial]; ring
    _ < k * b ^ 2 + b := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k hs) hab
    _ = pairPolynomial k b := by simp [pairPolynomial]; ring

/-- The specialized Selberg sieve for the sequence `q(kq+1)`, `q < N`.
The parity hypothesis is exactly what prevents the local density at 2 from
being 1. -/
def pairSieve (k N : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : Even k) : SelbergSieve where
  support := (Finset.range N).image (pairPolynomial k)
  prodPrimes := primorial ⌊y⌋₊
  prodPrimes_squarefree := squarefree_primorial _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := N
  nu := pairNu k
  nu_mult := (pairNu_complete k).isMultiplicative
  nu_pos_of_prime := fun p hp _ => pairNu_pos_prime k p hp
  nu_lt_one_of_prime := fun p hp _ => pairNu_lt_one_prime k p hp hk
  level := y
  one_le_level := hy

/-- `multSum` is literally the number of indices producing a multiple of `d`. -/
theorem pairSieve_multSum (k N d : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : Even k) :
    (pairSieve k N y hy hk).multSum d =
      ((Finset.range N).filter (fun q => d ∣ pairPolynomial k q)).card := by
  unfold BoundingSieve.multSum
  change (∑ n ∈ (Finset.range N).image (pairPolynomial k), if d ∣ n then (1 : ℝ) else 0) = _
  rw [Finset.sum_image (pairPolynomial_strictMono k).injective.injOn, Finset.sum_boole]

/-- Every squarefree modulus has remainder at most its exact root count. -/
theorem pairSieve_rem_le_rho (k N d : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : Even k)
    (hd : Squarefree d) : |(pairSieve k N y hy hk).rem d| ≤ rho k d := by
  unfold BoundingSieve.rem
  rw [pairSieve_multSum]
  exact pair_root_remainder k N d hd

/-- The sum of all Selberg remainders has dimension-two bound
`y(1 + log y)^6`. -/
theorem pairSieve_error_sum_le (k N : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : Even k) :
    ∑ d ∈ (pairSieve k N y hy hk).prodPrimes.divisors,
        (if (d : ℝ) ≤ y then (3 : ℝ) ^ ω d * |(pairSieve k N y hy hk).rem d| else 0)
      ≤ y * (1 + Real.log y) ^ 6 := by
  let P := (pairSieve k N y hy hk).prodPrimes
  have hP : Squarefree P := (pairSieve k N y hy hk).prodPrimes_squarefree
  calc
    (∑ d ∈ P.divisors,
      if (d : ℝ) ≤ y then (3 : ℝ) ^ ω d * |(pairSieve k N y hy hk).rem d| else 0) ≤
        ∑ d ∈ P.divisors, if (d : ℝ) ≤ y then (6 : ℝ) ^ ω d else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with hdy
      · have hdSq : Squarefree d := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        have hrem := pairSieve_rem_le_rho k N d y hy hk hdSq
        have hrho := rho_le_two_pow_omega k d hdSq
        calc
          (3 : ℝ) ^ ω d * |(pairSieve k N y hy hk).rem d| ≤
              (3 : ℝ) ^ ω d * (2 : ℝ) ^ ω d := by
            exact mul_le_mul_of_nonneg_left (hrem.trans hrho) (by positivity)
          _ = (6 : ℝ) ^ ω d := by rw [← mul_pow]; norm_num
      · rfl
    _ ≤ y * (1 + Real.log y) ^ 6 :=
      sum_pow_cardDistinctFactors_le_self_mul_log_pow y hy hP

/-- Every prime up to the sieve level is in its primorial. -/
theorem pairSieve_contains_level_primes (k N : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hk : Even k) :
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (pairSieve k N y hy hk).level →
      p ∣ (pairSieve k N y hy hk).prodPrimes := by
  intro p hp hpY
  apply hp.dvd_primorial_iff.mpr
  exact Nat.le_floor hpY

/-- Lower bound for the specialized Selberg denominator. -/
theorem pairSieve_denom_lower (k N X : ℕ) (hk0 : k ≠ 0) (hX : 1 ≤ X)
    (hk : Even k) (hy : 1 ≤ (X : ℝ) ^ (1 / 8 : ℝ)) :
    ((k.totient : ℝ) / k) * (Real.log X) ^ 2 / 1024 ≤
      (pairSieve k N ((X : ℝ) ^ (1 / 8 : ℝ)) hy hk).selbergBoundingSum := by
  apply selberg_denominator_x_lower _ k X hk0 hX rfl rfl
  exact pairSieve_contains_level_primes k N _ hy hk

/-- The sifted sum is the count of polynomial values avoiding the primorial. -/
theorem pairSieve_siftedSum (k N : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : Even k) :
    (pairSieve k N y hy hk).siftedSum =
      ((Finset.range N).filter (fun q =>
        (primorial ⌊y⌋₊).Coprime (pairPolynomial k q))).card := by
  unfold BoundingSieve.siftedSum
  change (∑ n ∈ (Finset.range N).image (pairPolynomial k),
    if (primorial ⌊y⌋₊).Coprime n then (1 : ℝ) else 0) = _
  rw [Finset.sum_image (pairPolynomial_strictMono k).injective.injOn, Finset.sum_boole]

/-- A prime larger than the level is coprime to its primorial. -/
theorem primorial_coprime_prime_of_lt (y : ℝ) (hy : 1 ≤ y) (p : ℕ)
    (hp : p.Prime) (hpy : y < p) : (primorial ⌊y⌋₊).Coprime p := by
  apply Nat.coprime_of_dvd
  intro r hr hrprim hrp
  have hrpEq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
  subst r
  have hple : p ≤ ⌊y⌋₊ := hp.dvd_primorial_iff.mp hrprim
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hR : (p : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hple
  linarith

/-- All prime pairs are sifted, except possibly those with the first prime
at most the sieve level. -/
theorem primePairs_le_sifted_add (X k : ℕ) (hkpos : 0 < k)
    (y : ℝ) (hy : 1 ≤ y) (hk : Even k) :
    ((primePairs X k).card : ℝ) ≤
      (pairSieve k (X / k + 1) y hy hk).siftedSum + y := by
  let N := X / k + 1
  let Good := (Finset.range N).filter (fun q =>
    (primorial ⌊y⌋₊).Coprime (pairPolynomial k q))
  let Small := Finset.Icc 1 ⌊y⌋₊
  have hsub : primePairs X k ⊆ Good ∪ Small := by
    intro q hq
    obtain ⟨hqprime, hqX, hpprime, hpX⟩ := (mem_primePairs X k q).1 hq
    by_cases hsmall : (q : ℝ) ≤ y
    · apply Finset.mem_union_right
      exact Finset.mem_Icc.mpr ⟨hqprime.one_le, Nat.le_floor hsmall⟩
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        have hqle : q ≤ X / k := (Nat.le_div_iff_mul_le hkpos).2 (by nlinarith)
        dsimp [N]; omega
      · have hqbig : y < q := lt_of_not_ge hsmall
        have hpge : q ≤ k * q + 1 := by nlinarith
        have hpbig : y < (k * q + 1 : ℕ) := by
          have hqr : (q : ℝ) ≤ (k * q + 1 : ℕ) := by exact_mod_cast hpge
          linarith
        unfold pairPolynomial
        rw [Nat.coprime_mul_iff_right]
        exact ⟨primorial_coprime_prime_of_lt y hy q hqprime hqbig,
          primorial_coprime_prime_of_lt y hy _ hpprime hpbig⟩
  have hcard : (primePairs X k).card ≤ Good.card + Small.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Good Small)
  have hcardR : ((primePairs X k).card : ℝ) ≤ (Good.card : ℝ) + (Small.card : ℝ) := by
    exact_mod_cast hcard
  have hgood : (Good.card : ℝ) = (pairSieve k N y hy hk).siftedSum :=
    (pairSieve_siftedSum k N y hy hk).symm
  have hsmall : (Small.card : ℝ) ≤ y := by
    dsimp [Small]
    simp only [Nat.card_Icc, add_tsub_cancel_right]
    exact Nat.floor_le (by linarith)
  change ((primePairs X k).card : ℝ) ≤ (pairSieve k N y hy hk).siftedSum + y
  linarith

/-- Odd cofactors contribute at most the exceptional prime `q=2`. -/
theorem primePairs_odd_card_le_one (X k : ℕ) (hkpos : 0 < k) (hk : Odd k) :
    (primePairs X k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have key : ∀ q ∈ primePairs X k, q = 2 := by
    intro q hq
    obtain ⟨hqprime, _, hpprime, _⟩ := (mem_primePairs X k q).1 hq
    by_contra hq2
    have hqodd := hqprime.odd_of_ne_two hq2
    have heven : Even (k * q + 1) := (hk.mul hqodd).add_one
    have hp2 : k * q + 1 = 2 := hpprime.even_iff.mp heven
    have hq3 : 3 ≤ q := hqprime.odd_iff.mp hqodd
    nlinarith
  rw [key a ha, key b hb]

/-- Explicit finite Selberg upper bound for even cofactors; no unproved
sieve estimates are used. -/
theorem primePairs_even_upper (X k : ℕ) (hX : 2 ≤ X) (hkpos : 0 < k)
    (hkX : k ≤ X) (hk : Even k) :
    ((primePairs X k).card : ℝ) ≤
      (2048 * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
      (X : ℝ) ^ (1 / 8 : ℝ) *
        (1 + Real.log ((X : ℝ) ^ (1 / 8 : ℝ))) ^ 6 +
      (X : ℝ) ^ (1 / 8 : ℝ) := by
  let y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ)
  let N : ℕ := X / k + 1
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hφ : (0 : ℝ) < k.totient := by
    exact_mod_cast (Nat.totient_pos.mpr hkpos)
  have hkXr : (k : ℝ) ≤ X := by exact_mod_cast hkX
  have hy : 1 ≤ y := Real.one_le_rpow hxone (by norm_num)
  let s := pairSieve k N y hy hk
  let D : ℝ := ((k.totient : ℝ) / k) * (Real.log X) ^ 2 / 1024
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hden : D ≤ s.selbergBoundingSum := by
    exact pairSieve_denom_lower k N X (ne_of_gt hkpos) (by omega) hk hy
  have hmass : (N : ℝ) ≤ 2 * X / k := by
    have hQ : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / k := Nat.cast_div_le
    have h1 : (1 : ℝ) ≤ (X : ℝ) / k := (le_div_iff₀ hkR).2 (by simpa using hkXr)
    dsimp [N]
    push_cast
    have hdiv : 2 * (X : ℝ) / k = 2 * ((X : ℝ) / k) := by ring
    rw [hdiv]
    linarith
  have heq : (2 * (X : ℝ) / k) / D =
      (2048 * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    dsimp [D]
    field_simp
    all_goals ring
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      (2048 * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    change (N : ℝ) / s.selbergBoundingSum ≤ _
    calc
      (N : ℝ) / s.selbergBoundingSum ≤ (2 * X / k) / D :=
        div_le_div₀ (by positivity) hmass hDpos hden
      _ = _ := heq
  have hgen := s.selberg_bound_simple
  have herr := pairSieve_error_sum_le k N y hy hk
  have hpairs := primePairs_le_sifted_add X k hkpos y hy hk
  change ((primePairs X k).card : ℝ) ≤ s.siftedSum + y at hpairs
  change (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) ≤
      y * (1 + Real.log y) ^ 6 at herr
  change ((primePairs X k).card : ℝ) ≤ _ + y * (1 + Real.log y) ^ 6 + y
  linarith

/-- The explicit Selberg error and the small-prime exception are eventually
bounded by `sqrt X`, uniformly in the cofactor. -/
theorem eventually_pair_sieve_error_small :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 / 8 : ℝ) *
        (1 + Real.log ((X : ℝ) ^ (1 / 8 : ℝ))) ^ 6 +
      (X : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
  have hlog := eventually_log_le_power (1 / 16) (1 / 2) (by norm_num) (by norm_num)
  have hpow : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) := by
    have ht := (_root_.tendsto_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact ht.eventually_ge_atTop 4
  filter_upwards [hlog, hpow, eventually_ge_atTop (2 : ℕ)] with X hlogX hpowX hX
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hx0 : (0 : ℝ) ≤ X := hxpos.le
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  let y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ)
  let z : ℝ := (X : ℝ) ^ (1 / 16 : ℝ)
  let H : ℝ := 1 + Real.log y
  have hy1 : 1 ≤ y := Real.one_le_rpow hxone (by norm_num)
  have hy0 : 0 ≤ y := by linarith
  have hlogy : Real.log y = (1 / 8 : ℝ) * Real.log X := by
    dsimp [y]
    rw [Real.log_rpow hxpos]
  have hH1 : 1 ≤ H := by
    dsimp [H]
    linarith [Real.log_nonneg hy1]
  have hHle : H ≤ z / 2 := by
    dsimp [H]
    rw [hlogy]
    change Real.log X ≤ (1 / 2 : ℝ) * z at hlogX
    change (4 : ℝ) ≤ z at hpowX
    linarith
  have hHpow1 : (1 : ℝ) ≤ H ^ 6 := one_le_pow₀ hH1
  have hHpow : H ^ 6 ≤ (z / 2) ^ 6 := pow_le_pow_left₀ (by linarith) hHle _
  have hprod : y * z ^ 6 = (X : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [y, z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_add hxpos]
    norm_num
  have herr1 : y * H ^ 6 + y ≤ 2 * y * H ^ 6 := by
    have hh : y ≤ y * H ^ 6 := le_mul_of_one_le_right hy0 hHpow1
    nlinarith
  have herr2 : 2 * y * H ^ 6 ≤ 2 * y * (z / 2) ^ 6 := by
    exact mul_le_mul_of_nonneg_left hHpow (by positivity)
  have herr3 : 2 * y * (z / 2) ^ 6 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hxpow : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    calc
      2 * y * (z / 2) ^ 6 = (1 / 32 : ℝ) * (y * z ^ 6) := by ring
      _ = (1 / 32 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by rw [hprod]
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
  exact herr1.trans (herr2.trans herr3)

/-- The required uniform prime-pair input follows unconditionally from the
specialized Selberg sieve, with constant `2048`. -/
theorem pairSieveBound_2048 : PairSieveBound 2048 := by
  filter_upwards [eventually_pair_sieve_error_small, eventually_ge_atTop (2 : ℕ)]
    with X herr hX
  intro k hk
  have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0 : ℝ) ≤ X := by positivity
  have hfloor : (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ X := by
    calc
      (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hx0 _)
      _ ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hxone (by norm_num)
      _ = X := Real.rpow_one _
  have hkX : k ≤ X := by
    have hfloorN : ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ X := by exact_mod_cast hfloor
    exact (Finset.mem_Ioc.mp hk).2.trans hfloorN
  rcases Nat.even_or_odd k with hkeven | hkodd
  · have h := primePairs_even_upper X k hX hkpos hkX hkeven
    linarith
  · have hcard : ((primePairs X k).card : ℝ) ≤ 1 := by
      exact_mod_cast primePairs_odd_card_le_one X k hkpos hkodd
    have hsqrt : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hxone (by norm_num)
    have hmain : 0 ≤ (2048 * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
      positivity
    linarith

/-- A positive proportion of primes have predecessor smoothness exponent
`1 - 1/285000`, for all sufficiently large `X`. -/
theorem eventually_explicit_smooth_primes :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) * X ≤
        ((Erdos821Necessary.smoothShiftedPrimes X
          ⌊(X : ℝ) ^ (1 - 1 / (285000 : ℝ))⌋₊).card : ℝ) * Real.log X := by
  have hlog : (69 / 100 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hbudget : 12 * (2048 : ℝ) * (1 / (285000 : ℝ)) ≤ Real.log 2 / 8 := by
    nlinarith
  exact eventually_smooth_weighted_lower_of_pair_sieve 2048 (1 / 285000)
    (by norm_num) (by norm_num) (by norm_num) hbudget pairSieveBound_2048

/-- The one-scale density criterion at `K=1710000` is unconditional. -/
theorem fixedSmoothDensity_1710000 : Erdos821.FixedPower.FixedSmoothDensity 1710000 := by
  have hlog : (69 / 100 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hbudget : (576 : ℝ) * 2048 ≤ (1710000 : ℝ) * Real.log 2 := by
    nlinarith
  exact fixed_density_of_pair_sieve 2048 1710000 (by norm_num) (by norm_num)
    (by simpa using hbudget) pairSieveBound_2048

/-- An explicit fixed exponent: infinitely many inverse-totient fibers exceed
`n^(1/1710001)`. -/
theorem infinitely_many_g_gt_explicit_power :
    {n : ℕ | (n : ℝ) ^ (1 / (1710001 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  have h := Erdos821.FixedPower.infinite_g_fixed_power_of_density 1710000
    (by norm_num) fixedSmoothDensity_1710000
  convert h using 1
  all_goals norm_num

/-- Unconditional fixed positive power; the original endpoint is not claimed. -/
theorem exists_fixed_power_unconditional :
    ∃ c : ℝ, 0 < c ∧
      {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite :=
  exists_fixed_power_of_pair_sieve 2048 (by norm_num) pairSieveBound_2048

#print axioms pairSieve_error_sum_le
#print axioms pairSieve_denom_lower
#print axioms primePairs_le_sifted_add
#print axioms primePairs_odd_card_le_one
#print axioms primePairs_even_upper
#print axioms eventually_pair_sieve_error_small
#print axioms pairSieveBound_2048
#print axioms eventually_explicit_smooth_primes
#print axioms fixedSmoothDensity_1710000
#print axioms exists_fixed_power_unconditional
#print axioms infinitely_many_g_gt_explicit_power
end Erdos821.PairSieve
