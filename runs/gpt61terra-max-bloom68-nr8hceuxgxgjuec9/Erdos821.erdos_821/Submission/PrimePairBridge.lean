import Submission.FixedPower
import Submission.TotientAverage
import Submission.PrimeIntervalDensity

/-!
# Isolating the two-dimensional prime-pair sieve input

This file does **not** assert an unproved prime-pair estimate.  It proves the
finite decomposition of nonsmooth shifted primes and uses Chebyshev's bound
and the explicit totient averages from `TotientAverage.lean` to turn a single
uniform upper-bound sieve estimate into the fixed-power conclusion.

The analytic input to the reduction is the explicitly named `PairSieveBound C`:
for `k ≤ X^(1/4)`, it bounds prime pairs `q, kq+1` by
`C X/(φ(k) log(X)^2) + X^(1/2)`.  This file introduces no axiom for it;
`Submission.PairSieve` proves it unconditionally with `C = 2048`.
-/

namespace Erdos821.PrimePairBridge

open Finset Filter Asymptotics
open Erdos821Necessary Erdos821.FixedPower Erdos821.TotientAverage

/-- Prime `q` for which `k*q+1` is also prime and at most `X`. -/
noncomputable def primePairs (X k : ℕ) : Finset ℕ := by
  classical
  exact X.primesLE.filter (fun q => (k * q + 1).Prime ∧ k * q + 1 ≤ X)

@[simp] theorem mem_primePairs (X k q : ℕ) :
    q ∈ primePairs X k ↔ q.Prime ∧ q ≤ X ∧ (k * q + 1).Prime ∧ k * q + 1 ≤ X := by
  simp only [primePairs, Finset.mem_filter, Nat.mem_primesLE]
  tauto

/-- Primes up to `X` having some prime factor of `p-1` above `Y`. -/
noncomputable def badPrimes (X Y : ℕ) : Finset ℕ :=
  X.primesLE \ smoothShiftedPrimes X Y

/-- The palette of smooth shifted primes is a subset of all primes up to `X`. -/
theorem smooth_subset_primesLE (X Y : ℕ) : smoothShiftedPrimes X Y ⊆ X.primesLE := by
  intro p hp
  simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff] at hp
  exact Nat.mem_primesLE.mpr ⟨hp.1, hp.2.1⟩

/-- The total number of primes is exactly the sum of the smooth and bad
shifted-prime counts. -/
theorem bad_add_smooth_card (X Y : ℕ) :
    (badPrimes X Y).card + (smoothShiftedPrimes X Y).card = X.primesLE.card := by
  exact Finset.card_sdiff_add_card_eq_card (smooth_subset_primesLE X Y)

/-- Every bad prime is in a prime-pair family with cofactor at most
`X/(Y+1)`. This union bound is completely finite and unconditional. -/
theorem bad_card_le_pair_sum (X Y : ℕ) :
    (badPrimes X Y).card ≤
      ∑ k ∈ Finset.Ioc 0 (X / (Y + 1)), (primePairs X k).card := by
  classical
  let M := X / (Y + 1)
  let F : ℕ → Finset ℕ := fun k => (primePairs X k).image (fun q => k * q + 1)
  have hsub : badPrimes X Y ⊆ (Finset.Ioc 0 M).biUnion F := by
    intro p hp
    have hpP : p ∈ X.primesLE := (Finset.mem_sdiff.mp hp).1
    have hpnot : p ∉ smoothShiftedPrimes X Y := (Finset.mem_sdiff.mp hp).2
    obtain ⟨hpX, hpprime⟩ := Nat.mem_primesLE.mp hpP
    have hbad : ¬ ∀ q ∈ (p - 1).primeFactors, q ≤ Y := by
      intro hf
      apply hpnot
      simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨hpX, hpprime, hf⟩
    push Not at hbad
    obtain ⟨q, hqmem, hqbig⟩ := hbad
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqdvd : q ∣ p - 1 := Nat.dvd_of_mem_primeFactors hqmem
    have hpredpos : 0 < p - 1 := by have := hpprime.two_le; omega
    have hqle : q ≤ p - 1 := Nat.le_of_dvd hpredpos hqdvd
    let k := (p - 1) / q
    have hkpos : 0 < k := Nat.div_pos hqle hqprime.pos
    have hkq : k * q = p - 1 := Nat.div_mul_cancel hqdvd
    have hpeq : k * q + 1 = p := by have := hpprime.two_le; omega
    have hkM : k ≤ M := by
      dsimp [M]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < Y + 1)).2
      calc
        k * (Y + 1) ≤ k * q := Nat.mul_le_mul_left k (by omega)
        _ = p - 1 := hkq
        _ ≤ X := by omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ioc.mpr ⟨hkpos, hkM⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨q, ?_, hpeq⟩
    apply (mem_primePairs X k q).mpr
    exact ⟨hqprime, by omega, by rwa [hpeq], by omega⟩
  calc
    (badPrimes X Y).card ≤ ((Finset.Ioc 0 M).biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Ioc 0 M, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Ioc 0 M, (primePairs X k).card := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.card_image_le

/-- Converting `Y=floor(X^(1-δ))` to a cofactor cutoff loses no additional
power: `X/(Y+1) ≤ floor(X^δ)`. -/
theorem cofactor_bound (X : ℕ) (δ : ℝ) (hX : 1 ≤ X) :
    X / (⌊(X : ℝ) ^ (1 - δ)⌋₊ + 1) ≤ ⌊(X : ℝ) ^ δ⌋₊ := by
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := X / (Y + 1)
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hy : (X : ℝ) ^ (1 - δ) < (Y + 1 : ℕ) := by
    simpa [Y] using Nat.lt_floor_add_one ((X : ℝ) ^ (1 - δ))
  have hmprod : (M : ℝ) * ((Y + 1 : ℕ) : ℝ) ≤ X := by
    exact_mod_cast Nat.div_mul_le_self X (Y + 1)
  have hpowpos : 0 < (X : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hxpos _
  have hprod : (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ = X := by
    rw [← Real.rpow_add hxpos]
    simp
  have hmle : (M : ℝ) ≤ (X : ℝ) ^ δ := by
    apply le_of_mul_le_mul_left _ hpowpos
    calc
      (X : ℝ) ^ (1 - δ) * M ≤ ((Y + 1 : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right hy.le (by positivity)
      _ ≤ X := by nlinarith [hmprod]
      _ = (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ := hprod.symm
  exact Nat.le_floor hmle

/-- The uniform upper-bound sieve proposition for the two linear forms `q`
and `k*q+1`.  It is an explicit hypothesis here and is proved in `PairSieve`. -/
def PairSieveBound (C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊,
    ((primePairs X k).card : ℝ) ≤
      (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
        (X : ℝ) ^ (1 / 2 : ℝ)


/-- Summing a *pointwise assumed* pair-sieve bound using the proved totient
average. The estimate on prime pairs is an explicit hypothesis. -/
theorem bad_le_of_pair_bounds (X : ℕ) (δ C : ℝ) (hX : 1 ≤ X)
    (hδ : δ ≤ 1 / 4) (hC : 0 ≤ C)
    (hSieve : ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊,
      ((primePairs X k).card : ℝ) ≤
        (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
          (X : ℝ) ^ (1 / 2 : ℝ)) :
    let M := ⌊(X : ℝ) ^ δ⌋₊
    ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) ≤
      (C * X / (Real.log X) ^ 2) * (6 * (1 + Real.log M)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  let Q : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hco : X / (Y + 1) ≤ M := cofactor_bound X δ hX
  have hM : M ≤ Q := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hX
    · exact hδ
  have hsub : Finset.Ioc 0 (X / (Y + 1)) ⊆ Finset.Ioc 0 M :=
    Finset.Ioc_subset_Ioc_right hco
  have hbadnat : (badPrimes X Y).card ≤ ∑ k ∈ Finset.Ioc 0 M, (primePairs X k).card := by
    exact (bad_card_le_pair_sum X Y).trans (Finset.sum_le_sum_of_subset hsub)
  have hbad : ((badPrimes X Y).card : ℝ) ≤
      ∑ k ∈ Finset.Ioc 0 M, ((primePairs X k).card : ℝ) := by
    exact_mod_cast hbadnat
  have hfront : 0 ≤ C * X / (Real.log X) ^ 2 := by positivity
  have hphi := sum_reciprocal_totient_le_six M
  change ((badPrimes X Y).card : ℝ) ≤ _
  calc
    ((badPrimes X Y).card : ℝ) ≤
        ∑ k ∈ Finset.Ioc 0 M, ((primePairs X k).card : ℝ) := hbad
    _ ≤ ∑ k ∈ Finset.Ioc 0 M,
        ((C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
          (X : ℝ) ^ (1 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      apply hSieve
      exact (Finset.Ioc_subset_Ioc_right hM) hk
    _ = (C * X / (Real.log X) ^ 2) *
        (∑ k ∈ Finset.Ioc 0 M, 1 / (k.totient : ℝ)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc]
      simp [nsmul_eq_mul]
    _ ≤ (C * X / (Real.log X) ^ 2) * (6 * (1 + Real.log M)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      gcongr


/-- Chebyshev supplies at least `(3 log 2 / 4) X / log X` primes, eventually. -/
theorem eventually_primes_weighted_lower :
    ∀ᶠ X : ℕ in atTop,
      (3 / 4 : ℝ) * Real.log 2 * X ≤ (X.primesLE.card : ℝ) * Real.log X := by
  have h := tendsto_natCast_atTop_atTop.eventually
    Erdos821.PrimeInterval.eventually_theta_lower
  filter_upwards [h] with X hX
  have hθ := Chebyshev.theta_le_pi_mul_log X
  rw [← Nat.primesLE_card_eq_primeCounting] at hθ
  exact hX.trans hθ

/-- A convenient natural-scale form of `log X = o(X^r)`. -/
theorem eventually_log_le_power (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, Real.log X ≤ a * (X : ℝ) ^ r := by
  have h : ∀ᶠ x : ℝ in atTop, Real.log x ≤ a * x ^ r := by
    have hb := (isLittleO_log_rpow_atTop hr).bound ha
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpow : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hpow] using hx
  exact tendsto_natCast_atTop_atTop.eventually h

/-- For `δ ≤ 1/4` the accumulated `X^(1/2)` error from the pair bound is
asymptotically at most `(log 2 / 8) X/log X`. -/
theorem eventually_pair_error_small (δ : ℝ) (hδ : δ ≤ 1 / 4) :
    ∀ᶠ X : ℕ in atTop,
      (⌊(X : ℝ) ^ δ⌋₊ : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ≤
        (Real.log 2 / 8) * X := by
  have ha : 0 < Real.log 2 / 8 := by positivity
  have hsmall := eventually_log_le_power (1 / 4) (Real.log 2 / 8) (by norm_num) ha
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with X hlog hX
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hxone
  have hM : (⌊(X : ℝ) ^ δ⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (⌊(X : ℝ) ^ δ⌋₊ : ℝ) ≤ (X : ℝ) ^ δ :=
        Nat.floor_le (Real.rpow_nonneg hxpos.le _)
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone hδ
  have hprod : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
      (X : ℝ) ^ (1 / 4 : ℝ) = X := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    norm_num
  calc
    (⌊(X : ℝ) ^ δ⌋₊ : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ≤
        ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) *
          ((Real.log 2 / 8) * (X : ℝ) ^ (1 / 4 : ℝ)) := by
      gcongr
    _ = (Real.log 2 / 8) * ((X : ℝ) ^ (1 / 4 : ℝ) *
        (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = (Real.log 2 / 8) * X := by rw [hprod]


/-- If the stated pair-sieve estimate holds, choosing `δ` with
`12 C δ ≤ log(2)/8` gives a positive proportion of shifted-smooth primes.
All constants in the deduction are explicit. -/
theorem eventually_smooth_weighted_lower_of_pair_sieve
    (C δ : ℝ) (hC : 0 ≤ C) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : 12 * C * δ ≤ Real.log 2 / 8) (H : PairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) * X ≤
        ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X := by
  have hlarge : ∀ᶠ X : ℕ in atTop, 1 ≤ δ * Real.log X := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1 / δ)
    filter_upwards [h] with X hX
    have hh := (div_le_iff₀ hδpos).mp hX
    simpa only [Function.comp_apply, mul_comm] using hh
  filter_upwards [H, eventually_primes_weighted_lower, eventually_pair_error_small δ hδ,
    hlarge, eventually_ge_atTop (2 : ℕ)] with X hS hprime herror hlargeX hX
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  let L : ℝ := Real.log X
  let A : ℝ := C * X / L ^ 2
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hLpos : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    exact_mod_cast (show 1 < X by omega)
  have hM1 : 1 ≤ M := by
    dsimp [M]
    apply Nat.le_floor
    simpa using Real.one_le_rpow hxone hδpos.le
  have hMrpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMle : (M : ℝ) ≤ (X : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hlogM : Real.log M ≤ δ * L := by
    have h := Real.log_le_log hMrpos hMle
    rw [Real.log_rpow hxpos] at h
    exact h
  have hQ : 1 + Real.log M ≤ 2 * δ * L := by
    dsimp [L] at *
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbad := bad_le_of_pair_bounds X δ C (by omega) hδ hC hS
  change ((badPrimes X Y).card : ℝ) ≤
    A * (6 * (1 + Real.log M)) + (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) at hbad
  have hmain : A * (6 * (1 + Real.log M)) * L ≤ (Real.log 2 / 8) * X := by
    calc
      A * (6 * (1 + Real.log M)) * L ≤ A * (6 * (2 * δ * L)) * L := by
        gcongr
      _ = (12 * C * δ) * X := by
        dsimp [A]
        field_simp
        ring
      _ ≤ (Real.log 2 / 8) * X := mul_le_mul_of_nonneg_right hbudget hxpos.le
  have hbadscaled := mul_le_mul_of_nonneg_right hbad hLpos.le
  have hbadsmall : ((badPrimes X Y).card : ℝ) * L ≤ (Real.log 2 / 4) * X := by
    change (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L ≤ (Real.log 2 / 8) * X at herror
    nlinarith
  have hcount : ((badPrimes X Y).card : ℝ) + (smoothShiftedPrimes X Y).card =
      (X.primesLE.card : ℝ) := by
    exact_mod_cast bad_add_smooth_card X Y
  have hcountscaled := congrArg (fun t : ℝ => t * L) hcount
  change (Real.log 2 / 2) * X ≤ ((smoothShiftedPrimes X Y).card : ℝ) * L
  dsimp [L] at hbadsmall hcountscaled ⊢
  nlinarith


/-- The pair estimate supplies the single density input used by the finite
pigeonhole, provided `K ≥ 24` and `576 C ≤ K log 2`. -/
theorem fixed_density_of_pair_sieve (C : ℝ) (K : ℕ) (hC : 0 ≤ C) (hK : 24 ≤ K)
    (hbudget : 576 * C ≤ (K : ℝ) * Real.log 2) (H : PairSieveBound C) :
    FixedSmoothDensity K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK24 : (24 : ℝ) ≤ K := by exact_mod_cast hK
  let δ : ℝ := 6 / (K : ℝ)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 1 / 4 := by
    dsimp [δ]
    apply (div_le_iff₀ hKr).2
    linarith
  have hsmall : 12 * C * δ ≤ Real.log 2 / 8 := by
    have h : 72 * C / (K : ℝ) ≤ Real.log 2 / 8 := by
      apply (div_le_iff₀ hKr).2
      nlinarith [hbudget]
    dsimp [δ]
    calc
      12 * C * (6 / (K : ℝ)) = (72 * C) / K := by ring
      _ ≤ Real.log 2 / 8 := h
  have hθ : ((K : ℝ) - 6) / (K : ℝ) = 1 - δ := by
    dsimp [δ]
    field_simp
  have hθ0 : 0 ≤ ((K : ℝ) - 6) / (K : ℝ) := by
    rw [hθ]
    linarith
  have hRpos : 0 < 1 / (K : ℝ) := by positivity
  have ha : 0 < Real.log 2 / 4 := by positivity
  have hdense := eventually_smooth_weighted_lower_of_pair_sieve C δ hC hδpos hδ hsmall H
  have hlog := eventually_log_le_power (1 / (K : ℝ)) (Real.log 2 / 4) hRpos ha
  have hgood : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 - 1 / (K : ℝ)) <
        (shiftedSmoothCount X ((X : ℝ) ^ (((K : ℝ) - 6) / (K : ℝ))) : ℝ) := by
    filter_upwards [hdense, hlog, eventually_ge_atTop (2 : ℕ)] with X hD hL hX
    have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hLpos : 0 < Real.log X := by
      apply Real.log_pos
      exact_mod_cast (show 1 < X by omega)
    have hpowpos : 0 < (X : ℝ) ^ (1 - 1 / (K : ℝ)) := Real.rpow_pos_of_pos hxpos _
    have hprod : (X : ℝ) ^ (1 - 1 / (K : ℝ)) * (X : ℝ) ^ (1 / (K : ℝ)) = X := by
      rw [← Real.rpow_add hxpos]
      simp
    have hsmallmul : (X : ℝ) ^ (1 - 1 / (K : ℝ)) * Real.log X ≤
        (Real.log 2 / 4) * X := by
      calc
        (X : ℝ) ^ (1 - 1 / (K : ℝ)) * Real.log X ≤
            (X : ℝ) ^ (1 - 1 / (K : ℝ)) *
              ((Real.log 2 / 4) * (X : ℝ) ^ (1 / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hL hpowpos.le
        _ = (Real.log 2 / 4) * ((X : ℝ) ^ (1 - 1 / (K : ℝ)) *
              (X : ℝ) ^ (1 / (K : ℝ))) := by ring
        _ = (Real.log 2 / 4) * X := by rw [hprod]
    have hstrict : (X : ℝ) ^ (1 - 1 / (K : ℝ)) * Real.log X <
        ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X := by
      have hpositive : 0 < Real.log 2 * (X : ℝ) := by positivity
      linarith
    have hcount : (X : ℝ) ^ (1 - 1 / (K : ℝ)) <
        ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) :=
      lt_of_mul_lt_mul_right hstrict hLpos.le
    rw [shiftedSmoothCount_nat_rpow X (((K : ℝ) - 6) / (K : ℝ)) (by omega) hθ0,
      hθ]
    exact hcount
  obtain ⟨B, hB⟩ := eventually_atTop.mp hgood
  intro N
  let X := max B (N + 1)
  exact ⟨X, by dsimp [X]; omega, hB X (le_max_left _ _)⟩

/-- The original requested fixed-power conclusion follows from the single
explicit `PairSieveBound C` hypothesis. No such sieve estimate is assumed as
an axiom or claimed to have been proved by this theorem. -/
theorem exists_fixed_power_of_pair_sieve (C : ℝ) (hC : 0 ≤ C) (H : PairSieveBound C) :
    ∃ c : ℝ, 0 < c ∧
      {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (24 : ℝ) (576 * C / Real.log 2))
  have hKnat : 24 ≤ K := by
    have h : (24 : ℝ) < K := (le_max_left _ _).trans_lt hK
    exact_mod_cast h.le
  have hbudget : 576 * C ≤ (K : ℝ) * Real.log 2 := by
    have h : 576 * C / Real.log 2 < K := (le_max_right _ _).trans_lt hK
    exact ((div_lt_iff₀ hlog2).mp h).le
  have hdensity := fixed_density_of_pair_sieve C K hC hKnat hbudget H
  refine ⟨1 / ((K : ℝ) + 1), by positivity, ?_⟩
  exact infinite_g_fixed_power_of_density K (by omega) hdensity

#print axioms Erdos821.PrimePairBridge.smooth_subset_primesLE
#print axioms Erdos821.PrimePairBridge.bad_add_smooth_card
#print axioms Erdos821.PrimePairBridge.bad_card_le_pair_sum
#print axioms Erdos821.PrimePairBridge.cofactor_bound
#print axioms Erdos821.PrimePairBridge.bad_le_of_pair_bounds
#print axioms Erdos821.PrimePairBridge.eventually_primes_weighted_lower
#print axioms Erdos821.PrimePairBridge.eventually_log_le_power
#print axioms Erdos821.PrimePairBridge.eventually_pair_error_small
#print axioms Erdos821.PrimePairBridge.eventually_smooth_weighted_lower_of_pair_sieve
#print axioms Erdos821.PrimePairBridge.fixed_density_of_pair_sieve
#print axioms Erdos821.PrimePairBridge.exists_fixed_power_of_pair_sieve

end Erdos821.PrimePairBridge
