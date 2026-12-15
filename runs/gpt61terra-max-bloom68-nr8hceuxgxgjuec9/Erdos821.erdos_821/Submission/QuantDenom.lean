import Submission.PairDenomSpecial

/-!
# Quantitative pair-sieve denominator

When the level is `X^(1/8)`, the denominator is at least
`(φ(k)/k) * (log X)^2 / 1024`.
-/

noncomputable section
open scoped BigOperators
open Finset Nat ArithmeticFunction
open Erdos821.PairDensity Erdos821.PairDenomSpecial
namespace Erdos821.QuantDenom

/-- An integer fourth-root cutoff fits into the square-root sieve level. -/
theorem fourth_root_cutoff (y : ℝ) (hy : 1 ≤ y) :
    ⌊y ^ (1 / 4 : ℝ)⌋₊ ^ 2 ≤ ⌊Real.sqrt y⌋₊ := by
  let M := ⌊y ^ (1 / 4 : ℝ)⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hr0 : 0 ≤ y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hy0 _
  have hm : (M : ℝ) ≤ y ^ (1 / 4 : ℝ) := Nat.floor_le hr0
  have hs : (M : ℝ) ^ 2 ≤ (y ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
  have heq : (y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0, Real.sqrt_eq_rpow]
    norm_num
  apply Nat.le_floor
  simpa only [Nat.cast_pow, heq] using hs

/-- The harmonic sum at that cutoff dominates one quarter of `log y`. -/
theorem log_le_fourth_root_harmonic (y : ℝ) (hy : 1 ≤ y) :
    Real.log y / 4 ≤ (harmonic ⌊y ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
  let M := ⌊y ^ (1 / 4 : ℝ)⌋₊
  have hypos : 0 < y := by linarith
  have hpowpos : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hypos _
  have hfloor : y ^ (1 / 4 : ℝ) < (M + 1 : ℕ) := by
    simpa only [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (y ^ (1 / 4 : ℝ))
  have hlog := Real.log_le_log hpowpos hfloor.le
  rw [Real.log_rpow hypos] at hlog
  have hhar := log_add_one_le_harmonic M
  change Real.log y / 4 ≤ (harmonic M : ℝ)
  linarith

/-- Explicit dimension-two Selberg denominator at any level `y ≥ 1`. -/
theorem selberg_denominator_log_lower (s : SelbergSieve) (k : ℕ)
    (hk : k ≠ 0) (hnu : s.nu = pairNu k)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    ((k.totient : ℝ) / k) * (Real.log s.level) ^ 2 / 16 ≤ s.selbergBoundingSum := by
  let M := ⌊s.level ^ (1 / 4 : ℝ)⌋₊
  have hcut : M ^ 2 ≤ ⌊Real.sqrt s.level⌋₊ := fourth_root_cutoff _ s.one_le_level
  have hmain := selberg_denominator_pair_lower s k M hk hnu hP hcut
  have hlog := log_le_fourth_root_harmonic s.level s.one_le_level
  have hlog0 : 0 ≤ Real.log s.level / 4 := by
    have := Real.log_nonneg s.one_le_level
    linarith
  have hhar0 : 0 ≤ (harmonic M : ℝ) := hlog0.trans hlog
  have hsq : (Real.log s.level / 4) ^ 2 ≤ (harmonic M : ℝ) ^ 2 := by nlinarith
  have hfactor : 0 ≤ (k.totient : ℝ) / k := by positivity
  have hh := mul_le_mul_of_nonneg_left hsq hfactor
  nlinarith

/-- With `level = X^(1/8)`, the denominator is at least
`(φ(k)/k) (log X)^2 / 1024`. -/
theorem selberg_denominator_x_lower (s : SelbergSieve) (k X : ℕ)
    (hk : k ≠ 0) (hX : 1 ≤ X) (hnu : s.nu = pairNu k)
    (hlevel : s.level = (X : ℝ) ^ (1 / 8 : ℝ))
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    ((k.totient : ℝ) / k) * (Real.log X) ^ 2 / 1024 ≤ s.selbergBoundingSum := by
  have h := selberg_denominator_log_lower s k hk hnu hP
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [hlevel, Real.log_rpow hx] at h
  nlinarith

#print axioms selberg_denominator_x_lower
end Erdos821.QuantDenom
