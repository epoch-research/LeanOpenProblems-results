import Submission.Subexponential970
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A refined dyadic reciprocal estimate

This file uses the checked elementary binomial dyadic estimate from
`Subexponential970`, summing it with an integral comparison.  It does not
use either sorry-backed target statement.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold Erdos970Subexp
open Filter

namespace Erdos970GeneralSieve

/-- The harmonic mass of a finite index interval is bounded by the integral
from the preceding index. -/
lemma harmonic_interval_log (m N : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N) :
    (∑ j ∈ Ico m N, (j : ℝ)⁻¹) ≤
      Real.log (((N - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  let a := m - 1
  let b := N - 1
  have hab : a ≤ b := by dsimp [a, b]; omega
  have ha : (0 : ℝ) < a := by
    have : 0 < a := by dsimp [a]; omega
    exact_mod_cast this
  have hb : (0 : ℝ) < b := by
    have : 0 < b := by dsimp [b]; omega
    exact_mod_cast this
  have hint := (inv_antitoneOn_Icc_right ha :
    AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Icc (a : ℝ) (b : ℝ))).sum_le_integral_Ico hab
  rw [integral_inv_of_pos ha hb] at hint
  have hsum := Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ)⁻¹) a b 1
  have ha1 : a + 1 = m := by dsimp [a]; omega
  have hb1 : b + 1 = N := by dsimp [b]; omega
  rw [ha1, hb1] at hsum
  change (∑ j ∈ Ico a b, ((j + 1 : ℕ) : ℝ)⁻¹) = _ at hsum
  rw [← hsum]
  exact hint

/-- Summing the binomial dyadic prime estimate through the harmonic integral. -/
theorem levelMass_log_bound (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (m N : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N) :
    ((∑ j ∈ Ico m N, levelMass R j : ℚ) : ℝ) ≤
      2 * Real.log (((N - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  have hpoint (j : ℕ) (hj : j ∈ Ico m N) :
      levelMass R j ≤ (2 : ℚ) / j := by
    have hj0 : (0 : ℚ) < j := by
      have hjm := (Finset.mem_Ico.mp hj).1
      exact_mod_cast (show 0 < j by omega)
    apply (le_div_iff₀ hj0).mpr
    have h := levelMass_mul_le_two R hR j
    nlinarith
  have hpointR (j : ℕ) (hj : j ∈ Ico m N) :
      (levelMass R j : ℝ) ≤ (2 : ℝ) * (j : ℝ)⁻¹ := by
    have h := hpoint j hj
    have hc : (levelMass R j : ℝ) ≤ (((2 : ℚ) / j : ℚ) : ℝ) := Rat.cast_le.mpr h
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, div_eq_mul_inv] using hc
  have hsum := Finset.sum_le_sum hpointR
  have hlog := harmonic_interval_log m N hm hmN
  rw [← Finset.mul_sum] at hsum
  have heq : ((∑ j ∈ Ico m N, levelMass R j : ℚ) : ℝ) =
      ∑ j ∈ Ico m N, (levelMass R j : ℝ) := Rat.cast_sum _ _
  rw [heq]
  nlinarith

/-- A tail split with the dyadic levels summed by a logarithmic integral. -/
theorem tail_mass_log (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (m N k : ℕ) (hcard : R.card ≤ k) (hm : 2 ≤ m) (hmN : m ≤ N)
    (hlo : ∀ p ∈ R, 2 ^ m < p) :
    ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) ≤
      2 * Real.log (((N - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) +
        (k : ℝ) / ((2 ^ N : ℕ) : ℝ) := by
  have hq := tail_mass_split R hR m N k hcard hlo
  have hr : ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) ≤
      ((∑ j ∈ Ico m N, levelMass R j : ℚ) : ℝ) +
        (k : ℝ) / ((2 ^ N : ℕ) : ℝ) := by
    have hc := (Rat.cast_le.mpr hq :
      ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) ≤
      (((∑ j ∈ Ico m N, levelMass R j : ℚ) +
        (k : ℚ) / ((2 ^ N : ℕ) : ℚ) : ℚ) : ℝ))
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast] using hc
  have hm := levelMass_log_bound R hR m N hm hmN
  linarith

/-- A concrete rigorous logarithmic estimate, obtained by six terms of the
positive atanh series and its elementary remainder. -/
lemma log_ratio_numerical :
    2 * Real.log ((1648721 : ℝ) / 1000000) ≤ (99999973 : ℝ) / 100000000 := by
  have h := Real.log_div_le_sum_range_add
    (x := (648721 : ℝ) / 2648721) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- An exponent very close to the limit `exp(-1/2)` of this dyadic argument. -/
def cutoffNearLimit (k : ℕ) : ℕ := 2 ^ ((606531 * Nat.log 2 k) / 1000000)

/-- Uniformly for every set of at most `k` primes above the cutoff, the
reciprocal mass is at most `1 - 1/4194304`. -/
theorem tail_reciprocal_near_limit (k : ℕ) (hk : 100000000 ≤ Nat.log 2 k)
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (hcard : R.card ≤ k)
    (hlo : ∀ p ∈ R, cutoffNearLimit k < p) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ (4194303 : ℚ) / 4194304 := by
  let n := Nat.log 2 k
  let m := 606531 * n / 1000000
  let N := n + 28
  have hn : 100000000 ≤ n := hk
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmN : m ≤ N := by dsimp [m, N]; omega
  have hratioNat : 1000000 * (N - 1) ≤ 1648721 * (m - 1) := by
    dsimp [N, m]
    omega
  have hnum : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 0 < N - 1 := by dsimp [N]; omega
    exact_mod_cast this
  have hden : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hratioCast : (1000000 : ℝ) * ((N - 1 : ℕ) : ℝ) ≤
      1648721 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hratioNat
  have hratio : ((N - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤
      (1648721 : ℝ) / 1000000 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hlog := Real.log_le_log (div_pos hnum hden) hratio
  have hkpow : k ≤ 2 ^ (n + 1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hpowEq : 2 ^ N = 134217728 * 2 ^ (n + 1) := by
    dsimp [N]
    rw [show n + 28 = (n + 1) + 27 by omega, pow_add]
    norm_num
    ring
  have hlargeNat : 134217728 * k ≤ 2 ^ N := by
    rw [hpowEq]
    exact Nat.mul_le_mul_left 134217728 hkpow
  have hlarge : (134217728 : ℝ) * k ≤ ((2 ^ N : ℕ) : ℝ) := by
    exact_mod_cast hlargeNat
  have hpowpos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hbig : (k : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤ 1 / 134217728 := by
    apply (div_le_iff₀ hpowpos).mpr
    linarith
  have htail := tail_mass_log R hR m N k hcard hm hmN
    (by simpa [m, n, cutoffNearLimit] using hlo)
  have hlognum := log_ratio_numerical
  have hreal : ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) ≤
      (4194303 : ℝ) / 4194304 := by linarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hreal

/-- Dyadic cutoff corresponding to an arbitrary real exponent. -/
noncomputable def cutoffReal (α : ℝ) (k : ℕ) : ℕ :=
  2 ^ ⌊α * (Nat.log 2 k : ℝ)⌋₊

/-- The dyadic cutoff does not exceed the corresponding real power. -/
theorem cutoffReal_le_rpow (α : ℝ) (hα : 0 ≤ α) (k : ℕ) (hk : 0 < k) :
    (cutoffReal α k : ℝ) ≤ (k : ℝ) ^ α := by
  let n := Nat.log 2 k
  let m := ⌊α * (n : ℝ)⌋₊
  have hm : (m : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hpow : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  have hlogNat : 2 ^ n ≤ k := Nat.pow_log_le_self 2 (ne_of_gt hk)
  have hlog : (((2 ^ n : ℕ) : ℝ)) ≤ k := by exact_mod_cast hlogNat
  have hconv : (2 : ℝ) ^ (α * (n : ℝ)) = (((2 ^ n : ℕ) : ℝ)) ^ α := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]
    simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (cutoffReal α k : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
      simp only [cutoffReal, n, m, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ (α * (n : ℝ)) := hpow
    _ = (((2 ^ n : ℕ) : ℝ)) ^ α := hconv
    _ ≤ (k : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hlog hα

/-- The partial sieve has a fixed reciprocal-mass gap at *every* real
exponent `α` satisfying `0 < α ≤ 1` and `2 log(1/α) < 1`.
The gap multiplier and threshold may depend on `α`, but not on `k` or `R`. -/
theorem eventual_reciprocal_gap (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : 2 * Real.log (1 / α) < 1) :
    ∃ B M : ℕ, 0 < B ∧ 2 ≤ M ∧ ∀ k : ℕ, M ≤ Nat.log 2 k →
      ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → R.card ≤ k →
        (∀ p ∈ R, cutoffReal α k < p) →
          (1 : ℚ) ≤ (B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) := by
  have hinvpos : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
  have hinvexp : 1 / α < Real.exp (1 / 2) := by
    apply (Real.log_lt_iff_lt_exp hinvpos).mp
    linarith
  let r : ℝ := (1 / α + Real.exp (1 / 2)) / 2
  have hrlo : 1 / α < r := by dsimp [r]; linarith
  have hrhi : r < Real.exp (1 / 2) := by dsimp [r]; linarith
  have hrpos : 0 < r := lt_trans hinvpos hrlo
  have hlogr : 2 * Real.log r < 1 := by
    have h := (Real.log_lt_iff_lt_exp hrpos).mpr hrhi
    linarith
  let δ : ℝ := 1 - 2 * Real.log r
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (2 / δ)
  have hBposR : (0 : ℝ) < B := lt_trans (div_pos (by norm_num) hδ) hB
  have hBpos : 0 < B := by exact_mod_cast hBposR
  have hgap : (2 : ℝ) / B < δ := by
    have hB' : (2 : ℝ) < B * δ := (div_lt_iff₀ hδ).mp hB
    exact (div_lt_iff₀ hBposR).mpr (by nlinarith)
  let z : ℝ := r * α - 1
  have hz : 0 < z := by
    have h := (div_lt_iff₀ hα).mp hrlo
    dsimp [z]
    nlinarith
  obtain ⟨M1, hM1⟩ := exists_nat_gt (((B : ℝ) + 2 * r) / z)
  obtain ⟨M2, hM2⟩ := exists_nat_gt (2 / α)
  let M := max 2 (max M1 M2)
  have hM : 2 ≤ M := le_max_left _ _
  refine ⟨B, M, hBpos, hM, ?_⟩
  intro k hk R hR hcard hlo
  let n := Nat.log 2 k
  let m := ⌊α * (n : ℝ)⌋₊
  let N := n + B + 1
  have hn1Nat : M1 ≤ n := (le_max_left M1 M2).trans ((le_max_right 2 _).trans hk)
  have hn2Nat : M2 ≤ n := (le_max_right M1 M2).trans ((le_max_right 2 _).trans hk)
  have hn1 : (M1 : ℝ) ≤ n := by exact_mod_cast hn1Nat
  have hn2 : (M2 : ℝ) ≤ n := by exact_mod_cast hn2Nat
  have hlarge : (B : ℝ) + 2 * r < z * n := by
    have h := (div_lt_iff₀ hz).mp hM1
    have hh := mul_le_mul_of_nonneg_left hn1 (le_of_lt hz)
    linarith
  have htwo : (2 : ℝ) < α * n := by
    have h := (div_lt_iff₀ hα).mp hM2
    have hh := mul_le_mul_of_nonneg_left hn2 (le_of_lt hα)
    linarith
  have hm : 2 ≤ m := by
    apply (Nat.le_floor_iff (show 0 ≤ α * (n : ℝ) by positivity)).mpr
    norm_num
    linarith
  have hmle : m ≤ n := by
    have hfloor : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hh := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hmR : (m : ℝ) ≤ n := by nlinarith
    exact_mod_cast hmR
  have hmN : m ≤ N := by dsimp [N]; omega
  have hden : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hnum : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 0 < N - 1 := by dsimp [N]; omega
    exact_mod_cast this
  have hfloor : α * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscaled := mul_le_mul_of_nonneg_left hfloor.le hrpos.le
  have hnumEq : ((N - 1 : ℕ) : ℝ) = (n : ℝ) + B := by
    have hN : N - 1 = n + B := by simp [N]
    simp only [hN, Nat.cast_add]
  have hdenEq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    simp
  have hnum_le : ((N - 1 : ℕ) : ℝ) ≤ r * ((m - 1 : ℕ) : ℝ) := by
    rw [hnumEq, hdenEq]
    dsimp [z] at hlarge
    nlinarith
  have hratio : ((N - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ r :=
    (div_le_iff₀ hden).mpr hnum_le
  have hlog := Real.log_le_log (div_pos hnum hden) hratio
  have hkpow : k ≤ 2 ^ (n + 1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hpowEq : 2 ^ N = 2 ^ B * 2 ^ (n + 1) := by
    dsimp [N]
    rw [show n + B + 1 = (n + 1) + B by omega, pow_add]
    ring
  have hlargeNat : B * k ≤ 2 ^ N := by
    calc
      B * k ≤ 2 ^ B * k := Nat.mul_le_mul_right k Nat.lt_two_pow_self.le
      _ ≤ 2 ^ B * 2 ^ (n + 1) := Nat.mul_le_mul_left _ hkpow
      _ = 2 ^ N := hpowEq.symm
  have hlargeR : (B : ℝ) * k ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hlargeNat
  have hpowpos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hbig : (k : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤ 1 / (B : ℝ) := by
    apply (div_le_div_iff₀ hpowpos hBposR).mpr
    nlinarith
  have htail := tail_mass_log R hR m N k hcard hm hmN
    (by simpa [m, n, cutoffReal] using hlo)
  have hrec : (1 : ℝ) / B ≤ 1 - ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) := by
    dsimp [δ] at hgap
    have hgap' : (1 : ℝ) / B + 1 / B < 1 - 2 * Real.log r := by
      convert hgap using 1; ring
    linarith
  have hreal : (1 : ℝ) ≤ (B : ℝ) *
      (1 - ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ)) := by
    have h := (div_le_iff₀ hBposR).mp hrec
    nlinarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_one, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast] using hreal

/-- The admissible logarithmic condition is equivalent to being above the
natural limit `exp(-1/2)` for this dyadic-binomial argument. -/
lemma log_condition_of_exp_lt (α : ℝ) (h : Real.exp (-(1 / 2 : ℝ)) < α) :
    0 < α ∧ 2 * Real.log (1 / α) < 1 := by
  have hα : 0 < α := lt_trans (Real.exp_pos _) h
  have hinv : 1 / α < Real.exp (1 / 2) := by
    have hh := one_div_lt_one_div_of_lt (Real.exp_pos (-(1 / 2 : ℝ))) h
    simpa only [one_div, Real.exp_neg, inv_inv] using hh
  have hlog := (Real.log_lt_iff_lt_exp (one_div_pos.mpr hα)).mpr hinv
  exact ⟨hα, by linarith⟩

/-- For any exponent satisfying the logarithmic condition, the uniform
function admits a bound with the core-size polynomial factor. -/
theorem uniform_power_core (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : 2 * Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) * (⌈(k : ℝ) ^ α⌉₊ + 1) *
          2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
  obtain ⟨B, M, hBpos, hM, htail⟩ := eventual_reciprocal_gap α hα hα1 hcrit
  apply uniformize_sieve_bound B (2 ^ M) (fun k ↦ ⌈(k : ℝ) ^ α⌉₊)
  intro k hk
  have hklog : M ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hk
  have hsieve := isBound_of_tail B k (cutoffReal α k) (htail k hklog)
  have hfun : jacobsthalFunction k ≤ sieveLength B k (cutoffReal α k) :=
    Nat.sInf_le hsieve
  have ht : cutoffReal α k ≤ ⌈(k : ℝ) ^ α⌉₊ :=
    Nat.cast_le.mp ((cutoffReal_le_rpow α hα.le k hkpos).trans (Nat.le_ceil _))
  calc
    jacobsthalFunction k ≤ sieveLength B k (cutoffReal α k) := hfun
    _ ≤ B * (k + 1) * (⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
      unfold sieveLength
      gcongr
      norm_num

/-- For `0 < α ≤ 1`, the ceiling of `k^α` never exceeds `k`. -/
lemma ceil_rpow_le_self (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ⌈(k : ℝ) ^ α⌉₊ ≤ k := by
  by_cases hk : k = 0
  · subst k
    simp [Real.zero_rpow (ne_of_gt hα)]
  · have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    apply Nat.ceil_le.mpr
    have h := Real.rpow_le_rpow_of_exponent_le hk1 hα1
    simpa using h

/-- Uniform subexponential upper bounds hold for every real exponent above
`exp(-1/2)` and at most one.  The `1/3` is the elementary mod-6 wheel. -/
theorem uniform_power_bound (α : ℝ)
    (hα : Real.exp (-(1 / 2 : ℝ)) < α) (hα1 : α ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
  have hc := log_condition_of_exp_lt α hα
  obtain ⟨C, hC, hbound⟩ := uniform_power_core α hc.1 hα1 hc.2
  refine ⟨C, hC, ?_⟩
  intro k
  calc
    jacobsthalFunction k ≤ C * (k + 1) * (⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := hbound k
    _ ≤ C * (k + 1) * (k + 1) * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
      gcongr
      exact ceil_rpow_le_self α hc.1 hα1 k
    _ = C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by ring

/-- A logarithm is dominated by any power whose exponent is at least `1/2`. -/
lemma log_add_one_le_four_rpow (α : ℝ) (hα : (1 : ℝ) / 2 ≤ α)
    (k : ℕ) (hk : 0 < k) :
    Real.log ((k : ℝ) + 1) ≤ 4 * (k : ℝ) ^ α := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    simpa using h
  have hkpow0 : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have hpow : ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) ≤
      2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) ≤ (2 * (k : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hpow2 hkpow0
  have hmono : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hk1 hα
  have hlog := Real.log_le_rpow_div (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  nlinarith

/-- Absorb the polynomial factor of a uniform power-sieve bound into the
exponential, without changing its power exponent. -/
theorem exp_of_uniform_power (α : ℝ) (hα : (1 : ℝ) / 2 ≤ α)
    (hbound : ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * (k : ℝ) ^ α) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  refine ⟨(C : ℝ) + 12, by positivity, ?_⟩
  intro k hk
  let X : ℝ := (k : ℝ) ^ α
  let q : ℕ := ⌈X⌉₊
  let e : ℕ := q / 3 + 2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hX : (1 : ℝ) ≤ X := Real.one_le_rpow hk1 (by linarith)
  have hX0 : 0 ≤ X := by linarith
  have hlog := log_add_one_le_four_rpow α hα k hk
  change Real.log ((k : ℝ) + 1) ≤ 4 * X at hlog
  have hpoly : ((k : ℝ) + 1) ^ 2 ≤ Real.exp (8 * X) := by
    calc
      ((k : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((k : ℝ) + 1)) := by
        have hh := Real.exp_nat_mul (Real.log ((k : ℝ) + 1)) 2
        rw [Real.exp_log (show (0 : ℝ) < (k : ℝ) + 1 by positivity)] at hh
        norm_num only [Nat.cast_ofNat] at hh
        exact hh.symm
      _ ≤ Real.exp (8 * X) := Real.exp_le_exp.mpr (by linarith)
  have hq : (q : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0).le
  have he : (e : ℝ) ≤ 4 * X := by
    have heNat : e ≤ q + 2 := Nat.add_le_add_right (Nat.div_le_self q 3) 2
    have heReal : (e : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast heNat
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpow : (2 : ℝ) ^ e ≤ Real.exp (4 * X) := by
    calc
      (2 : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (4 * X) := Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
        linarith)
  have hCX : (C : ℝ) ≤ (C : ℝ) * X := by
    nlinarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))]
  have hconst : (C : ℝ) ≤ Real.exp ((C : ℝ) * X) := by
    calc
      (C : ℝ) ≤ Real.exp (C : ℝ) := by linarith [Real.add_one_le_exp (C : ℝ)]
      _ ≤ Real.exp ((C : ℝ) * X) := Real.exp_le_exp.mpr hCX
  have hreal : (jacobsthalFunction k : ℝ) ≤
      (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := by
    have hh := hbound k
    change jacobsthalFunction k ≤ C * (k + 1) ^ 2 * 2 ^ e at hh
    exact_mod_cast hh
  calc
    (jacobsthalFunction k : ℝ) ≤
        (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := hreal
    _ ≤ Real.exp ((C : ℝ) * X) * Real.exp (8 * X) * Real.exp (4 * X) := by gcongr
    _ = Real.exp (((C : ℝ) + 12) * X) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- In particular `h(k) ≤ exp(O(k^α))` for every fixed real
`exp(-1/2) < α ≤ 1`.  Taking any such `α < 1` gives the requested
unconditional subexponential progress. -/
theorem uniform_exp_bound (α : ℝ)
    (hα : Real.exp (-(1 / 2 : ℝ)) < α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * (k : ℝ) ^ α) := by
  have he : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  apply exp_of_uniform_power α (he.trans hα.le)
  exact uniform_power_bound α hα hα1

/-- The logarithmic condition also implies the equivalent exponential one. -/
lemma exp_lt_of_log_condition (α : ℝ) (hα : 0 < α)
    (hcrit : 2 * Real.log (1 / α) < 1) :
    Real.exp (-(1 / 2 : ℝ)) < α := by
  have hinv : 1 / α < Real.exp (1 / 2) := by
    apply (Real.log_lt_iff_lt_exp (one_div_pos.mpr hα)).mp
    linarith
  have hh := one_div_lt_one_div_of_lt (one_div_pos.mpr hα) hinv
  simpa only [one_div, ← Real.exp_neg, inv_inv] using hh

/-- `0.606531` is rigorously above the dyadic threshold, as certified by the
six-term logarithmic estimate. -/
lemma near_limit_above_threshold :
    Real.exp (-(1 / 2 : ℝ)) < (606531 : ℝ) / 1000000 := by
  apply exp_lt_of_log_condition _ (by norm_num)
  have hratio : 1 / ((606531 : ℝ) / 1000000) ≤ (1648721 : ℝ) / 1000000 := by
    norm_num
  have hlog := Real.log_le_log (show (0 : ℝ) < 1 / ((606531 : ℝ) / 1000000) by norm_num) hratio
  linarith [log_ratio_numerical]

/-- A fully explicit, though extremely large-threshold, bound. -/
theorem near_limit_is_bound (k : ℕ) (hk : 100000000 ≤ Nat.log 2 k) :
    IsJacobsthalBound k (sieveLength 4194304 k (cutoffNearLimit k)) := by
  apply isBound_of_tail
  intro R hR hcard hlo
  have h := tail_reciprocal_near_limit k hk R hR hcard hlo
  norm_num
  linarith

lemma cutoffNearLimit_le_ceil (k : ℕ) (hk : 0 < k) :
    cutoffNearLimit k ≤ ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ := by
  have h := dyadic_cutoff_le_rpow 606531 1000000 k (by decide) hk
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

/-- The explicit large-`k` estimate, expressed with the real-power cutoff. -/
theorem near_limit_function_explicit (k : ℕ) (hk : 100000000 ≤ Nat.log 2 k) :
    jacobsthalFunction k ≤
      4194304 * (k + 1) * (⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ / 3 + 2) := by
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    simp at hk
  have ht := cutoffNearLimit_le_ceil k hkpos
  have hbound : jacobsthalFunction k ≤ sieveLength 4194304 k (cutoffNearLimit k) :=
    Nat.sInf_le (near_limit_is_bound k hk)
  calc
    jacobsthalFunction k ≤ sieveLength 4194304 k (cutoffNearLimit k) := hbound
    _ ≤ 4194304 * (k + 1) * (⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ / 3 + 2) := by
      unfold sieveLength
      gcongr
      norm_num

/-- A concrete uniform polynomial-times-exponential corollary. -/
theorem uniform_near_limit :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) ^ 2 *
        2 ^ (⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ / 3 + 2) :=
  uniform_power_bound _ near_limit_above_threshold (by norm_num)

/-- A concrete fixed-exponent `exp(O(k^α))` corollary with `α=0.606531`. -/
theorem exp_near_limit :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * (k : ℝ) ^ ((606531 : ℝ) / 1000000)) :=
  uniform_exp_bound _ near_limit_above_threshold (by norm_num)

#print axioms tail_mass_log
#print axioms log_ratio_numerical

#print axioms harmonic_interval_log
#print axioms levelMass_log_bound

end Erdos970GeneralSieve
