import Submission.GPY.SmallConductors

/-!
# Power-level large-conductor savings from a Vaughan mean

This proves the elementary asymptotic deduction from the explicit
Vaughan maximal mean-value proposition to arbitrarily large logarithmic
savings on primitive conductors above a suitable power of `log T`, up to any
fixed level `T^α` with `α < 1/2`.  The analytic mean-value input is a
hypothesis here and is proved unconditionally later in `GPY.VaughanMean`.
-/

open Filter Finset Real
open scoped BigOperators Topology

set_option maxHeartbeats 1500000

namespace GPY.LargeConductors

open GPY.ScaleBounds GPY.BVViaPsi GPY.BVViaPrimitive GPY.ConductorDecomposition
open GPY.VaughanReduction

/-- Any fixed power below one is smaller than `T` divided by any fixed
logarithmic power, eventually. -/
theorem eventually_rpow_le_div_logScale (γ : ℝ) (hγ : γ < 1) (m : ℕ) :
    ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ γ ≤ (T : ℝ) / logScale T ^ m := by
  let δ : ℝ := 1 - γ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsmall := tendsto_logScale_pow_div_rpow m δ hδ
  filter_upwards [eventually_ge_atTop 1,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with T hT hsmallT
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0 : (0 : ℝ) ≤ T := hTp.le
  have hLp : 0 < logScale T := by have := logScale_ge_one T; linarith
  have hLpow : 0 < logScale T ^ m := pow_pos hLp _
  have hpowp : 0 < (T : ℝ) ^ δ := Real.rpow_pos_of_pos hTp δ
  have hsmall' : logScale T ^ m ≤ (T : ℝ) ^ δ := by
    have := (div_le_iff₀ hpowp).mp hsmallT
    simpa only [one_mul] using this
  apply (le_div_iff₀ hLpow).2
  calc
    _ ≤ (T : ℝ) ^ γ * (T : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hsmall' (Real.rpow_nonneg hT0 γ)
    _ = (T : ℝ) := by
      rw [← Real.rpow_add hTp]
      have he : γ + δ = 1 := by dsimp [δ]; ring
      rw [he, Real.rpow_one]

/-- The mixed term in the relaxed Vaughan bound also has a power saving at
any fixed level below one half. -/
theorem eventually_mixed_power_error (α : ℝ) (hα : α < 1 / 2) (m : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      (T : ℝ) ^ (3 / 4 : ℝ) *
        Real.sqrt (((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ)) ≤
          (T : ℝ) / logScale T ^ m := by
  have hγ : (3 / 4 : ℝ) + α * (1 / 2 : ℝ) < 1 := by linarith
  have hsmall := eventually_rpow_le_div_logScale ((3 / 4 : ℝ) + α * (1 / 2)) hγ m
  filter_upwards [eventually_ge_atTop 1, hsmall] with T hT hsmallT
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0 : (0 : ℝ) ≤ T := hTp.le
  have hfloor : ((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (T : ℝ) ^ α :=
    Nat.floor_le (Real.rpow_nonneg hT0 _)
  have hsqrt : Real.sqrt (((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ)) ≤
      (T : ℝ) ^ (α * (1 / 2 : ℝ)) := by
    have h := Real.sqrt_le_sqrt hfloor
    simpa only [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0] using h
  have hm := mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hT0 (3 / 4 : ℝ))
  calc
    _ ≤ (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (α * (1 / 2 : ℝ)) := hm
    _ = (T : ℝ) ^ ((3 / 4 : ℝ) + α * (1 / 2)) := by rw [Real.rpow_add hTp]
    _ ≤ _ := hsmallT

/-- A floored positive logarithmic power is eventually at least half the
unfloored power. -/
theorem eventually_half_log_power_le_floor (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ T : ℕ in atTop,
      logScale T ^ D / 2 ≤ ((⌊logScale T ^ D⌋₊ : ℕ) : ℝ) := by
  have hlarge := GPY.PrimeAsymptoticReduction.tendsto_logScale_atTop.eventually_ge_atTop 2
  filter_upwards [hlarge] with T hlargeT
  have hL1 : 1 ≤ logScale T := logScale_ge_one T
  have hp : logScale T ≤ logScale T ^ D := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL1 hD)
  have hfloor := Nat.lt_floor_add_one (logScale T ^ D)
  linarith

/-- Vaughan's mean, if proved, supplies the large-conductor mean with any
prescribed logarithmic saving.  The threshold exponent depends only on the
saving and on the constants in that mean. -/
theorem large_primitive_mean_of_vaughan (hV : VaughanPrimitiveMaximalMean)
    (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) (B : ℕ) :
    ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ Finset.Ioc ⌊logScale T ^ D⌋₊ ⌊(T : ℝ) ^ α⌋₊,
        primitiveWeighted T q) ≤ C * (T : ℝ) / logScale T ^ B := by
  obtain ⟨C, K, hC, hbound⟩ := hV
  let m : ℕ := B + K + 1
  let D : ℕ := m + 1
  refine ⟨D, 10 * C, by positivity, ?_⟩
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hfloor := eventually_half_log_power_le_floor D hD
  have hsmall1 := eventually_powerLevel_sqrt_error α hα' m 1 (by norm_num)
  have hsmall2 := eventually_mixed_power_error α hα' m
  have hsmall3 := eventually_rpow_le_div_logScale (11 / 12 : ℝ) (by norm_num) m
  filter_upwards [eventually_ge_atTop 2, hfloor, hsmall1, hsmall2, hsmall3] with
    T hT hfloorT hsmall1T hsmall2T hsmall3T
  let L := logScale T
  let J := ⌊L ^ D⌋₊
  let Q := ⌊(T : ℝ) ^ α⌋₊
  have hL1 : 1 ≤ L := logScale_ge_one T
  have hLp : 0 < L := by linarith
  have hLpow : 0 < L ^ m := pow_pos hLp _
  have hDpow : 0 < L ^ D := pow_pos hLp _
  have hJpos : 0 < J := by
    have hhalf : 0 < L ^ D / 2 := by positivity
    have hJr : (0 : ℝ) < J := lt_of_lt_of_le hhalf hfloorT
    exact_mod_cast hJr
  have hJ : 1 ≤ J := by omega
  have hQ : Q ≤ T := floor_power_le_self α (by linarith) T (by omega)
  have hlogQ : logScale Q ≤ L := logScale_mono_nat hQ (by omega)
  have hlogfactor : 1 + logScale Q ≤ 2 * L := by linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hterm1 : (T : ℝ) / (J : ℝ) ≤ 2 * ((T : ℝ) / L ^ m) := by
    have hden : L ^ D / 2 ≤ (J : ℝ) := hfloorT
    have hdenpos : 0 < L ^ D / 2 := by positivity
    have hdiv := div_le_div_of_nonneg_left hT0 hdenpos hden
    have hpowle : L ^ m ≤ L ^ D := by
      apply pow_le_pow_right₀ hL1
      dsimp [D]
      omega
    have hdiv2 : (T : ℝ) / L ^ D ≤ (T : ℝ) / L ^ m :=
      div_le_div_of_nonneg_left hT0 hLpow hpowle
    calc
      _ ≤ (T : ℝ) / (L ^ D / 2) := hdiv
      _ = 2 * ((T : ℝ) / L ^ D) := by ring
      _ ≤ 2 * ((T : ℝ) / L ^ m) := by linarith
  have hterm2 : Real.sqrt (T : ℝ) * (Q : ℝ) ≤ (T : ℝ) / L ^ m := by
    simpa only [one_mul, mul_comm] using hsmall1T
  have hterm3 : (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) ≤ (T : ℝ) / L ^ m := hsmall2T
  have hterm4 : (T : ℝ) ^ (11 / 12 : ℝ) ≤ (T : ℝ) / L ^ m := hsmall3T
  let V : ℝ := (T : ℝ) / (J : ℝ) + Real.sqrt (T : ℝ) * (Q : ℝ) +
    (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) + (T : ℝ) ^ (11 / 12 : ℝ)
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hVbound : V ≤ 5 * ((T : ℝ) / L ^ m) := by
    dsimp [V]
    linarith
  have hfac0 : 0 ≤ 1 + logScale Q := by have := logScale_ge_one Q; linarith
  have hmain := primitiveWeighted_tail_le_of_vaughan C K hC hbound T J Q hT hJ hQ
  calc
    _ ≤ (C * L ^ K * V) * (1 + logScale Q) := hmain
    _ ≤ (C * L ^ K * (5 * ((T : ℝ) / L ^ m))) * (2 * L) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hVbound (mul_nonneg hC (pow_nonneg hLp.le _))
      · exact hlogfactor
      · exact hfac0
      · positivity
    _ = (10 * C) * (T : ℝ) / L ^ B := by
      dsimp [m]
      rw [pow_add, pow_succ]
      field_simp
      <;> ring

#print axioms eventually_rpow_le_div_logScale
#print axioms eventually_mixed_power_error
#print axioms eventually_half_log_power_le_floor
#print axioms large_primitive_mean_of_vaughan

end GPY.LargeConductors
