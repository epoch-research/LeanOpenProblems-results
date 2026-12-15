import Submission.GPY.PrimePowersCharacters

/-!
# Reduction of maximal BV to von Mangoldt character means

We prove that the higher-prime-power correction is negligible at every fixed
power level strictly below one half.  Consequently an explicit maximal
von-Mangoldt character-mean estimate implies the concrete maximal BV input
used by the GPY reduction.  The character-mean estimate remains unproved
unconditionally.  Later files prove the Vaughan mean-value estimate and
reduce this character mean to small-conductor Siegel–Walfisz.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace GPY.BVViaPsi

open GPY.ScaleBounds GPY.EndpointCharacters GPY.PrimePowersCharacters GPY.BVStandard

/-- Every fixed logarithmic power is negligible relative to any fixed positive
power. -/
theorem tendsto_logScale_pow_div_rpow (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun T : ℕ => logScale T ^ m / (T : ℝ) ^ δ) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun T : ℕ => Real.log (T : ℝ) ^ m / (T : ℝ) ^ δ)
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hδ).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun T : ℕ => (2 : ℝ) ^ m *
      (Real.log (T : ℝ) ^ m / (T : ℝ) ^ δ)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul ((2 : ℝ) ^ m)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with T
    exact div_nonneg (pow_nonneg (le_trans (by norm_num) (logScale_ge_one T)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hlog : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1] with T hT
    have hb : logScale T ≤ 2 * Real.log (T : ℝ) := by dsimp [logScale]; linarith
    have hp := pow_le_pow_left₀ (le_trans (by norm_num) (logScale_ge_one T)) hb m
    have hd := div_le_div_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg T) δ)
    simpa only [mul_pow, mul_div_assoc] using hd

/-- At a fixed power level below `1/2`, a square-root error per modulus has
arbitrarily large logarithmic savings after summing over moduli. -/
theorem eventually_powerLevel_sqrt_error (α : ℝ) (hα : α < 1 / 2)
    (B : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ T : ℕ in atTop,
      ((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ) * (C * Real.sqrt (T : ℝ)) ≤
        (T : ℝ) / logScale T ^ B := by
  let δ : ℝ := 1 / 2 - α
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim := (tendsto_logScale_pow_div_rpow B δ hδ).const_mul C
  have hsmall : Tendsto (fun T : ℕ => C * (logScale T ^ B / (T : ℝ) ^ δ))
      atTop (𝓝 0) := by simpa using hlim
  filter_upwards [eventually_ge_atTop 1, hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with T hT hsmallT
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0 : (0 : ℝ) ≤ T := hTp.le
  have hpowp : 0 < (T : ℝ) ^ δ := Real.rpow_pos_of_pos hTp δ
  have hLp : 0 < logScale T := by have := logScale_ge_one T; linarith
  have hLpow : 0 < logScale T ^ B := pow_pos hLp _
  have hsmall' : C * logScale T ^ B ≤ (T : ℝ) ^ δ := by
    have hh : C * logScale T ^ B / (T : ℝ) ^ δ ≤ 1 := by
      simpa only [mul_div_assoc] using hsmallT
    have := (div_le_iff₀ hpowp).mp hh
    simpa only [one_mul] using this
  have hfloor : ((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (T : ℝ) ^ α :=
    Nat.floor_le (Real.rpow_nonneg hT0 _)
  have hprod : (T : ℝ) ^ α * Real.sqrt (T : ℝ) * (T : ℝ) ^ δ = (T : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTp, ← Real.rpow_add hTp]
    have he : α + 1 / 2 + δ = 1 := by dsimp [δ]; ring
    rw [he, Real.rpow_one]
  have hbound1 := mul_le_mul_of_nonneg_right hfloor
    (mul_nonneg hC (Real.sqrt_nonneg (T : ℝ)))
  have hbound2 := mul_le_mul_of_nonneg_right hsmall'
    (mul_nonneg (Real.rpow_nonneg hT0 α) (Real.sqrt_nonneg (T : ℝ)))
  apply (le_div_iff₀ hLpow).2
  calc
    _ ≤ ((T : ℝ) ^ α * (C * Real.sqrt (T : ℝ))) * logScale T ^ B :=
      mul_le_mul_of_nonneg_right hbound1 hLpow.le
    _ = (C * logScale T ^ B) * ((T : ℝ) ^ α * Real.sqrt (T : ℝ)) := by ring
    _ ≤ (T : ℝ) ^ δ * ((T : ℝ) ^ α * Real.sqrt (T : ℝ)) := hbound2
    _ = (T : ℝ) ^ α * Real.sqrt (T : ℝ) * (T : ℝ) ^ δ := by ring
    _ = (T : ℝ) := hprod

/-- **Unproved von-Mangoldt character-mean input**.  This is an explicit
sufficient hypothesis for the BV statement below; it is not claimed to follow
from the large sieve alone. -/
def PowerLevelPsiCharacterMean : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ B : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊(T : ℝ) ^ α⌋₊,
        (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ)) ≤
          C * (T : ℝ) / logScale T ^ B

/-- The von Mangoldt character mean implies the corresponding prime-log
character mean: higher prime powers are negligible at this level. -/
theorem characterMean_of_psiCharacterMean (hmean : PowerLevelPsiCharacterMean) :
    PowerLevelCharacterMean := by
  intro α hα hα' B
  obtain ⟨C, hC, hmain⟩ := hmean α hα hα' B
  obtain ⟨D, hD, hDerror⟩ := higherPrefix_le_sqrt
  refine ⟨C + 1, by linarith, ?_⟩
  have hsmall := eventually_powerLevel_sqrt_error α hα' B D hD
  filter_upwards [hmain, hsmall] with T hmainT hsmallT
  let Q := ⌊(T : ℝ) ^ α⌋₊
  have hdiff : (Q : ℝ) * higherPrefix T ≤ (T : ℝ) / logScale T ^ B := by
    exact (mul_le_mul_of_nonneg_left (hDerror T) (Nat.cast_nonneg Q)).trans hsmallT
  calc
    _ ≤ (∑ q ∈ Finset.Icc 1 Q,
        (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ)) +
          (Q : ℝ) * higherPrefix T := characterMean_sum_le_psiMean_add T Q
    _ ≤ C * (T : ℝ) / logScale T ^ B + (T : ℝ) / logScale T ^ B :=
      add_le_add hmainT hdiff
    _ = (C + 1) * (T : ℝ) / logScale T ^ B := by ring

/-- The explicit von Mangoldt character mean is sufficient for the GPY
power-level maximal BV hypothesis. -/
theorem powerBV_of_psiCharacterMean (hmean : PowerLevelPsiCharacterMean) :
    PowerLevelEndpointBV :=
  powerBV_of_characterMean (characterMean_of_psiCharacterMean hmean)

#print axioms tendsto_logScale_pow_div_rpow
#print axioms eventually_powerLevel_sqrt_error
#print axioms characterMean_of_psiCharacterMean
#print axioms powerBV_of_psiCharacterMean

end GPY.BVViaPsi
