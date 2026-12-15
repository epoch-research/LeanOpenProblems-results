import Submission.GPY.ConductorDecomposition

/-!
# From primitive character means to the power-level BV input

The finite conductor decomposition reduces all-character means to a weighted
mean over primitive characters plus a logarithmic prime-power correction.  At
any fixed level `T^α` with `α < 1`, the correction is negligible by an
arbitrary power of the logarithm.  Thus the explicitly stated primitive
character mean below is sufficient for the maximal BV input.  It is proved
later by Vaughan's mean value estimate for large conductors and
Siegel–Walfisz for small conductors.
-/

open Filter Finset Real
open scoped BigOperators Topology

set_option maxHeartbeats 1000000

namespace GPY.BVViaPrimitive

open GPY.ScaleBounds GPY.BVViaPsi GPY.BVStandard GPY.PrimePowersCharacters
open GPY.ConductorDecomposition

/-- The integer base-two logarithm is bounded by a fixed multiple of the
natural logarithmic scale. -/
theorem natLog_two_le_logScale (T : ℕ) :
    (Nat.log 2 T : ℝ) ≤ (Real.log 2)⁻¹ * logScale T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.natLog_le_logb T 2
  change (Nat.log 2 T : ℝ) ≤ Real.log (T : ℝ) / Real.log 2 at h
  have ht : Real.log (T : ℝ) ≤ logScale T := by dsimp [logScale]; linarith
  have hdiv := div_le_div_of_nonneg_right ht hlog2.le
  calc
    _ ≤ Real.log (T : ℝ) / Real.log 2 := h
    _ ≤ logScale T / Real.log 2 := hdiv
    _ = _ := by ring

/-- At fixed exponent at most one, the floored power level is no larger than
the endpoint once the endpoint is positive. -/
theorem floor_power_le_self (α : ℝ) (hα : α ≤ 1) (T : ℕ) (hT : 1 ≤ T) :
    ⌊(T : ℝ) ^ α⌋₊ ≤ T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hfloor := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg T) α)
  have hp : (T : ℝ) ^ α ≤ (T : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hα
  exact_mod_cast hfloor.trans hp

/-- Natural logarithmic scales are monotone for positive endpoints (with the
convention `log 0 = 0`). -/
theorem logScale_mono_nat {Q T : ℕ} (hQT : Q ≤ T) (hT : 1 ≤ T) :
    logScale Q ≤ logScale T := by
  by_cases hQ : Q = 0
  · subst Q
    simp only [logScale, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg T
    linarith
  · have hlog : Real.log (Q : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ) (by exact_mod_cast hQT)
    dsimp [logScale]
    linarith

/-- The conductor-lifting correction has arbitrarily large logarithmic
savings at every fixed power level below one. -/
theorem eventually_powerLevel_induced_error (α : ℝ) (hα : α < 1) (B : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      ((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ) *
        ((Nat.log 2 T : ℝ) * Real.log ((⌊(T : ℝ) ^ α⌋₊ : ℕ) : ℝ)) ≤
          (T : ℝ) / logScale T ^ B := by
  let δ : ℝ := 1 - α
  let C : ℝ := (Real.log 2)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hC : 0 ≤ C := by dsimp [C]; exact inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hlim := (tendsto_logScale_pow_div_rpow (B + 2) δ hδ).const_mul C
  have hsmall : Tendsto (fun T : ℕ => C * (logScale T ^ (B + 2) / (T : ℝ) ^ δ))
      atTop (𝓝 0) := by simpa using hlim
  filter_upwards [eventually_ge_atTop 1,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with T hT hsmallT
  let Q := ⌊(T : ℝ) ^ α⌋₊
  let L := logScale T
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0 : (0 : ℝ) ≤ T := hTp.le
  have hLp : 0 < L := by have := logScale_ge_one T; dsimp [L]; linarith
  have hLpow : 0 < L ^ B := pow_pos hLp _
  have hpowp : 0 < (T : ℝ) ^ δ := Real.rpow_pos_of_pos hTp δ
  have hsmall' : C * L ^ (B + 2) ≤ (T : ℝ) ^ δ := by
    have hh : C * L ^ (B + 2) / (T : ℝ) ^ δ ≤ 1 := by
      simpa only [mul_div_assoc] using hsmallT
    have := (div_le_iff₀ hpowp).mp hh
    simpa only [one_mul] using this
  have hQle : Q ≤ T := floor_power_le_self α hα.le T hT
  have hlog : Real.log (Q : ℝ) ≤ L := by
    have h := logScale_mono_nat hQle hT
    dsimp [logScale, L] at *
    linarith
  have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hnatlog : (Nat.log 2 T : ℝ) ≤ C * L := natLog_two_le_logScale T
  have hfloor : (Q : ℝ) ≤ (T : ℝ) ^ α :=
    Nat.floor_le (Real.rpow_nonneg hT0 _)
  have hbound : (Q : ℝ) * ((Nat.log 2 T : ℝ) * Real.log Q) ≤
      (T : ℝ) ^ α * (C * L ^ 2) := by
    have hinner : (Nat.log 2 T : ℝ) * Real.log Q ≤ C * L ^ 2 := by
      have h1 := mul_le_mul hnatlog hlog hlog0 (mul_nonneg hC hLp.le)
      calc
        _ ≤ (C * L) * L := h1
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg Q)).trans
      (mul_le_mul_of_nonneg_right hfloor (mul_nonneg hC (sq_nonneg L)))
  have hprod : (T : ℝ) ^ α * (T : ℝ) ^ δ = (T : ℝ) := by
    rw [← Real.rpow_add hTp]
    have he : α + δ = 1 := by dsimp [δ]; ring
    rw [he, Real.rpow_one]
  apply (le_div_iff₀ hLpow).2
  calc
    _ ≤ ((T : ℝ) ^ α * (C * L ^ 2)) * L ^ B :=
      mul_le_mul_of_nonneg_right hbound hLpow.le
    _ = (T : ℝ) ^ α * (C * L ^ (B + 2)) := by rw [pow_add]; ring
    _ ≤ (T : ℝ) ^ α * (T : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hsmall' (Real.rpow_nonneg hT0 α)
    _ = _ := hprod

/-- **Unproved primitive-character mean** sufficient for BV.  It includes the
centered principal character at conductor one. -/
def PrimitivePowerLevelPsiMean : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ B : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ r ∈ Finset.Icc 1 ⌊(T : ℝ) ^ α⌋₊, primitiveWeighted T r) ≤
        C * (T : ℝ) / logScale T ^ B

/-- The primitive-character mean implies the all-character mean. -/
theorem psiCharacterMean_of_primitiveMean (hprim : PrimitivePowerLevelPsiMean) :
    PowerLevelPsiCharacterMean := by
  intro α hα hα' B
  obtain ⟨C, hC, hmain⟩ := hprim α hα hα' (B + 3)
  refine ⟨C + 1, by linarith, ?_⟩
  have herror := eventually_powerLevel_induced_error α (by linarith) B
  filter_upwards [eventually_ge_atTop 1, hmain, herror] with T hT hmainT herrorT
  let Q := ⌊(T : ℝ) ^ α⌋₊
  let L := logScale T
  have hLp : 0 < L := by have := logScale_ge_one T; dsimp [L]; linarith
  have hQle : Q ≤ T := floor_power_le_self α (by linarith) T hT
  have hlog : logScale Q ≤ L := logScale_mono_nat hQle hT
  have hpow : logScale Q ^ 3 ≤ L ^ 3 :=
    pow_le_pow_left₀ (by have := logScale_ge_one Q; linarith) hlog 3
  have hsum0 : 0 ≤ ∑ r ∈ Finset.Icc 1 Q, primitiveWeighted T r :=
    Finset.sum_nonneg (fun r hr => primitiveWeighted_nonneg _ _)
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hmainbound : logScale Q ^ 3 * (∑ r ∈ Finset.Icc 1 Q, primitiveWeighted T r) ≤
      C * (T : ℝ) / L ^ B := by
    calc
      _ ≤ L ^ 3 * (∑ r ∈ Finset.Icc 1 Q, primitiveWeighted T r) :=
        mul_le_mul_of_nonneg_right hpow hsum0
      _ ≤ L ^ 3 * (C * (T : ℝ) / L ^ (B + 3)) :=
        mul_le_mul_of_nonneg_left hmainT (pow_nonneg hLp.le _)
      _ = _ := by rw [pow_add]; field_simp
  calc
    _ ≤ logScale Q ^ 3 * (∑ r ∈ Finset.Icc 1 Q, primitiveWeighted T r) +
      (Q : ℝ) * ((Nat.log 2 T : ℝ) * Real.log Q) := psiCharacterMean_sum_le_primitive T Q
    _ ≤ C * (T : ℝ) / L ^ B + (T : ℝ) / L ^ B := add_le_add hmainbound herrorT
    _ = _ := by ring

/-- Hence the primitive mean implies the power-level maximal BV input. -/
theorem powerBV_of_primitiveMean (hprim : PrimitivePowerLevelPsiMean) :
    PowerLevelEndpointBV :=
  powerBV_of_psiCharacterMean (psiCharacterMean_of_primitiveMean hprim)

#print axioms natLog_two_le_logScale
#print axioms floor_power_le_self
#print axioms logScale_mono_nat
#print axioms eventually_powerLevel_induced_error
#print axioms psiCharacterMean_of_primitiveMean
#print axioms powerBV_of_primitiveMean

end GPY.BVViaPrimitive
