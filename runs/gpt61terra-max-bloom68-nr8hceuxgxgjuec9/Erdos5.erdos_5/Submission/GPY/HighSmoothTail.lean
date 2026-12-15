import Submission.GPY.ExtremeFrequency
import Submission.GPY.GrowingBox

/-!
# Frequency tails for highly smooth GPY weights

The global polynomial raw Euler bound is sufficient to control the tail
outside the slowly growing box when the logarithmic weight degree is very
large compared with the tuple size.  This high-smoothing regime is not the
critical GPY parameter regime and does not by itself prove small gaps.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 4000000
namespace GPY.HighSmoothTail
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.FrequencyTailBounds GPY.ExtremeFrequency GPY.RawEulerPolynomialBound
open GPY.PoleKernel GPY.GrowingRadius GPY.GrowingBox GPY.RootDensity GPY.SingularConvergence

/-- The degree-sensitive version of the universal two-dimensional tail
bound. -/
theorem norm_frequency_tail_power_le (m : ℕ) (hm : 0 < m) (K B : ℝ)
    (hK : 0 < K) (hB : 0 ≤ B) (F : ℝ × ℝ → ℂ)
    (hF : ∀ z ∈ (frequencyBox K)ᶜ, ‖F z‖ ≤ B * kernelMajorant m z) :
    ‖∫ z in (frequencyBox K)ᶜ, F z ∂(volume.prod volume)‖ ≤
      B * (tailConstant / K ^ m) := by
  have hM := kernelMass_le_first m hm
  have hmul := mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ 4 * Real.exp 1 by positivity)
  have hdiv := div_le_div_of_nonneg_right hmul (pow_nonneg hK.le m)
  exact (norm_frequency_tail_le m hm K B hK hB F hF).trans
    (mul_le_mul_of_nonneg_left hdiv hB)

/-- Degree-sensitive tail for the scaled raw-product integral. -/
theorem scaled_tail_power_le (d u : ℕ) (hu : 0 < u) (ν : ArithmeticFunction ℝ)
    (L K B : ℝ) (hL : 0 < L) (hK : 0 < K) (hB : 0 ≤ B)
    (hraw : ∀ t w : ℝ, ‖rawProduct ν (1 / L) t w‖ ≤ B) :
    ‖∫ z in (frequencyBox K)ᶜ, scaledIntegrand d (d + u) ν L z.1 z.2
        ∂(volume.prod volume)‖ ≤ (L ^ d * B) * (tailConstant / K ^ (d + u)) := by
  have hB' : 0 ≤ L ^ d * B := mul_nonneg (pow_nonneg hL.le _) hB
  apply norm_frequency_tail_power_le (d + u) (by omega) K (L ^ d * B) hK hB'
  intro z hz
  have hb := hraw (z.1 / L) (z.2 / L)
  unfold scaledIntegrand kernelMajorant
  simp only [norm_mul, norm_pow, Complex.norm_of_nonneg hL.le]
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (norm_nonneg (unitKernel (d + u) z.1))
      (norm_nonneg (unitKernel (d + u) z.2))) (pow_nonneg hL.le d))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- Degree-sensitive tail for the pole model. -/
theorem pole_tail_power_le (d u : ℕ) (hu : 0 < u) (σ : ℂ) (K : ℝ) (hK : 0 < K) :
    ‖∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u u 1 1 z.1 z.2
        ∂(volume.prod volume)‖ ≤ ‖σ‖ * (tailConstant / K ^ u) := by
  apply norm_frequency_tail_power_le u hu K ‖σ‖ hK (norm_nonneg _)
  intro z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_pole_le d u z.1 z.2) (norm_nonneg _)

/-- Degree-sensitive actual-minus-model tail bound. -/
theorem difference_tail_power_le (d u : ℕ) (hu : 0 < u) (ν : ArithmeticFunction ℝ)
    (C L K B : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (hK : 0 < K) (hB : 0 ≤ B) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ))
    (hraw : ∀ t w : ℝ, ‖rawProduct ν (1 / L) t w‖ ≤ B) :
    ‖∫ z in (frequencyBox K)ᶜ, frequencyDifference d u ν L σ z
        ∂(volume.prod volume)‖ ≤
      (L ^ d * B) * (tailConstant / K ^ (d + u)) +
        ‖σ‖ * (tailConstant / K ^ u) := by
  have ha := scaledIntegrand_integrable d (d + u) (by omega) ν C L hC hL hν
  have hp := poleIntegrand_integrable d u u hu hu 1 1 (by norm_num)
  have hset : MeasurableSet (frequencyBox K)ᶜ := (measurableSet_frequencyBox K).compl
  have heq : (∫ z in (frequencyBox K)ᶜ, frequencyDifference d u ν L σ z
      ∂(volume.prod volume)) =
      (∫ z in (frequencyBox K)ᶜ, scaledIntegrand d (d + u) ν L z.1 z.2
        ∂(volume.prod volume)) -
      (∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u u 1 1 z.1 z.2
        ∂(volume.prod volume)) := by
    calc
      _ = ∫ z in (frequencyBox K)ᶜ,
          (scaledIntegrand d (d + u) ν L z.1 z.2 -
            σ * poleIntegrand d u u 1 1 z.1 z.2) ∂(volume.prod volume) := by
              apply setIntegral_congr_fun hset
              intro z hz
              exact frequencyDifference_eq d u ν L σ z
      _ = _ := MeasureTheory.integral_sub ha.restrict (hp.const_mul σ).restrict
  rw [heq]
  exact (norm_sub_le _ _).trans
    (add_le_add (scaled_tail_power_le d u hu ν L K B hL hK hB hraw)
      (pole_tail_power_le d u hu σ K hK))

/-- The amount of remaining logarithmic smoothing needed for this elementary
high-frequency argument. -/
def smoothThreshold (k : ℕ) : ℕ := radiusExponent k * (7 * k + 2)

theorem smoothThreshold_pos (k : ℕ) : 0 < smoothThreshold k := by
  dsimp [smoothThreshold]
  exact Nat.mul_pos (radiusExponent_pos k) (by omega)

/-- In the high-smoothing regime the entire tail outside the slowly growing
box is `O_k(1/L)`, uniformly over admissible density bounds and pole
coefficients at most `L`. -/
theorem high_smooth_tail_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ (k d u : ℕ), d ≤ k → smoothThreshold k ≤ u →
      ∀ (ν : ArithmeticFunction ℝ),
        (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ)) →
        ∀ (L : ℝ), 1 ≤ L → ∀ σ : ℂ, ‖σ‖ ≤ L →
          ‖∫ z in (frequencyBox (radius k L))ᶜ,
            frequencyDifference d u ν L σ z ∂(volume.prod volume)‖ ≤
              tailConstant * (C ^ (6 * k) + 1) / L := by
  obtain ⟨C, hC, hraw⟩ := raw_product_polynomial_bound
  refine ⟨C, hC, ?_⟩
  intro k d u hd hu ν hν L hL σ hσ
  let K : ℝ := radius k L
  let B : ℝ := (C * L) ^ (6 * k)
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hK : 1 ≤ K := radius_ge_one k hL
  have hK0 : 0 < K := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu0 : 0 < u := (smoothThreshold_pos k).trans_le hu
  have hνN : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ ((2 * k : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hν p hp
  have hraw' : ∀ t w, ‖rawProduct ν (1 / L) t w‖ ≤ B := by
    intro t w
    have h := hraw (2 * k) ν hνN L hL t w
    simpa only [show 3 * (2 * k) = 6 * k by omega, B] using h
  have hdiff := difference_tail_power_le d u hu0 ν (2 * (k : ℝ)) L K B (by positivity)
    hL0 hK0 hB σ hν hraw'
  have hpower : L ^ (7 * k + 2) ≤ K ^ u := by
    calc
      _ = (K ^ radiusExponent k) ^ (7 * k + 2) := by
        rw [show K ^ radiusExponent k = L from radius_pow_exponent k hL0.le]
      _ = K ^ (smoothThreshold k) := by rw [← pow_mul]; rfl
      _ ≤ K ^ u := pow_le_pow_right₀ hK hu
  have hpower' : L ^ (7 * k + 2) ≤ K ^ (d + u) :=
    hpower.trans (pow_le_pow_right₀ hK (by omega))
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hLpow2 : L ^ 2 ≤ L ^ (7 * k + 2) := pow_le_pow_right₀ hL (by omega)
  have hpowd : L ^ d ≤ L ^ k := pow_le_pow_right₀ hL hd
  have hscale : L ^ d * B ≤ C ^ (6 * k) * L ^ (7 * k) := by
    calc
      _ = C ^ (6 * k) * (L ^ d * L ^ (6 * k)) := by dsimp [B]; rw [mul_pow]; ring
      _ ≤ C ^ (6 * k) * (L ^ k * L ^ (6 * k)) := by gcongr
      _ = _ := by rw [← pow_add, show k + 6 * k = 7 * k by omega]
  have hfrac1 : L ^ d * B / K ^ (d + u) ≤ C ^ (6 * k) / L := by
    have hfrac0 : L ^ d * B / K ^ (d + u) ≤
        (C ^ (6 * k) * L ^ (7 * k)) / L ^ (7 * k + 2) :=
      div_le_div₀ (by positivity) hscale (pow_pos hL0 _) hpower'
    have heq : (C ^ (6 * k) * L ^ (7 * k)) / L ^ (7 * k + 2) = C ^ (6 * k) / L ^ 2 := by
      rw [pow_add]
      field_simp
    have hfrac2 : C ^ (6 * k) / L ^ 2 ≤ C ^ (6 * k) / L :=
      div_le_div₀ (by positivity) le_rfl hL0 hLsq
    exact hfrac0.trans (heq.le.trans hfrac2)
  have hfrac2 : ‖σ‖ / K ^ u ≤ 1 / L := by
    have hden : L ^ 2 ≤ K ^ u := hLpow2.trans hpower
    have hfirst : ‖σ‖ / K ^ u ≤ L / L ^ 2 :=
      div_le_div₀ hL0.le hσ (pow_pos hL0 _) hden
    have heq : L / L ^ 2 = 1 / L := by field_simp
    exact hfirst.trans heq.le
  have hsum : L ^ d * B / K ^ (d + u) + ‖σ‖ / K ^ u ≤ (C ^ (6 * k) + 1) / L := by
    rw [add_div]
    exact add_le_add hfrac1 hfrac2
  calc
    _ ≤ (L ^ d * B) * (tailConstant / K ^ (d + u)) + ‖σ‖ * (tailConstant / K ^ u) := hdiff
    _ = tailConstant * (L ^ d * B / K ^ (d + u) + ‖σ‖ / K ^ u) := by ring
    _ ≤ tailConstant * ((C ^ (6 * k) + 1) / L) :=
      mul_le_mul_of_nonneg_left hsum tailConstant_nonneg
    _ = _ := by ring

/-- Uniform vanishing of the high-smoothing tail. -/
theorem high_smooth_tail_uniform (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (d u : ℕ), d ≤ k → smoothThreshold k ≤ u →
      ∀ (ν : ArithmeticFunction ℝ),
        (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ)) →
        ∀ σ : ℂ, ‖σ‖ ≤ L →
          ‖∫ z in (frequencyBox (radius k L))ᶜ,
            frequencyDifference d u ν L σ z ∂(volume.prod volume)‖ ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := high_smooth_tail_bound
  let D : ℝ := tailConstant * (C ^ (6 * k) + 1)
  have hD : 0 ≤ D := mul_nonneg tailConstant_nonneg (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (D / ε)] with L hL hlarge
    d u hd hu ν hν σ hσ
  have hL0 : 0 < L := by linarith
  have hsmall : D / L ≤ ε := by
    apply (div_le_iff₀ hL0).2
    have h := (div_lt_iff₀ hε).mp hlarge
    linarith
  exact (hbound k d u hd hu ν hν L hL σ hσ).trans hsmall

#print axioms norm_frequency_tail_power_le
#print axioms scaled_tail_power_le
#print axioms pole_tail_power_le
#print axioms difference_tail_power_le
#print axioms high_smooth_tail_bound
#print axioms high_smooth_tail_uniform
end GPY.HighSmoothTail
