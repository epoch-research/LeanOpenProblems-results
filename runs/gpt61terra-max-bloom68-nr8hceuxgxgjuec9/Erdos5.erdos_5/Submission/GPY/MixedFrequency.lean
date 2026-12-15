import Submission.GPY.MixedScaledIntegral

/-!
# Mixed-degree frequency bounds

The mixed actual-minus-model integrand is controlled on growing boxes and,
when both residual degrees are large enough, on their complements.  The
bounds are unconditional; they will be combined with the exact mixed local
integral in a separate file.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 6000000
namespace GPY.MixedFrequency
open GPY.EulerAbsolute GPY.EulerLimit GPY.VerticalKernel GPY.ScaledMellinIntegral
open GPY.ScaledIntegrability GPY.MellinFrequency GPY.PoleKernel GPY.VerticalTail
open GPY.FrequencyTailBounds GPY.ExtremeFrequency GPY.HighSmoothTail GPY.GrowingRadius
open GPY.RawEulerPolynomialBound GPY.MixedScaledIntegral

/-- Increasing the logarithmic degree decreases the unit-kernel norm. -/
theorem norm_unitKernel_mono (m n : ℕ) (hmn : m ≤ n) (t : ℝ) :
    ‖unitKernel n t‖ ≤ ‖unitKernel m t‖ := by
  have hline : 1 ≤ ‖line 1 t‖ := by
    have h := Complex.abs_re_le_norm (line 1 t)
    simpa only [line_re, abs_one] using h
  have hinv0 : 0 ≤ ‖line 1 t‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hinv1 : ‖line 1 t‖⁻¹ ≤ 1 :=
    (inv_le_one₀ (by linarith : 0 < ‖line 1 t‖)).2 hline
  have hp := pow_le_pow_of_le_one hinv0 hinv1 (show m + 1 ≤ n + 1 by omega)
  rw [norm_unitKernel, norm_unitKernel]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

/-- Mixed kernels are dominated by the separable equal-degree majorant
whenever both degrees are at least the comparison degree. -/
theorem mixed_kernelMajorant_le (m a b : ℕ) (hma : m ≤ a) (hmb : m ≤ b) (z : ℝ × ℝ) :
    ‖unitKernel a z.1‖ * ‖unitKernel b z.2‖ ≤ kernelMajorant m z := by
  unfold kernelMajorant
  exact mul_le_mul (norm_unitKernel_mono m a hma z.1) (norm_unitKernel_mono m b hmb z.2)
    (norm_nonneg _) (norm_nonneg _)

/-- On any box, a pointwise raw-product error bounds the mixed integral. -/
theorem norm_mixed_frequency_box_le (d u v m : ℕ) (hm : 0 < m)
    (hma : m ≤ d + u) (hmb : m ≤ d + v) (ν : ArithmeticFunction ℝ)
    (L : ℝ) (σ : ℂ) (K η : ℝ) (hη : 0 ≤ η)
    (hpoint : ∀ z ∈ frequencyBox K,
      ‖(L : ℂ) ^ d * rawProduct ν (1 / L) (z.1 / L) (z.2 / L) -
        σ * ((line 1 z.1 * line 1 z.2) / (line 1 z.1 + line 1 z.2)) ^ d‖ ≤ η) :
    ‖∫ z in frequencyBox K, mixedFrequencyDifference d u v ν L σ z ∂(volume.prod volume)‖ ≤
      η * kernelMass m ^ 2 := by
  let M : ℝ × ℝ → ℝ := kernelMajorant m
  have hM : Integrable M (volume.prod volume) := kernelMajorant_integrable m hm
  have hM0 : ∀ z, 0 ≤ M z := by intro z; dsimp [M, kernelMajorant]; positivity
  have hηM : Integrable (fun z => η * M z) (volume.prod volume) := hM.const_mul η
  have hpoint' : ∀ᵐ z ∂(volume.prod volume).restrict (frequencyBox K),
      ‖mixedFrequencyDifference d u v ν L σ z‖ ≤ η * M z := by
    filter_upwards [ae_restrict_mem (measurableSet_frequencyBox K)] with z hz
    have hp := hpoint z hz
    have hk := mixed_kernelMajorant_le m (d + u) (d + v) hma hmb z
    unfold mixedFrequencyDifference
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (‖unitKernel (d + u) z.1‖ * ‖unitKernel (d + v) z.2‖) * η :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ M z * η := mul_le_mul_of_nonneg_right hk hη
      _ = η * M z := by ring
  calc
    _ ≤ ∫ z in frequencyBox K, η * M z ∂(volume.prod volume) :=
      norm_integral_le_of_norm_le hηM.restrict hpoint'
    _ ≤ ∫ z, η * M z ∂(volume.prod volume) := by
      apply integral_mono_measure Measure.restrict_le_self _ hηM
      exact Filter.Eventually.of_forall (fun z => mul_nonneg hη (hM0 z))
    _ = η * kernelMass m ^ 2 := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      exact integral_kernelMajorant _

/-- Cancellation in the mixed pole model. -/
theorem mixed_pole_eq_cancelled (d u v : ℕ) (t w : ℝ) :
    poleIntegrand d u v 1 1 t w =
      unitKernel u t * unitKernel v w * (line 1 t + line 1 w)⁻¹ ^ d := by
  unfold poleIntegrand
  simp only [mul_pow, div_eq_mul_inv]
  have h1 := kernel_cancel d u 1 (Real.exp (-1)) t (by norm_num)
  have h2 := kernel_cancel d v 1 (Real.exp (-1)) w (by norm_num)
  calc
    _ = (kernel (d + u) 1 (Real.exp (-1)) t * (line 1 t) ^ d) *
        (kernel (d + v) 1 (Real.exp (-1)) w * (line 1 w) ^ d) *
          (line 1 t + line 1 w)⁻¹ ^ d := by ring
    _ = _ := by rw [h1, h2]; rfl

theorem norm_mixed_pole_le (d u v : ℕ) (t w : ℝ) :
    ‖poleIntegrand d u v 1 1 t w‖ ≤ ‖unitKernel u t‖ * ‖unitKernel v w‖ := by
  have hline : 1 ≤ ‖line 1 t + line 1 w‖ := by
    have h := Complex.abs_re_le_norm (line 1 t + line 1 w)
    simp only [Complex.add_re, line_re] at h
    norm_num at h ⊢
    linarith
  have hinv : ‖(line 1 t + line 1 w)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith : 0 < ‖line 1 t + line 1 w‖)).2 hline
  have hp : ‖(line 1 t + line 1 w)⁻¹‖ ^ d ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hinv
  rw [mixed_pole_eq_cancelled, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
    (mul_nonneg (norm_nonneg (unitKernel u t)) (norm_nonneg (unitKernel v w)))

/-- Degree-sensitive mixed actual-minus-model tail bound. -/
theorem mixed_difference_tail_power_le (d u v m : ℕ) (hm : 0 < m)
    (hmu : m ≤ u) (hmv : m ≤ v) (ν : ArithmeticFunction ℝ)
    (C L K B : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (hK : 0 < K) (hB : 0 ≤ B) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ))
    (hraw : ∀ t w : ℝ, ‖rawProduct ν (1 / L) t w‖ ≤ B) :
    ‖∫ z in (frequencyBox K)ᶜ, mixedFrequencyDifference d u v ν L σ z
        ∂(volume.prod volume)‖ ≤
      (L ^ d * B) * (tailConstant / K ^ (d + m)) +
        ‖σ‖ * (tailConstant / K ^ m) := by
  have ha := mixedScaledIntegrand_integrable d (d + u) (d + v) (by omega) (by omega)
    ν C L hC hL hν
  have hp := poleIntegrand_integrable d u v (by omega) (by omega) 1 1 (by norm_num)
  have hset : MeasurableSet (frequencyBox K)ᶜ := (measurableSet_frequencyBox K).compl
  have heq : (∫ z in (frequencyBox K)ᶜ, mixedFrequencyDifference d u v ν L σ z
      ∂(volume.prod volume)) =
      (∫ z in (frequencyBox K)ᶜ, mixedScaledIntegrand d (d + u) (d + v) ν L z.1 z.2
        ∂(volume.prod volume)) -
      (∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u v 1 1 z.1 z.2
        ∂(volume.prod volume)) := by
    calc
      _ = ∫ z in (frequencyBox K)ᶜ,
          (mixedScaledIntegrand d (d + u) (d + v) ν L z.1 z.2 -
            σ * poleIntegrand d u v 1 1 z.1 z.2) ∂(volume.prod volume) := by
              apply setIntegral_congr_fun hset
              intro z hz
              exact mixedFrequencyDifference_eq d u v ν L σ z
      _ = _ := MeasureTheory.integral_sub ha.restrict (hp.const_mul σ).restrict
  have hB' : 0 ≤ L ^ d * B := mul_nonneg (pow_nonneg hL.le _) hB
  have htailA : ‖∫ z in (frequencyBox K)ᶜ,
      mixedScaledIntegrand d (d + u) (d + v) ν L z.1 z.2 ∂(volume.prod volume)‖ ≤
        (L ^ d * B) * (tailConstant / K ^ (d + m)) := by
    apply norm_frequency_tail_power_le (d + m) (by omega) K (L ^ d * B) hK hB'
    intro z hz
    have hb := hraw (z.1 / L) (z.2 / L)
    have hk := mixed_kernelMajorant_le (d + m) (d + u) (d + v) (by omega) (by omega) z
    unfold mixedScaledIntegrand
    simp only [norm_mul, norm_pow, Complex.norm_of_nonneg hL.le]
    have hprod : ‖unitKernel (d + u) z.1‖ * ‖unitKernel (d + v) z.2‖ *
        (L ^ d * ‖rawProduct ν (1 / L) (z.1 / L) (z.2 / L)‖) ≤
          kernelMajorant (d + m) z * (L ^ d * B) := by
      exact mul_le_mul hk (mul_le_mul_of_nonneg_left hb (pow_nonneg hL.le d))
        (by positivity) (by unfold kernelMajorant; positivity)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hprod
  have htailP : ‖∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u v 1 1 z.1 z.2
      ∂(volume.prod volume)‖ ≤ ‖σ‖ * (tailConstant / K ^ m) := by
    apply norm_frequency_tail_power_le m hm K ‖σ‖ hK (norm_nonneg _)
    intro z hz
    rw [norm_mul]
    have hpole := norm_mixed_pole_le d u v z.1 z.2
    have hk := mixed_kernelMajorant_le m u v hmu hmv z
    exact mul_le_mul_of_nonneg_left (hpole.trans hk) (norm_nonneg _)
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add htailA htailP)

/-- With both residual degrees above the high-smoothing threshold, the
mixed tail outside the growing box is uniformly `O_k(1/L)`. -/
theorem mixed_high_smooth_tail_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ (k d u v : ℕ), d ≤ k → smoothThreshold k ≤ u → smoothThreshold k ≤ v →
      ∀ (ν : ArithmeticFunction ℝ),
        (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ)) →
        ∀ (L : ℝ), 1 ≤ L → ∀ σ : ℂ, ‖σ‖ ≤ L →
          ‖∫ z in (frequencyBox (radius k L))ᶜ,
            mixedFrequencyDifference d u v ν L σ z ∂(volume.prod volume)‖ ≤
              tailConstant * (C ^ (6 * k) + 1) / L := by
  obtain ⟨C, hC, hraw⟩ := raw_product_polynomial_bound
  refine ⟨C, hC, ?_⟩
  intro k d u v hd hu hv ν hν L hL σ hσ
  let K : ℝ := radius k L
  let B : ℝ := (C * L) ^ (6 * k)
  let m : ℕ := smoothThreshold k
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hK : 1 ≤ K := radius_ge_one k hL
  have hK0 : 0 < K := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm0 : 0 < m := smoothThreshold_pos k
  have hνN : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ ((2 * k : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hν p hp
  have hraw' : ∀ t w, ‖rawProduct ν (1 / L) t w‖ ≤ B := by
    intro t w
    have h := hraw (2 * k) ν hνN L hL t w
    simpa only [show 3 * (2 * k) = 6 * k by omega, B] using h
  have hdiff := mixed_difference_tail_power_le d u v m hm0 hu hv ν (2 * (k : ℝ)) L K B
    (by positivity) hL0 hK0 hB σ hν hraw'
  have hpower : L ^ (7 * k + 2) = K ^ m := by
    calc
      _ = (K ^ radiusExponent k) ^ (7 * k + 2) := by
        rw [show K ^ radiusExponent k = L from radius_pow_exponent k hL0.le]
      _ = K ^ m := by rw [← pow_mul]; rfl
  have hpower' : L ^ (7 * k + 2) ≤ K ^ (d + m) := by
    rw [hpower]
    exact pow_le_pow_right₀ hK (by omega)
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hLpow2 : L ^ 2 ≤ L ^ (7 * k + 2) := pow_le_pow_right₀ hL (by omega)
  have hpowd : L ^ d ≤ L ^ k := pow_le_pow_right₀ hL hd
  have hscale : L ^ d * B ≤ C ^ (6 * k) * L ^ (7 * k) := by
    calc
      _ = C ^ (6 * k) * (L ^ d * L ^ (6 * k)) := by dsimp [B]; rw [mul_pow]; ring
      _ ≤ C ^ (6 * k) * (L ^ k * L ^ (6 * k)) := by gcongr
      _ = _ := by rw [← pow_add, show k + 6 * k = 7 * k by omega]
  have hfrac1 : L ^ d * B / K ^ (d + m) ≤ C ^ (6 * k) / L := by
    have hfrac0 : L ^ d * B / K ^ (d + m) ≤
        (C ^ (6 * k) * L ^ (7 * k)) / L ^ (7 * k + 2) :=
      div_le_div₀ (by positivity) hscale (pow_pos hL0 _) hpower'
    have heq : (C ^ (6 * k) * L ^ (7 * k)) / L ^ (7 * k + 2) = C ^ (6 * k) / L ^ 2 := by
      rw [pow_add]
      field_simp
    have hfrac2 : C ^ (6 * k) / L ^ 2 ≤ C ^ (6 * k) / L :=
      div_le_div₀ (by positivity) le_rfl hL0 hLsq
    exact hfrac0.trans (heq.le.trans hfrac2)
  have hfrac2 : ‖σ‖ / K ^ m ≤ 1 / L := by
    have hden : L ^ 2 ≤ K ^ m := by rw [← hpower]; exact hLpow2
    have hfirst : ‖σ‖ / K ^ m ≤ L / L ^ 2 :=
      div_le_div₀ hL0.le hσ (pow_pos hL0 _) hden
    have heq : L / L ^ 2 = 1 / L := by field_simp
    exact hfirst.trans heq.le
  have hsum : L ^ d * B / K ^ (d + m) + ‖σ‖ / K ^ m ≤ (C ^ (6 * k) + 1) / L := by
    rw [add_div]
    exact add_le_add hfrac1 hfrac2
  calc
    _ ≤ (L ^ d * B) * (tailConstant / K ^ (d + m)) + ‖σ‖ * (tailConstant / K ^ m) := hdiff
    _ = tailConstant * (L ^ d * B / K ^ (d + m) + ‖σ‖ / K ^ m) := by ring
    _ ≤ tailConstant * ((C ^ (6 * k) + 1) / L) :=
      mul_le_mul_of_nonneg_left hsum tailConstant_nonneg
    _ = _ := by ring

/-- Uniform vanishing of the high-smoothing mixed tail. -/
theorem mixed_high_smooth_tail_uniform (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (d u v : ℕ), d ≤ k → smoothThreshold k ≤ u → smoothThreshold k ≤ v →
      ∀ (ν : ArithmeticFunction ℝ),
        (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ)) →
        ∀ σ : ℂ, ‖σ‖ ≤ L →
          ‖∫ z in (frequencyBox (radius k L))ᶜ,
            mixedFrequencyDifference d u v ν L σ z ∂(volume.prod volume)‖ ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := mixed_high_smooth_tail_bound
  let D : ℝ := tailConstant * (C ^ (6 * k) + 1)
  have hD : 0 ≤ D := mul_nonneg tailConstant_nonneg (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (D / ε)] with L hL hlarge
    d u v hd hu hv ν hν σ hσ
  have hL0 : 0 < L := by linarith
  have hsmall : D / L ≤ ε := by
    apply (div_le_iff₀ hL0).2
    have h := (div_lt_iff₀ hε).mp hlarge
    linarith
  exact (hbound k d u v hd hu hv ν hν L hL σ hσ).trans hsmall

#print axioms norm_unitKernel_mono
#print axioms mixed_kernelMajorant_le
#print axioms norm_mixed_frequency_box_le
#print axioms mixed_pole_eq_cancelled
#print axioms norm_mixed_pole_le
#print axioms mixed_difference_tail_power_le
#print axioms mixed_high_smooth_tail_bound
#print axioms mixed_high_smooth_tail_uniform
end GPY.MixedFrequency
