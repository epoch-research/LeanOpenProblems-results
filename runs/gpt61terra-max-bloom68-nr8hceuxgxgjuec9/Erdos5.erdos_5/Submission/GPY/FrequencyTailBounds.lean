import Submission.GPY.VerticalTail

/-!
# Two-dimensional frequency-tail majorants

A separable vertical kernel has an explicitly bounded integral outside a
square.  This is applied to any integrand with a uniform multiple of the
kernel product as a pointwise bound.  The result is independent of any prime
number theorem or unproved local asymptotic.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000
namespace GPY.FrequencyTailBounds
open GPY.EulerAbsolute GPY.VerticalKernel GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.VerticalTail GPY.PoleKernel

/-- Norm of the unit kernel restricted to the one-dimensional frequency tail. -/
noncomputable def tailKernel (m : ℕ) (K : ℝ) : ℝ → ℝ :=
  (Icc (-K) K)ᶜ.indicator (fun t => ‖unitKernel m t‖)

/-- Majorant for the complement of the two-dimensional box, allowing the
two coordinate tails to overlap. -/
noncomputable def tailMajorant (m : ℕ) (K : ℝ) (z : ℝ × ℝ) : ℝ :=
  tailKernel m K z.1 * ‖unitKernel m z.2‖ +
    ‖unitKernel m z.1‖ * tailKernel m K z.2

theorem tailKernel_nonneg (m : ℕ) (K t : ℝ) : 0 ≤ tailKernel m K t := by
  unfold tailKernel
  exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) t

theorem tailMajorant_nonneg (m : ℕ) (K : ℝ) (z : ℝ × ℝ) : 0 ≤ tailMajorant m K z := by
  unfold tailMajorant
  exact add_nonneg (mul_nonneg (tailKernel_nonneg _ _ _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (tailKernel_nonneg _ _ _))

theorem tailKernel_integrable (m : ℕ) (hm : 0 < m) (K : ℝ) : Integrable (tailKernel m K) := by
  unfold tailKernel
  exact ((unitKernel_integrable m hm).norm.integrableOn).integrable_indicator measurableSet_Icc.compl

theorem tailMajorant_integrable (m : ℕ) (hm : 0 < m) (K : ℝ) :
    Integrable (tailMajorant m K) (volume.prod volume) := by
  have ht := tailKernel_integrable m hm K
  have hk := (unitKernel_integrable m hm).norm
  exact (ht.mul_prod hk).add (hk.mul_prod ht)

/-- Outside the square, at least one coordinate is outside its interval. -/
theorem kernelMajorant_le_tailMajorant (m : ℕ) (K : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (frequencyBox K)ᶜ) : kernelMajorant m z ≤ tailMajorant m K z := by
  have hz' : z.1 ∉ Icc (-K) K ∨ z.2 ∉ Icc (-K) K := by
    change ¬ (z.1 ∈ Icc (-K) K ∧ z.2 ∈ Icc (-K) K) at hz
    exact not_and_or.mp hz
  unfold kernelMajorant tailMajorant
  rcases hz' with h1 | h2
  · have he : tailKernel m K z.1 = ‖unitKernel m z.1‖ := by
      unfold tailKernel
      exact Set.indicator_of_mem h1 _
    rw [he]
    have hp := mul_nonneg (norm_nonneg (unitKernel m z.1)) (tailKernel_nonneg m K z.2)
    linarith
  · have he : tailKernel m K z.2 = ‖unitKernel m z.2‖ := by
      unfold tailKernel
      exact Set.indicator_of_mem h2 _
    rw [he]
    have hp := mul_nonneg (tailKernel_nonneg m K z.1) (norm_nonneg (unitKernel m z.2))
    linarith

/-- Exact integral of the separable tail majorant. -/
theorem integral_tailMajorant (m : ℕ) (hm : 0 < m) (K : ℝ) :
    (∫ z : ℝ × ℝ, tailMajorant m K z ∂(volume.prod volume)) =
      2 * (∫ t : ℝ in (Icc (-K) K)ᶜ, ‖unitKernel m t‖) * kernelMass m := by
  have ht := tailKernel_integrable m hm K
  have hk := (unitKernel_integrable m hm).norm
  unfold tailMajorant
  rw [MeasureTheory.integral_add (ht.mul_prod hk) (hk.mul_prod ht)]
  have h1 := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (tailKernel m K) (fun t : ℝ => ‖unitKernel m t‖)
  have h2 := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun t : ℝ => ‖unitKernel m t‖) (tailKernel m K)
  rw [h1, h2]
  have hi : (∫ t : ℝ, tailKernel m K t) =
      ∫ t : ℝ in (Icc (-K) K)ᶜ, ‖unitKernel m t‖ := by
    exact MeasureTheory.integral_indicator measurableSet_Icc.compl
  rw [hi]
  unfold kernelMass
  ring

/-- Any integrand bounded by `B` times a product of two vertical kernels has
an explicit polynomially decaying tail outside the square. -/
theorem norm_frequency_tail_le (m : ℕ) (hm : 0 < m) (K B : ℝ)
    (hK : 0 < K) (hB : 0 ≤ B) (F : ℝ × ℝ → ℂ)
    (hF : ∀ z ∈ (frequencyBox K)ᶜ, ‖F z‖ ≤ B * kernelMajorant m z) :
    ‖∫ z in (frequencyBox K)ᶜ, F z ∂(volume.prod volume)‖ ≤
      B * (4 * Real.exp 1 * kernelMass m / K ^ m) := by
  have hmajor := (tailMajorant_integrable m hm K).const_mul B
  have hpoint : ∀ᵐ z ∂(volume.prod volume).restrict (frequencyBox K)ᶜ,
      ‖F z‖ ≤ B * tailMajorant m K z := by
    filter_upwards [ae_restrict_mem (measurableSet_frequencyBox K).compl] with z hz
    exact (hF z hz).trans (mul_le_mul_of_nonneg_left (kernelMajorant_le_tailMajorant m K z hz) hB)
  have htotal : (∫ z : ℝ × ℝ, B * tailMajorant m K z ∂(volume.prod volume)) ≤
      B * (4 * Real.exp 1 * kernelMass m / K ^ m) := by
    rw [MeasureTheory.integral_const_mul, integral_tailMajorant m hm K]
    have ht := symmetric_tail_le m hm K hK
    have hm0 := kernelMass_nonneg m
    have ht' := mul_le_mul_of_nonneg_right ht hm0
    have htwo := mul_le_mul_of_nonneg_left ht' (show (0 : ℝ) ≤ 2 * B by positivity)
    calc
      _ = (2 * B) * ((∫ t : ℝ in (Icc (-K) K)ᶜ, ‖unitKernel m t‖) * kernelMass m) := by ring
      _ ≤ (2 * B) * ((2 * Real.exp 1 / K ^ m) * kernelMass m) := htwo
      _ = _ := by ring
  calc
    _ ≤ ∫ z in (frequencyBox K)ᶜ, B * tailMajorant m K z ∂(volume.prod volume) :=
      norm_integral_le_of_norm_le hmajor.restrict hpoint
    _ ≤ ∫ z : ℝ × ℝ, B * tailMajorant m K z ∂(volume.prod volume) :=
      setIntegral_le_integral hmajor (Filter.Eventually.of_forall
        (fun z => mul_nonneg hB (tailMajorant_nonneg m K z)))
    _ ≤ _ := htotal

/-- Among positive-degree kernels, degree one has the largest norm at
every point. -/
theorem norm_unitKernel_le_first (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ‖unitKernel m t‖ ≤ ‖unitKernel 1 t‖ := by
  have hline : 1 ≤ ‖line 1 t‖ := by
    have h := Complex.abs_re_le_norm (line 1 t)
    simpa only [line_re, abs_one] using h
  have hinv0 : 0 ≤ ‖line 1 t‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hinv1 : ‖line 1 t‖⁻¹ ≤ 1 :=
    (inv_le_one₀ (by linarith : 0 < ‖line 1 t‖)).2 hline
  have hp : (‖line 1 t‖⁻¹) ^ (m - 1) ≤ 1 := pow_le_one₀ hinv0 hinv1
  rw [norm_unitKernel, norm_unitKernel]
  have he : m + 1 = 2 + (m - 1) := by omega
  rw [he, pow_add]
  have hbase : 0 ≤ Real.exp 1 * (‖line 1 t‖⁻¹) ^ 2 := by positivity
  have hh := mul_le_mul_of_nonneg_left hp hbase
  nlinarith

/-- The integral of every positive-degree unit kernel is bounded by that of
the first-degree kernel. -/
theorem kernelMass_le_first (m : ℕ) (hm : 0 < m) : kernelMass m ≤ kernelMass 1 := by
  unfold kernelMass
  apply integral_mono ((unitKernel_integrable m hm).norm) ((unitKernel_integrable 1 (by omega)).norm)
  exact norm_unitKernel_le_first m hm

/-- A convenient universal `O(B/K)` box-tail bound valid for every positive
kernel degree and every `K ≥ 1`. -/
theorem norm_frequency_tail_le_first (m : ℕ) (hm : 0 < m) (K B : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (F : ℝ × ℝ → ℂ)
    (hF : ∀ z ∈ (frequencyBox K)ᶜ, ‖F z‖ ≤ B * kernelMajorant m z) :
    ‖∫ z in (frequencyBox K)ᶜ, F z ∂(volume.prod volume)‖ ≤
      B * (4 * Real.exp 1 * kernelMass 1 / K) := by
  have hK0 : 0 < K := by linarith
  have hKm : K ≤ K ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ m by omega)
  have hm0 := kernelMass_nonneg m
  have hM := kernelMass_le_first m hm
  have hnum : 4 * Real.exp 1 * kernelMass m ≤ 4 * Real.exp 1 * kernelMass 1 := by
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hdiv : 4 * Real.exp 1 * kernelMass m / K ^ m ≤
      4 * Real.exp 1 * kernelMass 1 / K := by
    exact div_le_div₀ (mul_nonneg (by positivity : 0 ≤ 4 * Real.exp 1)
      (kernelMass_nonneg 1)) hnum hK0 hKm
  exact (norm_frequency_tail_le m hm K B hK0 hB F hF).trans
    (mul_le_mul_of_nonneg_left hdiv hB)

/-- Cancellation of the pole powers leaves a product of two lower-degree
kernels and a bounded inverse sum. -/
theorem pole_eq_cancelled (d u : ℕ) (t w : ℝ) :
    poleIntegrand d u u 1 1 t w =
      unitKernel u t * unitKernel u w * (line 1 t + line 1 w)⁻¹ ^ d := by
  unfold poleIntegrand
  simp only [mul_pow, div_eq_mul_inv]
  have h1 := kernel_cancel d u 1 (Real.exp (-1)) t (by norm_num)
  have h2 := kernel_cancel d u 1 (Real.exp (-1)) w (by norm_num)
  calc
    _ = (kernel (d + u) 1 (Real.exp (-1)) t * (line 1 t) ^ d) *
        (kernel (d + u) 1 (Real.exp (-1)) w * (line 1 w) ^ d) *
          (line 1 t + line 1 w)⁻¹ ^ d := by ring
    _ = _ := by rw [h1, h2]; rfl

/-- The pole model is dominated by the separable lower-degree kernel. -/
theorem norm_pole_le (d u : ℕ) (t w : ℝ) :
    ‖poleIntegrand d u u 1 1 t w‖ ≤ ‖unitKernel u t‖ * ‖unitKernel u w‖ := by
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
  rw [pole_eq_cancelled, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
    (mul_nonneg (norm_nonneg (unitKernel u t)) (norm_nonneg (unitKernel u w)))

#print axioms tailKernel_integrable
#print axioms tailMajorant_integrable
#print axioms kernelMajorant_le_tailMajorant
#print axioms integral_tailMajorant
#print axioms norm_frequency_tail_le
#print axioms kernelMass_le_first
#print axioms norm_frequency_tail_le_first
#print axioms pole_eq_cancelled
#print axioms norm_pole_le
end GPY.FrequencyTailBounds
