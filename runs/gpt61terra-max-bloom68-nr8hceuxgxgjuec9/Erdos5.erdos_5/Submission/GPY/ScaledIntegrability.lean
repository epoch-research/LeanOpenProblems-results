import Submission.GPY.ScaledMellinIntegral

/-!
# Integrability for scaled GPY Mellin kernels

The rescaled raw Euler-product integrand and the rational pole model are
absolutely integrable on the product of the two vertical lines.  These facts
allow restriction to frequency boxes and legitimate subtraction of the
model.  They make no assertion that the unbounded-frequency tails are small
uniformly in the sieve level or the tuple.
-/

open Complex Real Set Filter MeasureTheory
open scoped Topology ArithmeticFunction
set_option maxHeartbeats 2000000
namespace GPY.ScaledIntegrability
open GPY.EulerAbsolute GPY.EulerLimit GPY.VerticalKernel GPY.ScaledMellinIntegral
open GPY.MellinLaplace GPY.PoleKernel

/-- A symmetric square in the two real frequency coordinates. -/
def frequencyBox (K : ℝ) : Set (ℝ × ℝ) := Set.Icc (-K) K ×ˢ Set.Icc (-K) K

theorem measurableSet_frequencyBox (K : ℝ) : MeasurableSet (frequencyBox K) := by
  exact measurableSet_Icc.prod measurableSet_Icc

/-- The fixed-line kernel and its norm are absolutely integrable. -/
theorem unitKernel_integrable (m : ℕ) (hm : 0 < m) : Integrable (unitKernel m) := by
  exact kernel_integrable m hm 1 (Real.exp (-1)) (by norm_num) (Real.exp_pos _)

theorem unitKernel_continuous (m : ℕ) : Continuous (unitKernel m) := by
  exact kernel_continuous m 1 (Real.exp (-1)) (by norm_num) (Real.exp_pos _)

/-- The linear frequency scaling map is continuous. -/
theorem frequency_scale_continuous (L : ℝ) :
    Continuous (fun z : ℝ × ℝ => (z.1 / L, z.2 / L)) := by
  exact (continuous_fst.div_const L).prodMk (continuous_snd.div_const L)

/-- Measurability of the scaled raw Euler product. -/
theorem scaledRaw_measurable (ν : ArithmeticFunction ℝ) (C L : ℝ)
    (hC : 0 ≤ C) (hL : 0 < L)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Measurable (fun z : ℝ × ℝ => rawProduct ν (1 / L) (z.1 / L) (z.2 / L)) := by
  have hc : 0 < 1 / L := by positivity
  let f : ℝ × ℝ → ℂ := fun z => rawProduct ν (1 / L) z.1 z.2
  let g : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 / L, z.2 / L)
  have hf : Measurable f := rawProduct_measurable ν C (1 / L) hC hc hν
  have hg : Measurable g := (frequency_scale_continuous L).measurable
  change Measurable (f ∘ g)
  exact hf.comp hg

/-- Measurability of the scaled raw-product integrand. -/
theorem scaledIntegrand_measurable (d m : ℕ)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Measurable (fun z : ℝ × ℝ => scaledIntegrand d m ν L z.1 z.2) := by
  have hraw := scaledRaw_measurable ν C L hC hL hν
  have hk := unitKernel_continuous m
  unfold scaledIntegrand
  exact (((hk.comp continuous_fst).mul (hk.comp continuous_snd)).measurable).mul
    (measurable_const.mul hraw)

/-- The exact scaled raw-product integrand is absolutely integrable for any
fixed positive scale and density with a `C/p` prime bound. -/
theorem scaledIntegrand_integrable (d m : ℕ) (hm : 0 < m)
    (ν : ArithmeticFunction ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (fun z : ℝ × ℝ => scaledIntegrand d m ν L z.1 z.2)
      (volume.prod volume) := by
  have hc : 0 < 1 / L := by positivity
  have hmeas := scaledIntegrand_measurable d m ν C L hC hL hν
  have hki := (unitKernel_integrable m hm).norm
  let B : ℝ := ‖(L : ℂ) ^ d‖ * productBound C (1 / L)
  have hmajor : Integrable (fun z : ℝ × ℝ =>
      B * (‖unitKernel m z.1‖ * ‖unitKernel m z.2‖)) (volume.prod volume) :=
    (hki.mul_prod hki).const_mul B
  apply hmajor.mono' hmeas.aestronglyMeasurable
  filter_upwards [] with z
  have hb := norm_rawProduct_le ν C (1 / L) hC hc hν (z.1 / L) (z.2 / L)
  unfold scaledIntegrand
  simp only [norm_mul]
  dsimp [B]
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (norm_nonneg (unitKernel m z.1))
      (norm_nonneg (unitKernel m z.2))) (norm_nonneg ((L : ℂ) ^ d)))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- The Laplace-model double integrand is integrable, as a consequence of
the already justified three-variable Fubini integral. -/
theorem modelIntegrand_integrable (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) :
    Integrable (fun z : ℝ × ℝ => modelIntegrand n u v c L z.1 z.2)
      (volume.prod volume) := by
  have hI := (tripleKernel_integrable n u v hu hv c L hc).integral_prod_left
  have heq : (fun z : ℝ × ℝ => ∫ x : ℝ in Ioi 0, tripleKernel n u v c L (z, x)) =
      fun z => (n.factorial : ℂ) * modelIntegrand n u v c L z.1 z.2 := by
    funext z
    exact integral_tripleKernel_laplace n u v c L z.1 z.2 hc
  rw [heq] at hI
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := hI.const_mul ((n.factorial : ℂ)⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ hf, one_mul] using h

/-- The rational GPY pole model is absolutely integrable, including zero
pole degree, whenever both remaining logarithmic degrees are positive. -/
theorem poleIntegrand_integrable (d u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) :
    Integrable (fun z : ℝ × ℝ => poleIntegrand d u v c L z.1 z.2)
      (volume.prod volume) := by
  by_cases hd : d = 0
  · subst d
    have h1 := kernel_integrable u hu c (Real.exp (-L)) hc (Real.exp_pos _)
    have h2 := kernel_integrable v hv c (Real.exp (-L)) hc (Real.exp_pos _)
    simpa only [poleIntegrand, Nat.zero_add, pow_zero, mul_one] using h1.mul_prod h2
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have h := modelIntegrand_integrable (d - 1) u v hu hv c L hc
    simpa only [poleIntegrand_eq_model d u v hdpos c L _ _ hc] using h

#print axioms measurableSet_frequencyBox
#print axioms scaledIntegrand_measurable
#print axioms scaledIntegrand_integrable
#print axioms modelIntegrand_integrable
#print axioms poleIntegrand_integrable
end GPY.ScaledIntegrability
