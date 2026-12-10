import Submission.PrimeProximityPrerequisites
import Submission.TauberianSqueeze
import Submission.NewmanSinc
import Submission.PrimeGapAverages

/-!
# An unconditional bounded Laplace Tauberian theorem and prime proximity

The continuous Laplace boundary gives convergence against normalized sinc-square kernels.
Their small tails yield concentrated moving averages, to which the monotonicity squeeze
applies. The arithmetic and zeta input is supplied by `PrimeProximityPrerequisites`.

This module proves the exact `BoundedLaplaceTauberianStatement`, both Chebyshev ratio
limits, and real-input prime proximity. It does not import `Submission.Spec` or assert
any sharp upper bound for Bose--Chowla sets.
-/

open Filter Topology MeasureTheory

namespace PrimeProximity

/-- Continuous Laplace boundary values give the localized positive averages needed by
 the elementary Tauberian squeeze. -/
theorem concentratedMovingAverages_of_laplace_boundary
    {u : ℝ → ℝ} {C : ℝ} {H : ℂ → ℂ}
    (hu : Measurable u) (hub : ∀ t, 0 ≤ u t ∧ u t ≤ C)
    (hH : ContinuousOn H {z : ℂ | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re →
      (∫ t : ℝ in Set.Ioi 0, ((u t : ℂ) - 1) * Complex.exp (-z * t)) = H z) :
    ConcentratedMovingAverages u := by
  have hu_norm : ∀ t, ‖u t‖ ≤ C := by
    intro t
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hub t).1] using (hub t).2
  have huc : Measurable (fun t : ℝ ↦ (u t : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hu
  have hg : Measurable (fun t : ℝ ↦ (u t : ℂ) - 1) := huc.sub measurable_const
  have hg_bound : ∀ t : ℝ, 0 < t → ‖(u t : ℂ) - 1‖ ≤ C + 1 := by
    intro t _
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_right (hu_norm t) 1)
  have hGeq : ∀ z : ℂ, 0 < z.re →
      Newman.laplace (fun t : ℝ ↦ (u t : ℂ) - 1) z = H z := by
    intro z hz
    simpa only [Newman.laplace, mul_comm] using hLap z hz
  intro δ τ hδ hτ
  obtain ⟨R, hR, htail⟩ := PrimeGapResearch.exists_sincKernel_small_tail hδ hτ
  refine ⟨PrimeGapResearch.sincKernel R, PrimeGapResearch.integrable_sincKernel hR,
    PrimeGapResearch.sincKernel_nonneg hR, PrimeGapResearch.integral_sincKernel hR,
    htail, ?_⟩
  exact PrimeGapResearch.moving_average_tendsto_one_of_halfline_error hu hu_norm
    (PrimeGapResearch.integrable_sincKernel hR) (PrimeGapResearch.integral_sincKernel hR)
    (Newman.tendsto_sincKernel_of_laplace_boundary hR hg.aestronglyMeasurable
      hg_bound hH hGeq)

/-- The bounded Laplace Tauberian statement, with no remaining analytic hypothesis. -/
theorem boundedLaplaceTauberian : BoundedLaplaceTauberianStatement := by
  intro u C H hu hub hm hH hLap
  exact tendsto_of_concentratedMovingAverages hu hub hm
    (concentratedMovingAverages_of_laplace_boundary hu hub hH hLap)

/-- The prime number theorem in terms of Chebyshev's `ψ` function. -/
theorem psi_ratio_tendsto_one :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) :=
  psi_tendsto_of_boundedLaplaceTauberian boundedLaplaceTauberian

/-- Removing higher prime powers gives the corresponding `θ` limit. -/
theorem theta_ratio_tendsto_one :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  theta_tendsto_of_psi_tendsto psi_ratio_tendsto_one

/-- Eventually every relative left-neighborhood of a real input contains a prime. -/
theorem eventually_prime_in_interval {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
      p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x :=
  eventually_prime_in_interval_of_theta_tendsto theta_ratio_tendsto_one hε

/-- Unconditional real-input prime proximity, with the exact endpoint needed for
 the Bose--Chowla asymptotic lower bound. -/
theorem prime_proximity {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∃ p : ℕ,
      p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x :=
  prime_proximity_of_boundedLaplaceTauberian boundedLaplaceTauberian hε

end PrimeProximity
