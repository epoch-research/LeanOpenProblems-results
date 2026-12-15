import Submission.GPY.MixedFiniteIntegral

/-!
# Mixed GPY Euler products: infinite-cutoff identity

The finite mixed Mellin integral converges by dominated convergence to the
infinite raw Euler product, for each fixed positive line.  This is an exact
identity; no interchange of the sieve-level limit is claimed.
-/

open Complex Filter Set MeasureTheory Real Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.MixedEulerLimit
open GPY.EulerAbsolute GPY.VerticalKernel GPY.LocalIntegral GPY.EulerLimit
open GPY.ExtendEulerCutoff GPY.MixedFiniteIntegral GPY.SelbergBridge GPY.GenericDiagonal
open GPY.DivisorExpansion GPY.RootDensity GPY.Unweighted GPY.ErrorMultiplicity

/-- Mixed infinite raw Euler integrand. -/
noncomputable def mixedInfiniteIntegrand (R m n : ℕ) (c : ℝ) (ν : ArithmeticFunction ℝ)
    (t u : ℝ) : ℂ :=
  kernel m c ((1 : ℝ) / (R : ℝ)) t * kernel n c ((1 : ℝ) / (R : ℝ)) u *
    rawProduct ν c t u

/-- Separable integrable majorant for the mixed finite and infinite integrands. -/
noncomputable def mixedIntegralBound (R m n : ℕ) (C c : ℝ) (z : ℝ × ℝ) : ℝ :=
  productBound C c * (‖kernel m c ((1 : ℝ) / (R : ℝ)) z.1‖ *
    ‖kernel n c ((1 : ℝ) / (R : ℝ)) z.2‖)

theorem mixedIntegralBound_integrable (R m n : ℕ) (hR : 0 < R) (hm : 0 < m) (hn : 0 < n)
    (C c : ℝ) (hc : 0 < c) :
    Integrable (mixedIntegralBound R m n C c) (volume.prod volume) := by
  have hx : 0 < (1 : ℝ) / (R : ℝ) := by positivity
  have hm' := (kernel_integrable m hm c _ hc hx).norm
  have hn' := (kernel_integrable n hn c _ hc hx).norm
  exact (hm'.mul_prod hn').const_mul _

theorem norm_mixedFiniteIntegrand_le (R m n M : ℕ) (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (z : ℝ × ℝ) :
    ‖mixedFiniteIntegrand R m n c M ν z.1 z.2‖ ≤ mixedIntegralBound R m n C c z := by
  rw [mixedFiniteIntegrand, norm_mul, norm_mul]
  have hb := norm_rawCutoff_le ν C c hC hc hν M z.1 z.2
  unfold mixedIntegralBound
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (norm_nonneg (kernel m c ((1 : ℝ) / (R : ℝ)) z.1))
      (norm_nonneg (kernel n c ((1 : ℝ) / (R : ℝ)) z.2)))
  nlinarith

theorem tendsto_mixedFiniteIntegrand (R m n : ℕ) (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (t u : ℝ) :
    Tendsto (fun M : ℕ => mixedFiniteIntegrand R m n c M ν t u)
      atTop (𝓝 (mixedInfiniteIntegrand R m n c ν t u)) := by
  exact (tendsto_rawCutoff ν C c hC hc hν t u).const_mul _

theorem norm_mixedInfiniteIntegrand_le (R m n : ℕ) (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (z : ℝ × ℝ) :
    ‖mixedInfiniteIntegrand R m n c ν z.1 z.2‖ ≤ mixedIntegralBound R m n C c z := by
  apply le_of_tendsto ((tendsto_mixedFiniteIntegrand R m n ν C c hC hc hν z.1 z.2).norm)
  filter_upwards [] with M
  exact norm_mixedFiniteIntegrand_le R m n M ν C c hC hc hν z

theorem mixedFiniteIntegrand_continuous (R m n M : ℕ) (hR : 0 < R)
    (c : ℝ) (hc : 0 < c) (ν : ArithmeticFunction ℝ) :
    Continuous (fun z : ℝ × ℝ => mixedFiniteIntegrand R m n c M ν z.1 z.2) := by
  have hx : 0 < (1 : ℝ) / (R : ℝ) := by positivity
  have hm := kernel_continuous m c ((1 : ℝ) / (R : ℝ)) hc hx
  have hn := kernel_continuous n c ((1 : ℝ) / (R : ℝ)) hc hx
  exact ((hm.comp continuous_fst).mul (hn.comp continuous_snd)).mul (rawCutoff_continuous ν c M)

theorem mixedFiniteIntegrand_integrable (R m n M : ℕ) (hR : 0 < R) (hm : 0 < m) (hn : 0 < n)
    (ν : ArithmeticFunction ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (fun z : ℝ × ℝ => mixedFiniteIntegrand R m n c M ν z.1 z.2)
      (volume.prod volume) := by
  exact (mixedIntegralBound_integrable R m n hR hm hn C c hc).mono'
    (mixedFiniteIntegrand_continuous R m n M hR c hc ν).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_mixedFiniteIntegrand_le R m n M ν C c hC hc hν))

theorem mixedInfiniteIntegrand_integrable (R m n : ℕ) (hR : 0 < R) (hm : 0 < m) (hn : 0 < n)
    (ν : ArithmeticFunction ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Integrable (fun z : ℝ × ℝ => mixedInfiniteIntegrand R m n c ν z.1 z.2)
      (volume.prod volume) := by
  have hx : 0 < (1 : ℝ) / (R : ℝ) := by positivity
  have hm' := kernel_continuous m c ((1 : ℝ) / (R : ℝ)) hc hx
  have hn' := kernel_continuous n c ((1 : ℝ) / (R : ℝ)) hc hx
  have hmeas : Measurable (fun z : ℝ × ℝ => mixedInfiniteIntegrand R m n c ν z.1 z.2) := by
    unfold mixedInfiniteIntegrand
    exact (((hm'.comp continuous_fst).mul (hn'.comp continuous_snd)).measurable).mul
      (rawProduct_measurable ν C c hC hc hν)
  exact (mixedIntegralBound_integrable R m n hR hm hn C c hc).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_mixedInfiniteIntegrand_le R m n ν C c hC hc hν))

/-- The limit through the double integral is justified by a separable
integrable majorant. -/
theorem tendsto_mixed_double_euler_integral (R m n : ℕ)
    (hR : 0 < R) (hm : 0 < m) (hn : 0 < n)
    (ν : ArithmeticFunction ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    Tendsto (fun M : ℕ => ∫ t : ℝ, ∫ u : ℝ,
      mixedFiniteIntegrand R m n c M ν t u) atTop
      (𝓝 (∫ t : ℝ, ∫ u : ℝ, mixedInfiniteIntegrand R m n c ν t u)) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.prod volume)
    (mixedIntegralBound R m n C c)
    (fun M => (mixedFiniteIntegrand_continuous R m n M hR c hc ν).aestronglyMeasurable)
    (mixedIntegralBound_integrable R m n hR hm hn C c hc)
    (fun M => Filter.Eventually.of_forall (norm_mixedFiniteIntegrand_le R m n M ν C c hC hc hν))
    (Filter.Eventually.of_forall (fun z => tendsto_mixedFiniteIntegrand R m n ν C c hC hc hν z.1 z.2))
  have heach (M : ℕ) : (∫ z : ℝ × ℝ, mixedFiniteIntegrand R m n c M ν z.1 z.2
      ∂(volume.prod volume)) = ∫ t : ℝ, ∫ u : ℝ, mixedFiniteIntegrand R m n c M ν t u :=
    integral_prod _ (mixedFiniteIntegrand_integrable R m n M hR hm hn ν C c hC hc hν)
  have hinf : (∫ z : ℝ × ℝ, mixedInfiniteIntegrand R m n c ν z.1 z.2 ∂(volume.prod volume)) =
      ∫ t : ℝ, ∫ u : ℝ, mixedInfiniteIntegrand R m n c ν t u :=
    integral_prod _ (mixedInfiniteIntegrand_integrable R m n hR hm hn ν C c hC hc hν)
  simpa only [heach, hinf] using hlim

/-- Exact mixed local form in terms of the infinite raw Euler product, for
any multiplicative density with a prime `C/p` bound. -/
theorem bilinear_eq_infinite_euler_integral (R ell₁ ell₂ : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg₁ : 0 < S.card + ell₁) (hdeg₂ : 0 < S.card + ell₂)
    (ν : ArithmeticFunction ℝ) (hνmult : ν.IsMultiplicative) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) :
    (localBilinear (primorial R) ν
      (paddedWeight R (gpyCoefficient R ell₁ S))
      (paddedWeight R (gpyCoefficient R ell₂ S)) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ, mixedInfiniteIntegrand R (S.card + ell₁) (S.card + ell₂) c ν t u := by
  let A : ℂ := (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
  let Q : ℂ := (localBilinear (primorial R) ν (paddedWeight R (gpyCoefficient R ell₁ S))
    (paddedWeight R (gpyCoefficient R ell₂ S)) : ℂ)
  have heach : ∀ᶠ M : ℕ in atTop,
      A * (∫ t : ℝ, ∫ u : ℝ,
        mixedFiniteIntegrand R (S.card + ell₁) (S.card + ell₂) c M ν t u) = Q := by
    filter_upwards [eventually_ge_atTop R] with M hM
    have hq := bilinear_eq_double_euler_integral R M ell₁ ell₂ S hR hdeg₁ hdeg₂ c hc ν hνmult
    rw [← bilinear_primorial_extend R M hM ν (gpyCoefficient R ell₁ S)
      (gpyCoefficient R ell₂ S)] at hq
    exact hq.symm
  have hconst : Tendsto (fun M : ℕ => A * (∫ t : ℝ, ∫ u : ℝ,
      mixedFiniteIntegrand R (S.card + ell₁) (S.card + ell₂) c M ν t u)) atTop (𝓝 Q) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [heach] with M hM
    exact hM.symm
  have hlim := (tendsto_mixed_double_euler_integral R (S.card + ell₁) (S.card + ell₂)
    hR hdeg₁ hdeg₂ ν C c hC hc hν).const_mul A
  exact tendsto_nhds_unique hconst hlim

#print axioms mixedIntegralBound_integrable
#print axioms mixedInfiniteIntegrand_integrable
#print axioms tendsto_mixed_double_euler_integral
#print axioms bilinear_eq_infinite_euler_integral
end GPY.MixedEulerLimit
