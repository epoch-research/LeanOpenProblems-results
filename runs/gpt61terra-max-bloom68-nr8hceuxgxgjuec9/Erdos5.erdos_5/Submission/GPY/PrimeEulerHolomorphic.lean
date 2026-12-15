import Submission.GPY.PrimeEulerFactorization
import Submission.GPY.MassEulerHolomorphic

/-!
# Holomorphic line restrictions of the prime-conditioned Euler product

For each fixed tuple and shift, the normalized prime-conditioned Euler
product is jointly continuous and holomorphic on every complex affine line
inside the established open neighborhood.  Uniformity for growing tuples
and the truncated-divisor asymptotics are separate problems.
-/

open Complex Filter Finset Real
open scoped Topology BigOperators

set_option maxHeartbeats 3000000

namespace GPY.PrimeEulerAnalytic

open GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.RootDensity

/-- The prime-conditioned product is jointly continuous on the region. -/
theorem eulerProduct_continuousOn (S : Finset ℕ) (h : ℕ) :
    ContinuousOn (fun z : ℂ × ℂ => ∏' p : ℕ, factor S h p z) region := by
  apply (hasProdLocallyUniformlyOn_factor S h).tendstoLocallyUniformlyOn_finsetRange.continuousOn
  apply Filter.Frequently.of_forall
  intro N
  exact continuousOn_finsetProd _ (fun p hp => factor_continuousOn S h p)

/-- Each prime-conditioned factor is holomorphic on every affine slice. -/
theorem factor_differentiableOn_affine (S : Finset ℕ) (h p : ℕ) (a b c d : ℂ) :
    DifferentiableOn ℂ (fun w => factor S h p (affineLine a b c d w))
      (affineRegion a b c d) := by
  classical
  by_cases hp : p.Prime
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hk : Differentiable ℂ (kernel p) := by
      unfold kernel
      exact ((differentiable_const (1 : ℂ)).add differentiable_id).neg.const_cpow (Or.inl hp0)
    have ha : Differentiable ℂ (fun w : ℂ => kernel p (a * w + b)) := by fun_prop
    have hb : Differentiable ℂ (fun w : ℂ => kernel p (c * w + d)) := by fun_prop
    have hc : Differentiable ℂ (fun w : ℂ => kernel p ((a * w + b) + (c * w + d))) := by fun_prop
    have hnum : Differentiable ℂ (fun w : ℂ =>
        perturbedNumerator (degree S h) ((p : ℂ) * (primeDensity S h p : ℂ))
          (kernel p (a * w + b)) (kernel p (c * w + d))
          (kernel p ((a * w + b) + (c * w + d)))) := by
      unfold perturbedNumerator
      fun_prop
    have hden : Differentiable ℂ (fun w : ℂ =>
        denominator (degree S h) (kernel p (a * w + b)) (kernel p (c * w + d))) := by
      unfold denominator
      fun_prop
    have hden0 : ∀ w ∈ affineRegion a b c d,
        denominator (degree S h) (kernel p (a * w + b)) (kernel p (c * w + d)) ≠ 0 := by
      intro w hw
      exact denominator_ne_zero_of_region (degree S h) hp.two_le hw
    simpa only [affineLine, factor, if_pos hp, Pi.div_def] using
      hnum.differentiableOn.div hden.differentiableOn hden0
  · simpa only [factor, if_neg hp] using
      (differentiableOn_const (c := (1 : ℂ)) :
        DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (affineRegion a b c d))

/-- The normalized prime-conditioned product is holomorphic on each
complex affine slice of the region, including both shift configurations. -/
theorem eulerProduct_differentiableOn_affine (S : Finset ℕ) (h : ℕ) (a b c d : ℂ) :
    DifferentiableOn ℂ (fun w => ∏' p : ℕ, factor S h p (affineLine a b c d w))
      (affineRegion a b c d) := by
  have hprod := (hasProdLocallyUniformlyOn_factor S h).comp (affineLine a b c d)
    (Set.mapsTo_preimage _ _) (affineLine_continuous a b c d).continuousOn
  have hlim := hprod.tendstoLocallyUniformlyOn_finsetRange
  have hdiff : ∀ᶠ N : ℕ in atTop,
      DifferentiableOn ℂ (fun w => ∏ p ∈ Finset.range N, factor S h p (affineLine a b c d w))
        (affineRegion a b c d) := by
    filter_upwards [] with N
    exact DifferentiableOn.fun_finsetProd (fun p hp => factor_differentiableOn_affine S h p a b c d)
  exact hlim.differentiableOn hdiff (affineRegion_open a b c d)

#print axioms eulerProduct_continuousOn
#print axioms factor_differentiableOn_affine
#print axioms eulerProduct_differentiableOn_affine

end GPY.PrimeEulerAnalytic
