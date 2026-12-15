import Submission.GPY.MassEulerFactorization
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic line restrictions of the normalized mass Euler product

The fixed-tuple product is jointly continuous and holomorphic on every
complex affine line inside the established neighborhood.  This supplies a
local complex-analytic ingredient, not a uniform growing-tuple estimate or
a contour evaluation of the truncated GPY sums.
-/

open Complex Filter Finset Real
open scoped Topology BigOperators

set_option maxHeartbeats 3000000

namespace GPY.MassEulerAnalytic

open GPY.LocalAnalytic

/-- The locally uniform limit is jointly continuous. -/
theorem eulerProduct_continuousOn (S : Finset ℕ) :
    ContinuousOn (fun z : ℂ × ℂ => ∏' p : ℕ, factor S p z) region := by
  apply (hasProdLocallyUniformlyOn_factor S).tendstoLocallyUniformlyOn_finsetRange.continuousOn
  apply Filter.Frequently.of_forall
  intro N
  exact continuousOn_finsetProd _ (fun p hp => factor_continuousOn S p)

/-- A complex affine line in the two Dirichlet variables. -/
def affineLine (a b c d : ℂ) (w : ℂ) : ℂ × ℂ := (a * w + b, c * w + d)

/-- The part of this line in the open product-convergence region. -/
def affineRegion (a b c d : ℂ) : Set ℂ := affineLine a b c d ⁻¹' region

theorem affineLine_continuous (a b c d : ℂ) : Continuous (affineLine a b c d) := by
  unfold affineLine
  fun_prop

theorem affineRegion_open (a b c d : ℂ) : IsOpen (affineRegion a b c d) := by
  exact region_open.preimage (affineLine_continuous a b c d)

/-- Each fixed prime's normalized factor is holomorphic on every line
segment contained in the convergence region. -/
theorem factor_differentiableOn_affine (S : Finset ℕ) (p : ℕ) (a b c d : ℂ) :
    DifferentiableOn ℂ (fun w => factor S p (affineLine a b c d w))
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
        (1 - ((GPY.SingularSubsets.setResidues p S).card : ℂ) *
          (kernel p (a * w + b) + kernel p (c * w + d) -
            kernel p ((a * w + b) + (c * w + d)))) *
          (1 - kernel p ((a * w + b) + (c * w + d))) ^ S.card) := by fun_prop
    have hden : Differentiable ℂ (fun w : ℂ =>
        denominator S.card (kernel p (a * w + b)) (kernel p (c * w + d))) := by
      unfold denominator
      fun_prop
    have hden0 : ∀ w ∈ affineRegion a b c d,
        denominator S.card (kernel p (a * w + b)) (kernel p (c * w + d)) ≠ 0 := by
      intro w hw
      exact denominator_ne_zero_of_region S.card hp.two_le hw
    simpa only [affineLine, factor, if_pos hp, Pi.div_def] using
      hnum.differentiableOn.div hden.differentiableOn hden0
  · simpa only [factor, if_neg hp] using
      (differentiableOn_const (c := (1 : ℂ)) :
        DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (affineRegion a b c d))

/-- The product is holomorphic on every affine-line slice of the open
neighborhood.  In particular, it is holomorphic separately in each variable. -/
theorem eulerProduct_differentiableOn_affine (S : Finset ℕ) (a b c d : ℂ) :
    DifferentiableOn ℂ (fun w => ∏' p : ℕ, factor S p (affineLine a b c d w))
      (affineRegion a b c d) := by
  have hprod := (hasProdLocallyUniformlyOn_factor S).comp (affineLine a b c d)
    (Set.mapsTo_preimage _ _) (affineLine_continuous a b c d).continuousOn
  have hlim := hprod.tendstoLocallyUniformlyOn_finsetRange
  have hdiff : ∀ᶠ N : ℕ in atTop,
      DifferentiableOn ℂ (fun w => ∏ p ∈ Finset.range N, factor S p (affineLine a b c d w))
        (affineRegion a b c d) := by
    filter_upwards [] with N
    exact DifferentiableOn.fun_finsetProd (fun p hp => factor_differentiableOn_affine S p a b c d)
  exact hlim.differentiableOn hdiff (affineRegion_open a b c d)

#print axioms eulerProduct_continuousOn
#print axioms factor_differentiableOn_affine
#print axioms eulerProduct_differentiableOn_affine

end GPY.MassEulerAnalytic
