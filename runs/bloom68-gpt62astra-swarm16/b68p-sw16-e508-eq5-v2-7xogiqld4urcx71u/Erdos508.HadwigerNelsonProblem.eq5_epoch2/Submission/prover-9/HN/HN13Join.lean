import Submission.HN.HN13Limit
import Submission.HN.HN12.RadonFixed
import Submission.HN.P6Aux.CurveTriangle

/-!
# Orthogonality of the annular trace to the flat Radon profile

On the unnormalized angle-offset cylinder, the curved transforms of weakly tested
root indicators converge in `L¹` to the flat transform of the disk profile. At each
positive scale the physical annular and curved profiles have zero product. Testing
the annular convergence against the *fixed* flat profile passes this exclusion to
the limit. No convergence of the centers or extraction of a subsequence is needed.
-/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace HNFixedRadon
open HNCircleKernel HNProfile

/-- The moving-input and fixed-input estimates use definitionally the same cylinder,
full-circle arclength, and signed radial offset. -/
theorem tendsto_integral_abs_curved_sub_flat_of_tests {R L : ℝ} (hL : 0 ≤ L)
    {fn : ℕ → ℂ → ℝ} {f : ℂ → ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0))
    (hfn : ∀ n, MassTest R (fn n)) (hf : MassTest R f) (ht : Tests (disk R) fn f) :
    Tendsto (fun n ↦ ∫ p, |curved (e n) (fn n) p - flat f p| ∂cylinder L) atTop (𝓝 0) :=
  tendsto_output_of_fixed hL he hfn hf ht (integrable_flat L hf.integrable)
    ((tendsto_integral_abs_curved_sub_flat L hf.integrable).comp he)

end HNFixedRadon

/-- The support bound in `DiskProfile` is the vanishing condition in `MassTest 1`. -/
theorem HN13Marginal.DiskProfile.massTest {f : ℂ → ℝ} (hf : HN13Marginal.DiskProfile f) :
    HNCircleKernel.MassTest 1 f := by
  refine ⟨hf.measurable, hf.range, fun z hz ↦ ?_⟩
  by_contra hne
  exact hz.not_ge (mem_closedBall_zero_iff.mp (hf.support_subset hne))

theorem HNCircleKernel.MassTest.diskProfile {f : ℂ → ℝ} (hf : HNCircleKernel.MassTest 1 f) :
    HN13Marginal.DiskProfile f := by
  refine ⟨hf.meas, fun z hz ↦ mem_closedBall_zero_iff.mpr ?_, hf.range⟩
  exact le_of_not_gt (fun hout ↦ hz (hf.vanishes z hout))

namespace HN13Join
open HN13Physical HNProfile

/-- Borel root indicators are admissible on the unit disk at every scale. -/
theorem massTest_u (b : ℂ) (ε : ℝ) {S : Set ℂ} (hS : MeasurableSet S) :
    HNCircleKernel.MassTest 1 (u b ε S) :=
  (show HN13Marginal.DiskProfile (u b ε S) from
    ⟨measurable_u b ε hS, support_u_subset b ε S, u_mem_Icc b ε S⟩).massTest

/-- Borel annular indicators are bounded admissible weights at every scale. -/
theorem unitMass_h (b : ℂ) (ε : ℝ) {S : Set ℂ} (hS : MeasurableSet S) (L : ℝ) :
    UnitMass (cylinder L) (h b ε S) :=
  ⟨(measurable_h b ε hS).aestronglyMeasurable, .of_forall (h_mem_Icc b ε S)⟩

/-- Joint a.e. orthogonality on `(-π,π] × [-2,2]` for an actual Borel unit-independent
set. The right-hand limit of `e` requires positivity only eventually. -/
theorem ae_mul_flat_eq_zero {S : Set ℂ} (hS : MeasurableSet S) (hind : UnitIndependent S)
    {b : ℕ → ℂ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0))
    {f : ℂ → ℝ} (hf : HN13Marginal.DiskProfile f) {H : ℝ × ℝ → ℝ}
    (hu : Tests (HNCircleKernel.disk 1) (fun n ↦ u (b n) (e n) S) f)
    (hh : Tests (cylinder 2) (fun n ↦ h (b n) (e n) S) H)
    (hH : UnitMass (cylinder 2) H) :
    ∀ᵐ a ∂cylinder 2, H a * HN13Marginal.flat f a.1 a.2 = 0 := by
  have hU n := massTest_u (b n) (e n) hS
  have hhn n := unitMass_h (b n) (e n) hS 2
  have hflat : Integrable (fun a : ℝ × ℝ ↦ HN13Marginal.flat f a.1 a.2) (cylinder 2) :=
    HNFixedRadon.integrable_flat 2 hf.integrable
  obtain ⟨he0, hepos⟩ := tendsto_nhdsWithin_iff.mp he
  have hsmall := (he0.mul_const 2).eventually_le_const (by norm_num : 0 * (2 : ℝ) < 1 / 2)
  refine HN13Limit.limit_orthogonal (Gn := fun n ↦ curved (e n) (u (b n) (e n) S))
    ?_ hflat (.of_forall fun a ↦ (hf.flat_mem_Icc a.1 a.2).1)
    (fun n ↦ ⟨(hhn n).meas, (hhn n).range⟩) ⟨hH.meas, hH.range⟩ (hh _ hflat)
    (HNFixedRadon.tendsto_integral_abs_curved_sub_flat_of_tests (L := 2) (by norm_num)
      he hU hf.massTest hu) ?_
  · filter_upwards [hepos, hsmall] with n hn hs
    exact HNFixedRadon.integrable_curved hn hs (hU n).integrable
  · filter_upwards [hepos] with n hn
    exact .of_forall (h_mul_curved_u (b n) hn hind)

end HN13Join
