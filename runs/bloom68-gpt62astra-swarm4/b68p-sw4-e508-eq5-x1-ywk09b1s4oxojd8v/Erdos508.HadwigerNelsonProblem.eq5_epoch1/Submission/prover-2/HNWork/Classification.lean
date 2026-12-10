import Submission.HNWork.ClassificationHaar
import Submission.HNWork.ClassificationPhysical
import Submission.HNWork.Reconstruct

/-! # Classification of finite rotation-invariant spectral measures

The Haar coefficient is exactly the mass of the complement of the common
projection sector. The residual measure is the restriction to that sector;
almost every character for this measure is continuous in the physical topology.
There is no normalization or ergodicity hypothesis. -/
noncomputable section
open Set MeasureTheory
namespace HNWork.Classification
open HNWork.Stationary HNWork.Dual HNWork.Micro

/-- The unnormalized split for any finite law invariant under the algebraic rotations. -/
theorem split_of_rotationInvariant {μ : Measure YΩ} [IsFiniteMeasure μ] (hμ : RotationInvariant μ) :
    Reconstruct.Split μ := by
  refine ⟨μ (event μ 1)ᶜ, μ.restrict (event μ 1), ?_, ae_continuous_on_sector hμ⟩
  rw [← complement_eq_smul_haar hμ, Measure.restrict_compl_add_restrict (measurableSet_event _ _)]

/-- **Spectral classification** in the exact form consumed by reconstruction. -/
theorem spectralClassification : HNWork.Reconstruct.SpectralClassification :=
  fun _ hμ ↦ split_of_rotationInvariant hμ

end HNWork.Classification
