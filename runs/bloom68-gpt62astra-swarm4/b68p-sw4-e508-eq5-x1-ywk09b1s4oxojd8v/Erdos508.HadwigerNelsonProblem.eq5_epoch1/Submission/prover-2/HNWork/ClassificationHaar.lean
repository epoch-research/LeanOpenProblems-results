import Submission.HNWork.ClassificationSector

/-! # The complementary sector is Haar on the full dual

For each nonzero physical site `z`, the Fourier test there is just the test
at `1 : B` after projecting by `P z`. All these projections have proportional
Haar law on the same complementary event. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace HNWork.Classification
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower HNWork.Micro

private theorem coeff_projection_one (ν : Measure YΩ) (z : Ω) :
    coeff (ν.map (P z)) (1 : B) = coeff ν z := by
  rw [P, coeff_map_precomp]; change coeff ν (z * asΩ 1) = _
  rw [map_one, mul_one]

variable {μ : Measure YΩ} [IsFiniteMeasure μ]

theorem complement_eq_smul_haar (hμ : RotationInvariant μ) :
    μ.restrict (event μ 1)ᶜ = μ (event μ 1)ᶜ • haar Ω := by
  let m := μ.restrict (event μ 1)ᶜ
  have hz (z : Ω) (hne : z ≠ 0) : coeff m z = 0 := by
    have he := (event_ae_eq_one hμ hne).compl
    have hm : m.map (P z) = μ (event μ z)ᶜ • haar B := by
      dsimp only [m]; rw [Measure.restrict_congr_set he.symm, offLaw_eq hμ]
    rw [← coeff_projection_one, hm, coeff, integral_smul_measure]
    change _ • coeff (haar B) (1 : B) = 0
    rw [coeff_haar_eq_zero_of_exists (exists_e_ne_one one_ne_zero), smul_zero]
  have : IsFiniteMeasure (μ (event μ 1)ᶜ • haar Ω) := (haar Ω).smul_finite (measure_ne_top _ _)
  apply Dual.measure_ext; intro z
  by_cases h : z = 0
  · subst z; simp [measureReal_def, Measure.smul_apply]
  · change coeff m z = _
    rw [hz z h, coeff, integral_smul_measure]
    change 0 = _ • coeff (haar Ω) z
    rw [coeff_haar_eq_zero_of_exists (exists_e_ne_one h), smul_zero]

end HNWork.Classification
