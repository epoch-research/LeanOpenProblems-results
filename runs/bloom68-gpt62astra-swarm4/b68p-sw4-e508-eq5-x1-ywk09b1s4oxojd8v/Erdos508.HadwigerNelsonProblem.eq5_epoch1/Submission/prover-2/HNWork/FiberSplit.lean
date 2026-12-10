import Submission.HNWork.FiberAtoms
import Submission.HNWork.FiberFourier

/-! # The conditional dichotomy on the Gaussian dual (§1)

For every finite `V,W`-invariant measure, the conditional law over `P` is
Dirac at the samples of `atomGraph μ`. Its complementary restriction is
exactly a scalar multiple of Haar. Both restrictions are invariant, and the
predictable graph is Haar-null. No normalization or ergodicity is assumed.

Main API: `HNWork.GD.fiberSplit`; the canonical Haar equality is
`HNWork.GD.diffuse_eq_smul_haar`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace HNWork.GD
open HNWork.GaussianTower HNWork.Dual

private theorem eq_smul_haar_of_coeff_zero (ν : Measure Y) [IsFiniteMeasure ν]
    (h : ∀ z : B, z ≠ 0 → coeff ν z = 0) : ν = ν univ • haar B := by
  have : IsFiniteMeasure (ν univ • haar B) := (haar B).smul_finite (measure_ne_top _ _)
  apply Dual.measure_ext; intro z
  by_cases hz : z = 0
  · subst z; simp [measureReal_def, Measure.smul_apply]
  · rw [h z hz]; unfold coeff; rw [integral_smul_measure]
    change 0 = _ • coeff (haar B) z
    rw [coeff_haar_eq_zero_of_exists (exists_e_ne_one hz), smul_zero]

/-- Exact finite-measure version of the diffuse-fibers-give-Haar conclusion. -/
theorem diffuse_eq_smul_haar (μ : Measure Y) [IsFiniteMeasure μ] (hμ : Invariant μ) :
    μ.restrict (atomGraph μ)ᶜ = μ (atomGraph μ)ᶜ • haar B := by
  rw [← Measure.restrict_apply_univ (μ := μ) (atomGraph μ)ᶜ]
  apply eq_smul_haar_of_coeff_zero
  rw [← diffuse_comp μ]
  exact coeff_zero_of_diffuse_pairs (μ.map P) (diffuseLaw μ)
    (by rw [diffuse_comp]; exact (atomGraph_invariants μ hμ).2) (diffuse_pair_support μ hμ)

/-- Conditional dichotomy, with both restrictions stationary and the diffuse
measure given explicitly. The two terms are mutually singular. -/
theorem fiberSplit_eq_haar (μ : Measure Y) [IsFiniteMeasure μ] (hμ : Invariant μ) :
    ∃ A : Set Y, MeasurableSet A ∧ Invariant (μ.restrict A) ∧ Determined (μ.restrict A) ∧
      Invariant (μ.restrict Aᶜ) ∧ μ.restrict Aᶜ = μ Aᶜ • haar B ∧ haar B A = 0 :=
  ⟨atomGraph μ, measurableSet_atomGraph μ, (atomGraph_invariants μ hμ).1, atomGraph_determined μ,
    (atomGraph_invariants μ hμ).2, diffuse_eq_smul_haar μ hμ,
    haar_null_of_injOn_P (measurableSet_atomGraph μ) (injOn_atomGraph μ)⟩

/-- §1 split: predictable on a measurable Haar-null set and absolutely
continuous with respect to Haar off it. -/
theorem fiberSplit (μ : Measure Y) [IsFiniteMeasure μ] (hμ : Invariant μ) :
    ∃ A : Set Y, MeasurableSet A ∧ Invariant (μ.restrict A) ∧ Determined (μ.restrict A) ∧
      μ.restrict Aᶜ ≪ haar B ∧ haar B A = 0 := by
  obtain ⟨A,hA,hi,hd,_,he,hn⟩ := fiberSplit_eq_haar μ hμ
  exact ⟨A,hA,hi,hd,he ▸ Measure.smul_absolutelyContinuous,hn⟩

end HNWork.GD
