import Submission.Replica17.Measure.OpenOfMeasurable29

/-! # From a regular five-label process to a dense union of independent open sets -/

open MeasureTheory Set Function

namespace Replica17.Measure

/-- A continuous off-diagonal coincidence profile and almost-sure properness at each
fixed unit pair yield disjoint open independent masks with dense union. The process
is required to be measurable only at each fixed site. -/
theorem exists_dense_open_of_regular_process {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [IsProbabilityMeasure μ] (X : ℂ → Ω → Fin 5)
    (hX : ∀ x, Measurable (X x))
    (hreg : ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = F (dist x y))
    (hproper : ∀ x y, dist x y = 1 → ∀ᵐ ω ∂μ, X x ω ≠ X y ω) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      Pairwise (Disjoint on O) ∧ ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  obtain ⟨F, hF, hcov⟩ := hreg
  apply Reg29.open_of_measurable
  apply ColorCov23.masks_of_regular_gram μ X (fun x i => (hX x) (measurableSet_singleton i))
    (fun x y => F (dist x y)) (hF.comp continuous_dist) hcov
  intro x y hxy
  have hne : x ≠ y := by rintro rfl; simp at hxy
  rw [← hcov _ _ hne, measureReal_eq_zero_iff]
  simpa using ae_iff.1 (hproper _ _ hxy)

end Replica17.Measure

export Replica17.Measure (exists_dense_open_of_regular_process)

