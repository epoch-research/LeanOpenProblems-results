import Submission.Up.UpEnd
import Submission.Radial.Regular

/-! # Reduction of the chromatic-number disproof to the open-dense obstruction -/

namespace Submission.Integration

/-- The only remaining input is the obstruction to five open independent sets of dense union. -/
theorem disproof_of_not_hasOpenDenseFive (hNo : ¬ BPmin.HasOpenDenseFive) :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  apply UpEnd.chromaticNumber_ne_five ?_ hNo
  intro p H _ _ _ f hf
  apply Radial.continuousAt_one_of_radialGram
  intro m x a
  simpa only [hf] using Radial.gram_nonneg (fun j ↦ f (x j)) a

/-- The same reduction, taking the open-dense obstruction directly in complex coordinates. -/
theorem disproof_of_no_complex_core
    (hNo : ¬ ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  apply disproof_of_not_hasOpenDenseFive
  rintro ⟨O, ho, hd, hi⟩
  apply hNo
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨fun i ↦ e ⁻¹' O i, fun i ↦ (ho i).preimage e.continuous, ?_, ?_⟩
  · rw [← Set.preimage_iUnion]
    exact hd.preimage e.toHomeomorph.isOpenMap
  · intro i x hx y hy hxy
    exact hi i (e x) hx (e y) hy ((e.isometry.dist_eq x y).trans hxy)

end Submission.Integration
