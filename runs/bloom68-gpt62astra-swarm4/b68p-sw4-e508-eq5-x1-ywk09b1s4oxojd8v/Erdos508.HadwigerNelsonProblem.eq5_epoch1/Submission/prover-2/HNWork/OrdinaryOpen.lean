import Submission.HNWork.Classification
import Submission.HNReg.Open

/-! Transfer an arbitrary 5-colorability assumption, without a regularity hypothesis,
  to a proper dense-open five-color cover. -/
open Set

theorem HNWork.denseOpen_of_chromaticNumber_le
    (h : (SimpleGraph.UnitDistancePlaneGraph univ).chromaticNumber ≤ 5) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      (∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) := by
  obtain ⟨A, hm, hc, hp⟩ := HNWork.Reconstruct.exists_borel_cover_of_chromaticNumber_le
    (k := 5) HNWork.Classification.spectralClassification h
  exact HNReg.dense_open_of_borel A hm hc hp

#print axioms HNWork.denseOpen_of_chromaticNumber_le
