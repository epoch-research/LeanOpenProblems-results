import Submission.Integration.Disproof

/-! # Five open unit-independent sets of dense union in complex coordinates -/

namespace Submission.Upstream

/-- The chromatic-number hypothesis alone supplies the open sets; no measurability
or regularity of the original coloring is assumed. -/
theorem exists_openDenseFive_of_chromaticNumber_eq_five
    (hχ : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 5) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 :=
  Classical.byContradiction fun hNo ↦ Integration.disproof_of_no_complex_core hNo hχ

end Submission.Upstream
