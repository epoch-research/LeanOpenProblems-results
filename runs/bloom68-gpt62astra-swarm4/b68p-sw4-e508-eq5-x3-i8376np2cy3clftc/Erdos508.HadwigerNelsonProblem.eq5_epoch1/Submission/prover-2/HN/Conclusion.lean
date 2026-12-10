import Submission.HN.Extraction
import Submission.HN.FieldFinish
import Submission.HN.PackChart
import Submission.HN.ResearchDense4.RepairConclusion

/-! # From ordinary five-colorability to a forbidden dense open five-color chart -/
namespace HNFormal

/-- There is no ordinary proper five-coloring of the algebraic complex plane. -/
theorem no_algebraic_five : ¬ HNAuditExtraction.AlgebraicFive := by
  rintro ⟨c,hc⟩
  have hproper : O0.Proper c := O0.proper_iff_dist.mpr hc
  obtain ⟨ν,hν⟩ := O0.exists_invariant_probability c hproper
  obtain ⟨P⟩ := O0.pack_nonempty hν HNM.circleLaw
  exact HN4.no_chart (HNM.pack_has_chart P)

/-- In particular, equality to five for the full unit-distance plane graph is impossible. -/
theorem plane_chromatic_ne_five : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 :=
  HNAuditExtraction.target_of_not_algebraicFive no_algebraic_five

end HNFormal
