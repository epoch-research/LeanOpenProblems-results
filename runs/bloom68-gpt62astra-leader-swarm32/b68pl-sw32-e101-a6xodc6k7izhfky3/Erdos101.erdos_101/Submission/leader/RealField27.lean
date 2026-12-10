import Submission.MaskedGain27
import Submission.RealPlace20

/-! After finite generation of the retained component, all its coordinates (and any
subfield of them in the original unmasked fraction field) admit one faithful real drawing.
This embedding preserves all incidence/nonincidence, NOT the original ordered-field order. -/
namespace Erdos101.MaskedField27
open PrimaryType8 IntermediateField
noncomputable section
variable {ι : Type*} (D : Diagram ι) (T : Set ι)

theorem real (hfg : Algebra.EssFiniteType ℚ (diag D T).CoordField) : Nonempty ((diag D T).CoordField →+* ℝ) := by
  obtain ⟨u,⟨f⟩⟩ := (diag D T).exists_ultra_embedding
  have : CharZero (diag D T).CoordField := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : Algebra.EssFiniteType ℚ (diag D T).CoordField := by
    convert hfg using 1
    exact Subsingleton.elim _ _
  exact RealPlace20.exists_real_embedding_of_ultrapower u f

theorem real_active (hfg : Algebra.EssFiniteType ℚ (diag D T).CoordField) : Nonempty (active D T →+* ℝ) := by
  obtain ⟨f⟩ := real D T hfg
  exact ⟨f.comp (equivActive D T).symm.toRingHom⟩

theorem real_subordinate (hfg : Algebra.EssFiniteType ℚ (diag D T).CoordField)
    (L : IntermediateField ℚ D.CoordField) (hL : L ≤ active D T) : L.FG ∧ Nonempty (L →+* ℝ) := by
  obtain ⟨f⟩ := real_active D T hfg
  exact ⟨subordinate D T hfg L hL,⟨f.comp (Subfield.inclusion (show L.toSubfield ≤ (active D T).toSubfield from hL))⟩⟩

end
end Erdos101.MaskedField27
#print axioms Erdos101.MaskedField27.real_subordinate
