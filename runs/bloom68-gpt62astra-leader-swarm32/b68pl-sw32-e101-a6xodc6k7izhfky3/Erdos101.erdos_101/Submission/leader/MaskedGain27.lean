import Submission.MaskedField27
import Submission.GainLift24

namespace Erdos101.MaskedField27
open PrimaryType8 IntermediateField Set
noncomputable section
variable {ι : Type*} (D : Diagram ι) (T : Set ι)

/-- Heredity of finite generation inside the active field, even when the ambient
parent is a potentially much larger fraction field. This is stated on literal
subfields of the parent to avoid changing the recorded values of holonomy words. -/
theorem subordinate (hfg : Algebra.EssFiniteType ℚ (diag D T).CoordField)
    (L : IntermediateField ℚ D.CoordField) (hL : L ≤ active D T) : L.FG := by
  let := hfg
  let f := incl D T
  obtain ⟨U,hU,he⟩ := IntermediateField.fg_def.mp (GainDescent24.intermediate_fg (L.comap f))
  refine IntermediateField.fg_def.mpr ⟨f '' U,hU.image _,?_⟩
  rw [← IntermediateField.adjoin_map,he, IntermediateField.map_comap_eq_self]
  rw [incl_range]; exact hL

/-- If all cyclic gains are algebraic they jointly generate a *single number field*,
not just a union of unrelated algebraic extensions on finite subdiagrams. -/
theorem numberField (hfg : Algebra.EssFiniteType ℚ (diag D T).CoordField)
    (G : Set D.CoordField) (hG : G ⊆ active D T) (halg : ∀ x ∈ G, IsAlgebraic ℚ x) :
    NumberField (IntermediateField.adjoin ℚ G) := by
  let L := IntermediateField.adjoin ℚ G
  have hL : L ≤ active D T := adjoin_le_iff.mpr hG
  have : Algebra.EssFiniteType ℚ L := by
    rw [show DivisionRing.toRatAlgebra = L.algebra' from Subsingleton.elim _ _]
    exact IntermediateField.essFiniteType_iff.mpr (subordinate D T hfg L hL)
  have : Algebra.IsAlgebraic ℚ L := by
    rw [show DivisionRing.toRatAlgebra = L.algebra' from Subsingleton.elim _ _]
    exact IntermediateField.isAlgebraic_adjoin fun x hx => (halg x hx).isIntegral
  have hf := Algebra.finite_of_essFiniteType_of_isAlgebraic (F:=ℚ) (E:=L)
  refine @NumberField.mk L _ inferInstance ?_
  exact hf

end
end Erdos101.MaskedField27
#print axioms Erdos101.MaskedField27.subordinate
#print axioms Erdos101.MaskedField27.numberField
