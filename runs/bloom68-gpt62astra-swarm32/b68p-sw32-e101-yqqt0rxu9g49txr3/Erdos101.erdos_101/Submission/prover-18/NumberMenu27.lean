import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.NumberField.Basic

/-!
# A countable menu of embedded number fields
-/

namespace NumberMenu27

section FiniteSubextensions

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

def adjoinAlgFinset (s : Finset {x : E // IsAlgebraic F x}) : IntermediateField F E :=
  IntermediateField.adjoin F (s.map (Function.Embedding.subtype _) : Set E)

theorem finiteDimensional_iff_exists_adjoinAlgFinset (C : IntermediateField F E) :
    FiniteDimensional F C ↔ ∃ s, adjoinAlgFinset F E s = C := by
  constructor
  · intro hC
    classical
    obtain ⟨t, ht⟩ : C.FG := IntermediateField.essFiniteType_iff.mp inferInstance
    have htC : (t : Set E) ⊆ C := IntermediateField.adjoin_le_iff.mp ht.le
    have halg (x : E) (hx : x ∈ t) : IsAlgebraic F x :=
      IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨x, htC hx⟩ : C))
    exact ⟨t.subtype (IsAlgebraic F), by rw [adjoinAlgFinset, Finset.subtype_map_of_mem halg, ht]⟩
  · rintro ⟨s, rfl⟩
    exact IntermediateField.finiteDimensional_adjoin fun _ hx ↦
      (s.property_of_mem_map_subtype hx).isIntegral

theorem countable_finiteSubextensions [Countable F] :
    Set.Countable {C : IntermediateField F E | FiniteDimensional F C} := by
  have : Countable {x : E // IsAlgebraic F x} := (Algebraic.countable F E).to_subtype
  exact (Set.countable_range (adjoinAlgFinset F E)).mono fun C hC ↦
    (finiteDimensional_iff_exists_adjoinAlgFinset F E C).mp hC

end FiniteSubextensions


theorem countable_numberField (L : Type*) [Field L] [NumberField L] : Countable L :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

section NumberFields

variable (K : Type*) [Field K] [CharZero K]

theorem numberField_iff_finiteDimensional (C : IntermediateField ℚ K) :
    NumberField C ↔ FiniteDimensional ℚ C :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ NumberField.of_module_finite ℚ C⟩



theorem countable_numberFields : Set.Countable {C : IntermediateField ℚ K | NumberField C} :=
  (countable_finiteSubextensions ℚ K).mono fun C hC ↦ (numberField_iff_finiteDimensional K C).mp hC


theorem numberField_carrier_countable (C : IntermediateField ℚ K) (hC : NumberField C) :
    (C : Set K).Countable := countable_numberField C




theorem numberField_menu : ∃ menu : ℕ → IntermediateField ℚ K,
    Set.range menu = {C : IntermediateField ℚ K | NumberField C} ∧
    ∀ n, (menu n : Set K).Countable := by
  have hbot : NumberField (⊥ : IntermediateField ℚ K) := NumberField.of_module_finite ℚ _
  obtain ⟨menu, hr⟩ := (countable_numberFields K).exists_eq_range ⟨⊥, hbot⟩
  refine ⟨menu, hr.symm, fun n ↦ numberField_carrier_countable K (menu n) ?_⟩
  exact hr.ge (Set.mem_range_self n)

end NumberFields


end NumberMenu27

