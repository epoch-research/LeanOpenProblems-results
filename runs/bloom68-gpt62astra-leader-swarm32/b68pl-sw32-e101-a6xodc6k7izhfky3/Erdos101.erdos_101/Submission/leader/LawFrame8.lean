import Submission.Chamber8
/-! Base data for using finite-place theorems (which require positive chart dimension)
at the stationary law produced by `Stationary8.branches`. -/
namespace Erdos101.Stationary8.Chamber.Law
open PrimaryType8 Stencil8 ActiveChart8 AtlasSpatial8 MeasureTheory SquareErgodic15 Set
open scoped Classical
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {A : FieldFamily Ω ι} {μ : Measure Ω}
  {B : ZAction μ} {C : Coordinates A Lattice} {P : Ω → Prop} {J : Chamber B C P} {T : Moves C B.run} (Z : J.Law T)
private local instance : ∀x : J.support.s, NumberField (E (J.support.coords C) x) := J.number

/-- Existence of a true root certifies positive chart dimension; the input need not have
had a true mark at every sample. -/
theorem dim_pos : 0 < Z.d := by
  obtain ⟨w,hw⟩ := nonempty_of_measure_ne_zero Z.pos.ne'
  have ne := true_column_ne_zero Z.atlas w (⟨0,hw⟩ : (model Z.atlas).Live w) 0
  by_contra! h
  apply ne; funext i
  have hi := i.isLt
  omega

/-- The literal branch field is an actual number field, with its ordinary ℚ-algebra,
not merely a field abstractly isomorphic to one with a different scalar action. -/
theorem num_field : NumberField Z.K.1 := by
  refine @NumberField.mk _ _ inferInstance ?_
  have hd := Z.K.2
  rwa [show DivisionRing.toRatAlgebra = Z.K.1.algebra' from Subsingleton.elim _ _]

/-- A single nondependent qualifier, matching the transported absolute place. -/
abbrev realPlace : Z.K.1 →+* ℝ := Z.K.1.subtype

/-- Borel data in the exact f621 `vector` convention, before adjoining any adelic marks. -/
theorem roots_meas (z : Lattice) : Measurable (fun w => (model Z.atlas).hot w z) := (measTests Z.atlas).hot _

theorem slots_meas (z : Lattice) (i : Fin 4) : Measurable (fun w => (model Z.atlas).q w ((model Z.atlas).row w z i)) := by
  simpa only [q_row] using Z.atlas.mq (z,i)

theorem hot_nonzero (w : J.Sample Z.K Z.d) (z : Lattice) (hz : (model Z.atlas).hot w z) (i : Fin 4) :
    (model Z.atlas).q w ((model Z.atlas).row w z i) ≠ 0 := true_column_ne_zero Z.atlas w ⟨z,hz⟩ i

end
end Erdos101.Stationary8.Chamber.Law
