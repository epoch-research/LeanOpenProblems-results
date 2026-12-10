import Mathlib

/-! # Concrete additive characters of a discrete group
The dual is the closed subtype of the pointwise-coordinate product, so its
measurable space is *definitionally* the coordinate sigma algebra. -/

open Set MeasureTheory
noncomputable section
namespace HNFormal.Bochner

variable (G : Type*) [AddCommGroup G]
/-- The dual written as its pointwise-coordinate law; at the algebraic plane this is
judgmentally the same type as `HNFormal.MomentDual`. -/
abbrev Dual := {f : G → UnitAddCircle // f 0 = 0 ∧ ∀ a b : G, f (a+b) = f a + f b}

variable {G}
def character (w : Dual G) : G →+ UnitAddCircle := ⟨⟨w.val, w.property.1⟩, w.property.2⟩

lemma dual_compact : CompactSpace (Dual G) := isCompact_iff_compactSpace.mp
  (((isClosed_setOfPred_map_zero G UnitAddCircle).inter (isClosed_setOfPred_map_add G UnitAddCircle)).isCompact)

lemma measurable_eval (a : G) : Measurable (fun w : Dual G ↦ w.val a) :=
  (measurable_pi_apply a).comp measurable_subtype_coe

/-- Evaluation at a site as an honest continuous circle-valued phase. -/
def phase (a : G) : C(Dual G, ℂ) :=
  ⟨fun w ↦ (AddCircle.toCircle (w.val a) : ℂ),
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((continuous_apply a).comp continuous_subtype_val))⟩

@[simp] lemma phase_zero : phase (0 : G) = 1 := by
  ext w
  simp [phase, w.property.1]

lemma phase_add (a b : G) : phase (a+b) = phase a * phase b := by
  ext w
  simp [phase, w.property.2, AddCircle.toCircle_add]

lemma phase_neg (a : G) : phase (-a) = star (phase a) := by
  ext w
  change (AddCircle.toCircle (character w (-a)) : ℂ) = star (AddCircle.toCircle (character w a) : ℂ)
  rw [map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

lemma measurable_phase (a : G) : Measurable (phase a) :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp (measurable_eval a)

end HNFormal.Bochner
