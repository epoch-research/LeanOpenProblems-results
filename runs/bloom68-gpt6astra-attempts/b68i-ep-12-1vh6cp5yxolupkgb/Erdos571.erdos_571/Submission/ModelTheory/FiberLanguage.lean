import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Escape polynomials for definable fibers in characteristic two

The public interface uses a ring formula with coefficient, parameter, and fiber
variables. The generated field is an intermediate **field**, not an algebra.
The bound on fibers is expressed by the absence of an injective finite family.
-/

set_option backward.isDefEq.respectTransparency false

namespace TuranLower.PolynomialEscape

open FirstOrder FirstOrder.Language

attribute [local instance 50] ZMod.algebra

abbrev FiberFormula (P u M : ℕ) := Language.ring.Formula (Fin P ⊕ (Fin u ⊕ Fin M))

def assignment {K : Type*} {P u M : ℕ}
    (C : Fin P → K) (W : Fin u → K) (X : Fin M → K) :
    Fin P ⊕ (Fin u ⊕ Fin M) → K := Sum.elim C (Sum.elim W X)

/-- A compatible interpretation of the ring language is uniquely determined by the ring
operations. This removes model-theoretic structure arguments from the public interface. -/
theorem compatibleRing_structure_eq {K : Type*} [CommRing K] [c : Ring.CompatibleRing K] :
    c.toStructure = (Ring.compatibleRingOfRing K).toStructure := by
  apply Language.Structure.ext
  · funext n f xs
    cases f with
    | add => exact c.funMap_add xs
    | mul => exact c.funMap_mul xs
    | neg => exact c.funMap_neg xs
    | zero => exact c.funMap_zero xs
    | one => exact c.funMap_one xs
  · funext n r
    cases r

/-- Evaluation of a fiber formula using the ordinary ring operations of `K`. -/
def FiberFormula.Holds {K : Type*} [CommRing K] {P u M : ℕ}
    (φ : FiberFormula P u M) (C : Fin P → K) (W : Fin u → K) (X : Fin M → K) : Prop :=
  @Formula.Realize Language.ring K (Ring.compatibleRingOfRing K).toStructure _ φ
    (assignment C W X)

/-- The public, canonical semantics agrees with any compatible ring interpretation. -/
theorem FiberFormula.holds_iff_realize {K : Type*} [CommRing K] [c : Ring.CompatibleRing K]
    {P u M : ℕ} (φ : FiberFormula P u M) (C : Fin P → K) (W : Fin u → K) (X : Fin M → K) :
    φ.Holds C W X ↔ φ.Realize (assignment C W X) := by
  unfold FiberFormula.Holds
  rw [← compatibleRing_structure_eq (c := c)]

/-- The field generated over `F₂` by coefficients, parameters, and all fiber entries. -/
noncomputable def configurationField {K : Type*} [Field K] [CharP K 2]
    {P u M s : ℕ} (C : Fin P → K) (W : Fin u → K) (X : Fin s → Fin M → K) :
    IntermediateField (ZMod 2) K :=
  IntermediateField.adjoin (ZMod 2)
    (Set.range C ∪ Set.range W ∪ Set.range (fun i : Fin s × Fin M => X i.1 i.2))

end TuranLower.PolynomialEscape
