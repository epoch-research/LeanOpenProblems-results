import Submission.Proof.SecantZoomScale
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.SetTheory.Cardinal.Subfield

/-! # Only the finitely generated part of the residue field is embedded
No cardinality constraint on the ambient field, and no global embedding
chosen across different tables. Works across universes.
-/
namespace SecantZoom
noncomputable section
open scoped Cardinal
open Cardinal

theorem embeds_countable (F : Type*) [Field F] [CharZero F] [Countable F] : Nonempty (F →+* ℂ) := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := mk_complex ▸ aleph0_lt_continuum
  have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 hc
  let : Infinite t := aleph0_le_mk_iff.mp (hc.le.trans_eq h)
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat s
  let w := (Subtype.val : t → ℂ) ∘ (Infinite.natEmbedding t) ∘ f
  have hi : AlgebraicIndependent ℚ w := ht.1.comp _ ((Infinite.natEmbedding t).injective.comp hf)
  let P := Algebra.adjoin ℚ (Set.range (Subtype.val : s → F))
  let j := hs.1.aevalEquiv.symm
  let g : P →+* ℂ := (MvPolynomial.aeval w (R:=ℚ)).toRingHom.comp j.toRingEquiv.toRingHom
  have gi : Function.Injective g := by
    intro a b e; exact j.injective ((algebraicIndependent_iff_injective_aeval.1 hi) (show MvPolynomial.aeval w (j a) = MvPolynomial.aeval w (j b) from e))
  let : Algebra P ℂ := g.toAlgebra
  let : Module.IsTorsionFree P ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr gi
  let : Algebra.IsAlgebraic P F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R:=P) : F →ₐ[P] ℂ).toRingHom⟩

theorem embeds_finite_part {k : Type*} [Field k] [CharZero k] (S : Finset k) :
    Nonempty (Subfield.closure (S : Set k) →+* ℂ) := by
  have h := Subfield.cardinalMk_closure_le_max (S : Set k)
  let := mk_le_aleph0_iff.mp (h.trans (max_le (mk_le_aleph0 (α := (S : Set k))) le_rfl))
  exact embeds_countable _

def Exact.toZoom {K k : Type*} [Field k] [CharZero k] {D : Digits K k} {T : Table} (E : Exact D T) : Zoom :=
  E.zoom (embeds_finite_part E.generators).some
end
end SecantZoom
