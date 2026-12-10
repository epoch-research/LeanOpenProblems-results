import Submission.Proof.JetDeform
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.IsIntegral

/-! Receiving constants for the generic lift. The embedding fixes the *row*
field, not all physical complex numbers. We can therefore use the given
rational derivation on the whole physical field, with no stability premise. -/
namespace Audit104.MatchedSlice
noncomputable section
open Cardinal JetDeform IntermediateField
open scoped Cardinal Polynomial IntermediateField

/-- An auxiliary field of size at most continuum embeds in the ordinary complex
numbers over the specified countable coefficient field (all fields in `Type 0`). -/
theorem complex_embedding (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra k ℂ]
    (hk : #k ≤ ℵ₀) (hL : #L ≤ #ℂ) : Nonempty (L →ₐ[k] ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis k ℂ
  have hc : #ℂ = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hk
    (mk_complex ▸ aleph0_lt_continuum)
  obtain ⟨u⟩ : Nonempty (s ↪ t) := (Cardinal.le_def _ _).mp
    ((mk_le_of_injective (Subtype.val_injective (p := (· ∈ s)))).trans (hL.trans_eq hc))
  have hu := ht.1.comp u u.injective
  let g := (adjoin k (Set.range ((fun x : t ↦ (x : ℂ)) ∘ u))).val.comp
    (hu.aevalEquivField.toAlgHom.comp hs.1.reprField)
  let := hs.isAlgebraic_field
  obtain ⟨j,_⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) g
  exact ⟨j⟩

/-- Include the actual Gaussian orientation even when all rows are rational.
`physical` need not, and in the application cannot, be fixed on all of ℂ. -/
theorem oriented_embedding (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra k ℂ]
    (physical : ℂ →ₐ[k] L) (hk : #k ≤ ℵ₀) (hL : #L ≤ #ℂ) :
    ∃ j : L →ₐ[k] ℂ, ∀ c : k⟮Complex.I⟯, j (physical c) = (c : ℂ) := by
  let G := k⟮Complex.I⟯
  let u := physical.comp G.val
  let : Algebra G L := u.toRingHom.toAlgebra
  have : IsScalarTower k G L := .of_algebraMap_eq' u.comp_algebraMap.symm
  have hG : #G ≤ ℵ₀ := (cardinalMk_adjoin_le k {Complex.I}).trans
    (max_le (max_le hk (by rw [mk_singleton]; exact one_le_aleph0)) le_rfl)
  obtain ⟨j⟩ := complex_embedding G L hG hL
  exact ⟨j.restrictScalars k,j.commutes⟩

/-- The particular double enlargement used by `exists_minimal_lift` costs no
more than continuum. Even its *entire* cover field can be received over `k`. -/
theorem cover_cardinal (L : IntermediateField (RatFunc (Large ℂ)) (AlgebraicClosure (RatFunc (Large ℂ)))) :
    #L ≤ #ℂ := by
  have hc := aleph0_le_mk ℂ
  have hlarge : #(Large ℂ) ≤ #ℂ := by
    apply (Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing (MvPolynomial ℕ ℂ)) _).trans
    rw [mk_fractionRing,MvPolynomial.cardinalMk_eq_max,mk_nat]
    exact max_le (max_le (max_le le_rfl hc) hc) hc
  apply (mk_le_of_injective (f := (Subtype.val : L → AlgebraicClosure _)) Subtype.val_injective).trans
  apply (Algebra.IsAlgebraic.cardinalMk_le_max (RatFunc (Large ℂ)) _).trans
  rw [IsFractionRing.cardinalMk (Polynomial (Large ℂ)) (RatFunc (Large ℂ)),Polynomial.cardinalMk_eq_max]
  exact max_le (max_le hlarge hc) hc

/-- Convenient actual row field ℚ(i), with its given inclusion in ℂ. -/
abbrev Gaussian := ℚ⟮Complex.I⟯

scoped instance gaussianAlgebra : Algebra ℚ Gaussian := Gaussian.algebra
scoped instance gaussianFinite : FiniteDimensional ℚ Gaussian := adjoin.finiteDimensional Complex.isIntegral_rat_I

end
end Audit104.MatchedSlice
