import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Selection of an invertible column minor, packaging both the pivot and
nonpivot indices in one equivalence, for the incidence charts. -/

namespace TuranLower

/-- A surjective matrix over a field has a partition of the columns with a
square nonsingular first block. The size of the other block is fixed. -/
theorem exists_pivot {E Row Col : Type*} [Field E] [Fintype Row] [Fintype Col] [DecidableEq Row]
    (A : Matrix Row Col E) (hA : Function.Surjective A.mulVec) :
    ∃ e : Row ⊕ Fin (Fintype.card Col - Fintype.card Row) ≃ Col,
      (A.submatrix id (fun j ↦ e (.inl j))).det ≠ 0 := by
  classical
  obtain ⟨κ, f, hf, hspan, hind⟩ := exists_linearIndependent' E A.col
  let := Fintype.ofInjective f hf
  have htop : Submodule.span E (Set.range A.col) = ⊤ :=
    A.range_mulVecLin.symm.trans (LinearMap.range_eq_top.mpr hA)
  let basis := Module.Basis.mk hind (hspan.trans htop).ge
  have hcard : Fintype.card Row = Fintype.card κ := by
    simpa only [Module.finrank_pi] using Module.finrank_eq_card_basis basis
  let e₁ : Row ≃ κ := Fintype.equivOfCardEq hcard
  let incl := f ∘ e₁
  let er := Equiv.ofInjective incl (hf.comp e₁.injective)
  let ec : Fin (Fintype.card Col - Fintype.card Row) ≃ {i : Col // i ∉ Set.range incl} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_congr er])
  let e := (er.sumCongr ec).trans (Equiv.sumCompl (· ∈ Set.range incl))
  refine ⟨e, ?_⟩
  let M := A.submatrix id (fun j ↦ e (.inl j))
  have hM : LinearIndependent E M.col := hind.comp _ e₁.injective
  exact ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hM))).ne_zero

end TuranLower
