import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A rational chart in `s` parameters cannot have more than `s` algebraically
independent outputs. Working in the localization at the chart denominator (not
just in the fraction field) allows specialization, even to finite fields. -/

namespace TuranLower
open MvPolynomial Algebra

/-- For more outputs than parameters there is a nonzero polynomial identity
in the outputs, valid in the coordinate ring of the principal open chart. -/
theorem chart_relation {k : Type} [Field k] {σ ι : Type} [Fintype σ] [Fintype ι]
    {g : MvPolynomial σ k} (hg : g ≠ 0) (f : ι → Localization.Away g)
    (hdim : Fintype.card σ < Fintype.card ι) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ aeval f P = 0 := by
  let R := MvPolynomial σ k
  let S := Localization.Away g
  let : IsDomain S := Localization.Away.isDomain hg
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hg))
  let : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S (Submonoid.powers g)
  have ht : trdeg k S = (Fintype.card σ : Cardinal) := by
    rw [← trdeg_add_eq (A := S) k R, trdeg_eq_zero (R := R) (A := S), add_zero]
    simp [R, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype]
  by_contra! h
  have hi : AlgebraicIndependent k f := algebraicIndependent_iff.2 fun P hP ↦ by
    by_contra hn
    exact h P hn hP
  have hle := hi.cardinalMk_le_trdeg
  rw [ht, Cardinal.mk_fintype] at hle
  exact (not_le.mpr hdim) (by exact_mod_cast hle)

/-- One obstruction works for *all* specializations of a chart via algebra
homomorphisms, not just the point over a rational function field. -/
theorem chart_obstruction {k : Type} [Field k] {σ ι : Type} [Fintype σ] [Fintype ι]
    {g : MvPolynomial σ k} (hg : g ≠ 0) (f : ι → Localization.Away g)
    (hdim : Fintype.card σ < Fintype.card ι) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ {E : Type} [CommRing E] [Algebra k E]
      (φ : Localization.Away g →ₐ[k] E), aeval (φ ∘ f) P = 0 := by
  obtain ⟨P, hP, h⟩ := chart_relation hg f hdim
  refine ⟨P, hP, ?_⟩
  intro E _ _ φ
  have hc : aeval (φ ∘ f) = φ.comp (aeval f) := by ext; simp
  simp [hc, h]

end TuranLower
