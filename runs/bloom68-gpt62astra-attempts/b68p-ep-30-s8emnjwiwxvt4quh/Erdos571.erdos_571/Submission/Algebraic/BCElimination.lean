import Mathlib

/-! # Elimination from an integer polynomial chart of small dimension

No fraction fields, Gröbner bases, compactness or Bézout bound are used. The
extra parameter for an inverse minor can be included in the chart dimension.
The resulting identities survive base change, even to positive characteristic.
-/

namespace BC
open MvPolynomial Finset

/-- A polynomial chart with more outputs than inputs satisfies a nontrivial
integral polynomial identity. Index types need not be literally `Fin n`. -/
theorem chart_relation {I O : Type} [Fintype I] [Fintype O]
    (h : Fintype.card I < Fintype.card O) (f : O → MvPolynomial I ℤ) :
    ∃ P : MvPolynomial O ℤ, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  have hdep : ¬ AlgebraicIndependent ℤ f := by
    intro hind
    have hs := hind.cardinalMk_le_trdeg
    simp [Cardinal.mk_fintype] at hs
    omega
  contrapose! hdep
  exact algebraicIndependent_iff.mpr fun p hp ↦ by
    by_contra hn
    exact hdep p hn hp

/-- One obstruction for a finite union of polynomial charts; the charts may
have different parameter types and the identity is over `ℤ`. -/
theorem charts_relation {O J : Type} [Fintype O] [Fintype J]
    {I : J → Type} [∀ j, Fintype (I j)] (f : ∀ j, O → MvPolynomial (I j) ℤ)
    (h : ∀ j, Fintype.card (I j) < Fintype.card O) :
    ∃ P : MvPolynomial O ℤ, P ≠ 0 ∧ ∀ j, aeval (f j) P = 0 := by
  classical
  choose P hP hzero using fun j ↦ chart_relation (h j) (f j)
  refine ⟨∏ j, P j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hP j), ?_⟩
  intro j
  rw [map_prod]
  exact Finset.prod_eq_zero (mem_univ j) (hzero j)

/-- Polynomial chart identities remain true at *all* chart points over any
commutative ring, not just a generic configuration. -/
theorem chart_specialize {I O K : Type*} [CommRing K]
    {f : O → MvPolynomial I ℤ} {P : MvPolynomial O ℤ} (h : aeval f P = 0)
    (x : I → K) : aeval (fun j ↦ (aeval x : MvPolynomial I ℤ →ₐ[ℤ] K) (f j)) P = 0 := by
  rw [← comp_aeval_apply, h, map_zero]

/-- A nonzero integer polynomial has one *integer* nonzero evaluation. -/
theorem exists_integer_point {O : Type*} {P : MvPolynomial O ℤ} (h : P ≠ 0) :
    ∃ x : O → ℤ, eval x P ≠ 0 := by
  by_contra! hn
  exact h (MvPolynomial.funext fun x ↦ by simp [hn])

/-- No exceptional large characteristic for a fixed nonzero integer. -/
theorem intCast_ne_zero_large {k : ℤ} (hk : k ≠ 0) {n : ℕ} (hn : k.natAbs < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have H := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h) hk
  simpa using not_le_of_gt hn H

end BC
