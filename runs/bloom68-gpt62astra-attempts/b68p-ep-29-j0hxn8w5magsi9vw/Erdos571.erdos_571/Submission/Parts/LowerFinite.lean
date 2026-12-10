import Mathlib

/-! Finite subfields containing all coefficients of a tuple of polynomials. -/

noncomputable section
namespace ET.LowerBound

abbrev Ground := AlgebraicClosure (ZMod 2)

/-- Every finite set of constants in the algebraic closure lies in fields of
 orders `Q^m` for **every** positive `m`, with `Q` independent of `m`. -/
theorem cofinal_subfields (C : Finset Ground) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ m : ℕ, 0 < m → ∃ S : Subfield Ground,
      Finite S ∧ Nat.card S = Q ^ m ∧ ∀ x ∈ C, x ∈ S := by
  classical
  let k := IntermediateField.adjoin (ZMod 2) (C : Set Ground)
  let : FiniteDimensional (ZMod 2) k := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : Finite k := Module.finite_of_finite (ZMod 2)
  refine ⟨Nat.card k, Finite.one_lt_card, fun m hm => ?_⟩
  let : NeZero m := ⟨hm.ne'⟩
  let E := FiniteField.Extension k 2 m
  let i : E →ₐ[k] Ground := IsAlgClosed.lift
  refine ⟨i.fieldRange.toSubfield, Finite.of_equiv E i.equivFieldRange.toEquiv, ?_, ?_⟩
  · exact (Nat.card_congr i.equivFieldRange.toEquiv.symm).trans (FiniteField.natCard_extension k 2 m)
  · intro x hx
    exact i.fieldRange.algebraMap_mem (⟨x, IntermediateField.subset_adjoin (ZMod 2) _ hx⟩ : k)

/-- Coefficient form of `cofinal_subfields`, for restricting `MvPolynomial.eval`. -/
theorem polynomial_subfields {A D : Type} [Fintype A] (f : A → MvPolynomial D Ground) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ m : ℕ, 0 < m → ∃ S : Subfield Ground,
      Finite S ∧ Nat.card S = Q ^ m ∧ ∀ a i, i ∈ (f a).support → (f a).coeff i ∈ S := by
  classical
  let C := Finset.univ.biUnion (fun a => (f a).support.image (fun i => (f a).coeff i))
  obtain ⟨Q,hQ,h⟩ := cofinal_subfields C
  refine ⟨Q,hQ,fun m hm => ?_⟩
  obtain ⟨S,hS,hc,hmem⟩ := h m hm
  exact ⟨S,hS,hc,fun a i hi => hmem _ (Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hi⟩)⟩

end ET.LowerBound
