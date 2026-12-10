import Submission.Incidence

/-! Descend the polynomial family to its finite coefficient field and extend it again
inside `Over2`, with control of the cardinalities. -/
namespace TurEx.FiniteHost
noncomputable section

/-- For a fixed polynomial family, fields of every size `Q^m` (`m > 0`) embed in
`Over2` so that the family is defined over the image. -/
theorem field_models {b a : ℕ} (f : Polys Over2 b a) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ m : ℕ, 0 < m →
      ∃ (L : Type) (_ : Field L) (_ : Fintype L) (j : L →+* Over2) (g : Polys L b a),
        Fintype.card L = Q ^ m ∧ ∀ i, MvPolynomial.map j (g i) = f i := by
  classical
  let S := Finset.univ.biUnion fun i ↦ (f i).coeffs
  let K := IntermediateField.adjoin (ZMod 2) (S : Set Over2)
  have : FiniteDimensional (ZMod 2) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have coeff (i : Fin a) : f i ∈ Set.range (MvPolynomial.map (algebraMap K Over2)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    have hS : x ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact ⟨⟨x, IntermediateField.subset_adjoin _ _ hS⟩, rfl⟩
  choose g hg using coeff
  refine ⟨Nat.card K, Finite.one_lt_card, fun m hm ↦ ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  let L := FiniteField.Extension K 2 m
  let : Fintype L := Fintype.ofFinite _
  let j : L →ₐ[K] Over2 := IsAlgClosed.lift
  refine ⟨L, inferInstance, inferInstance, j.toRingHom,
    fun i ↦ MvPolynomial.map (algebraMap K L) (g i), ?_, fun i ↦ ?_⟩
  · exact Fintype.card_eq_nat_card.trans (FiniteField.natCard_extension K 2 m)
  · rw [MvPolynomial.map_map]
    have hj : j.toRingHom.comp (algebraMap K L) = algebraMap K Over2 :=
      RingHom.ext j.commutes
    exact hj ▸ hg i

end
end TurEx.FiniteHost
