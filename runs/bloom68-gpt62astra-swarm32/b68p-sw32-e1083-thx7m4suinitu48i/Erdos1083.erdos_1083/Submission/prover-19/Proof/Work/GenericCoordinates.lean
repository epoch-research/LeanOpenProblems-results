import FormalConjecturesUtil

/-!
# Real coordinates generic over prescribed coefficient data

`exists_algebraicIndependent` chooses even a countably indexed family in `ℝ` over a
countable subfield. `exists_generic_with_coefficients` first adjoins the coefficients
of all the tests, so the same point detects *every* nonzero polynomial over the
resulting field, not just the tests in the list. Neither index type need be nonempty.
-/

namespace Erdos1083.GenericCoordinates

open MvPolynomial Set

private theorem countable_adjoin (k : Subfield ℝ) [Countable k] {s : Set ℝ}
    (hs : s.Countable) : Countable (IntermediateField.adjoin k s) :=
  Cardinal.mk_le_aleph0_iff.mp <| (IntermediateField.cardinalMk_adjoin_le k s).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 hs.le_aleph0) le_rfl)

/-- A countable family of real coordinates can be chosen algebraically independent over
any prescribed countable subfield. In particular this works for `Fin 0`. -/
theorem exists_algebraicIndependent (k : Subfield ℝ) [Countable k] (σ : Type*) [Countable σ] :
    ∃ a : σ → ℝ, AlgebraicIndependent k a := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k ℝ
  -- A finite basis would make `ℝ` algebraic over a countable field, hence countable.
  have : Infinite b := by
    refine ⟨fun _ ↦ ?_⟩
    let F := IntermediateField.adjoin k (range ((↑) : b → ℝ))
    have : Countable F := countable_adjoin k (countable_range _)
    have : Algebra.IsAlgebraic F ℝ := hb.isAlgebraic_field
    exact Cardinal.aleph0_lt_mk.not_ge <| (Algebra.IsAlgebraic.cardinalMk_le_max F ℝ).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl)
  obtain ⟨e⟩ := nonempty_embedding_nat σ
  let f := e.trans (Infinite.natEmbedding b)
  exact ⟨_, hb.1.comp f f.injective⟩

variable {σ ι : Type*}

/-- The prescribed data field enlarged by the (finitely many per test) coefficients. -/
noncomputable def coefficientField (k : Subfield ℝ) (P : ι → MvPolynomial σ ℝ) : Subfield ℝ :=
  (IntermediateField.adjoin k (⋃ i, ((P i).coeffs : Set ℝ))).toSubfield

/-- The coefficient enlargement retains the initially prescribed field. -/
theorem le_coefficientField (k : Subfield ℝ) (P : ι → MvPolynomial σ ℝ) :
    k ≤ coefficientField k P :=
  IntermediateField.adjoin_contains_field_as_subfield _ k

/-- Every monomial coefficient, including zero off the support, lies in the enlargement. -/
theorem coeff_mem_coefficientField (k : Subfield ℝ) (P : ι → MvPolynomial σ ℝ)
    (i : ι) (m : σ →₀ ℕ) : (P i).coeff m ∈ coefficientField k P := by
  by_cases h : (P i).coeff m = 0
  · rw [h]; exact (coefficientField k P).zero_mem
  · exact IntermediateField.subset_adjoin k _ (mem_iUnion.mpr ⟨i, coeff_mem_coeffs m h⟩)

/-- A countable test family over a countable data field requires only a countable enlargement. -/
instance instCountableCoefficientField (k : Subfield ℝ) [Countable k] [Countable ι]
    (P : ι → MvPolynomial σ ℝ) : Countable (coefficientField k P) :=
  countable_adjoin k (countable_iUnion fun i ↦ (P i).coeffs.finite_toSet.countable)

/-- Descend a real polynomial to the data field, without choosing an enumeration of monomials. -/
theorem exists_map_of_coeff_mem {k : Subfield ℝ} {p : MvPolynomial σ ℝ}
    (hc : ∀ m, p.coeff m ∈ k) : ∃ q : MvPolynomial σ k, q.map k.subtype = p := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc'
  obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp hc'
  exact ⟨⟨_, hc m⟩, rfl⟩

/-- A generic point detects the zero polynomial even when it is presented over `ℝ`,
provided its coefficients belong to the field of independence. -/
theorem eval_eq_zero_iff_of_coeff_mem {k : Subfield ℝ} {a : σ → ℝ}
    (ha : AlgebraicIndependent k a) {p : MvPolynomial σ ℝ} (hc : ∀ m, p.coeff m ∈ k) :
    eval a p = 0 ↔ p = 0 := by
  obtain ⟨q, rfl⟩ := exists_map_of_coeff_mem hc
  constructor
  · intro h
    rw [eval_map] at h
    rw [ha.eq_zero_of_aeval_eq_zero q h, map_zero]
  · intro h; rw [h, map_zero]

/-- No further tests need be enumerated: every nonzero polynomial over the chosen field
has nonzero value at the independent coordinates. -/
theorem aeval_ne_zero_iff {k : Subfield ℝ} {a : σ → ℝ} (ha : AlgebraicIndependent k a)
    {p : MvPolynomial σ k} : aeval a p ≠ 0 ↔ p ≠ 0 :=
  map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp ha)

/-- Embedding the ambient reals in a further algebra preserves injectivity of evaluation
on polynomials over `k`. There is no claim of independence over new coefficients. -/
theorem aeval_injective_in_extension {k : Subfield ℝ} {a : σ → ℝ} (ha : AlgebraicIndependent k a)
    {L : Type*} [CommRing L] [Nontrivial L] [Algebra k L] (f : ℝ →ₐ[k] L) :
    Function.Injective (aeval (f ∘ a) : MvPolynomial σ k →ₐ[k] L) :=
  algebraicIndependent_iff_injective_aeval.mp (ha.map' f.injective)

/-- A nonzero value of a `k`-polynomial at any extension-valued witness certifies
nonvanishing at a real point generic over `k`; the witness need not be real. -/
theorem aeval_ne_zero_of_extension_witness {k : Subfield ℝ} {a : σ → ℝ}
    (ha : AlgebraicIndependent k a) {L : Type*} [CommSemiring L] [Algebra k L]
    {b : σ → L} {p : MvPolynomial σ k} (hb : aeval b p ≠ 0) : aeval a p ≠ 0 := by
  exact (aeval_ne_zero_iff ha).mpr fun h ↦ hb (by rw [h, map_zero])

/-- Choose one point over the explicit countable enlargement `coefficientField k P`.
All tests have their zero/nonzero status preserved. Zero tests and empty lists are allowed. -/
theorem exists_generic_with_coefficients [Countable σ] [Countable ι] (k : Subfield ℝ) [Countable k]
    (P : ι → MvPolynomial σ ℝ) :
    ∃ a : σ → ℝ, AlgebraicIndependent (coefficientField k P) a ∧ AlgebraicIndependent k a ∧
      ∀ i, eval a (P i) = 0 ↔ P i = 0 := by
  obtain ⟨a, ha⟩ := exists_algebraicIndependent (coefficientField k P) σ
  let j := Subfield.inclusion (le_coefficientField k P)
  exact ⟨a, ha, ha.of_ringHom_of_comp_eq j (RingHom.id ℝ) j.injective rfl,
    fun i ↦ eval_eq_zero_iff_of_coeff_mem ha (coeff_mem_coefficientField k P i)⟩

/-- Simultaneous avoidance over an initial countable data field. -/
theorem exists_generic_avoiding [Countable σ] [Countable ι] (k : Subfield ℝ) [Countable k]
    (P : ι → MvPolynomial σ ℝ) (hP : ∀ i, P i ≠ 0) :
    ∃ a : σ → ℝ, AlgebraicIndependent k a ∧ ∀ i, eval a (P i) ≠ 0 := by
  obtain ⟨a, _, ha, h⟩ := exists_generic_with_coefficients k P
  exact ⟨a, ha, fun i ↦ (h i).not.mpr (hP i)⟩

/-- Set-indexed avoidance, returning the countable coefficient field and the point together. -/
theorem exists_generic_avoiding_set [Countable σ] (k : Subfield ℝ) [Countable k]
    (S : Set (MvPolynomial σ ℝ)) (hS : S.Countable) (h0 : 0 ∉ S) :
    ∃ k' : Subfield ℝ, k ≤ k' ∧ Countable k' ∧ (∀ p ∈ S, ∀ m, p.coeff m ∈ k') ∧
      ∃ a : σ → ℝ, AlgebraicIndependent k' a ∧ AlgebraicIndependent k a ∧
        ∀ p ∈ S, eval a p ≠ 0 := by
  have : Countable S := hS.to_subtype
  let P : S → MvPolynomial σ ℝ := Subtype.val
  obtain ⟨a, ha', ha, h⟩ := exists_generic_with_coefficients k P
  refine ⟨coefficientField k P, le_coefficientField k P, inferInstance,
    fun p hp ↦ coeff_mem_coefficientField k P ⟨p, hp⟩, a, ha', ha, fun p hp ↦ ?_⟩
  exact (h ⟨p, hp⟩).not.mpr fun heq ↦ h0 (heq ▸ hp)

end Erdos1083.GenericCoordinates
