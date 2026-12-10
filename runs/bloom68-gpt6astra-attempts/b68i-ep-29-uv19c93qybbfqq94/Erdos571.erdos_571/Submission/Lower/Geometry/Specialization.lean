import Submission.Lower.Geometry.BadLocus

/-!
# Specialization to arbitrary fields

The exceptional-polynomial certificate controls geometric fibers, hence also
rational fibers over fields which need not be algebraically closed.  This is the
interface used when passing to finite fields of characteristic two.
-/

noncomputable section

namespace Submission.Lower.Geometry

open MvPolynomial PrimeSpectrum

universe v

variable {k K L V P R X : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L]

/-- An embedding of fields does not change the kernel point of a tuple. -/
@[simp] theorem point_comp_algHom (φ : K →ₐ[k] L) (x : V → K) :
    point (φ ∘ x) = point (k := k) x := by
  ext p
  change aeval (φ ∘ x) p = 0 ↔ aeval x p = 0
  simp only [Function.comp_def]
  rw [← comp_aeval_apply x φ p]
  exact map_eq_zero_iff φ φ.injective

namespace Presentation

/-- Quantifier-free polynomial conditions are invariant under field embeddings. -/
@[simp] theorem realize_comp_algHom (S : Presentation k V) (φ : K →ₐ[k] L) (x : V → K) :
    S.Realize (φ ∘ x) ↔ S.Realize x := by
  simp only [Realize, point_comp_algHom]

@[simp] theorem map_mem_fiber (S : Presentation k (P ⊕ X)) (φ : K →ₐ[k] L)
    (a : P → K) (x : X → K) :
    (φ ∘ x) ∈ S.fiber (φ ∘ a) ↔ x ∈ S.fiber a := by
  have heq : Sum.elim (φ ∘ a) (φ ∘ x) = φ ∘ Sum.elim a x := by
    funext v
    cases v <;> rfl
  simp only [mem_fiber, heq, realize_comp_algHom]

/-- The injection of rational fiber points induced by a field embedding. -/
def fiberEmbedding (S : Presentation k (P ⊕ X)) (φ : K →ₐ[k] L) (a : P → K) :
    S.fiber a ↪ S.fiber (φ ∘ a) where
  toFun x := ⟨φ ∘ x.val, (map_mem_fiber S φ a x.val).mpr x.property⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    funext i
    exact φ.injective (congrFun (congrArg Subtype.val h) i)

/-- Finite cardinal bounds descend along field embeddings. -/
theorem finite_and_ncard_le_of_extension (S : Presentation k (P ⊕ X))
    (φ : K →ₐ[k] L) (a : P → K) {U : ℕ}
    (hfin : (S.fiber (φ ∘ a)).Finite) (hcard : (S.fiber (φ ∘ a)).ncard ≤ U) :
    (S.fiber a).Finite ∧ (S.fiber a).ncard ≤ U := by
  have := hfin.to_subtype
  have : Finite (S.fiber a) := Finite.of_injective (S.fiberEmbedding φ a)
    (S.fiberEmbedding φ a).injective
  refine ⟨Set.toFinite _, ?_⟩
  exact (Nat.card_le_card_of_injective (S.fiberEmbedding φ a)
    (S.fiberEmbedding φ a).injective).trans hcard

section Coefficients

variable [Finite P] [Finite R] [Fintype X]

/-- **Finite-field-ready specialization.** The field `K` need not be
algebraically closed or infinite.  All its rooted fibers are bounded by the
same `finiteBound` whenever the exceptional polynomial is nonzero. -/
theorem Exceptional.fiber
    {S : Presentation k ((P ⊕ R) ⊕ X)} {h : MvPolynomial P k} (hh : S.Exceptional h)
    (c : P → K) (hc : aeval c h ≠ 0) (r : R → K) :
    (S.fiber (Sum.elim c r)).Finite ∧
      (S.fiber (Sum.elim c r)).ncard ≤ S.finiteBound := by
  let φ : K →ₐ[k] AlgebraicClosure K := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  have hc' : aeval (φ ∘ c) h ≠ 0 := by
    simp only [Function.comp_def]
    rw [← comp_aeval_apply c φ h]
    exact (map_ne_zero_iff φ φ.injective).mpr hc
  obtain ⟨hfin, hcard⟩ := hh.geometric_fiber (φ ∘ c) hc' (φ ∘ r)
  have heq : Sum.elim (φ ∘ c) (φ ∘ r) = φ ∘ Sum.elim c r := by
    funext v
    cases v <;> rfl
  rw [heq] at hfin hcard
  exact finite_and_ncard_le_of_extension S φ (Sum.elim c r) hfin hcard

/-- A directly quantified version of the central elimination theorem.  The
polynomial is chosen once, before the specialization field, coefficients, and
roots.  The field in the conclusion may in particular be algebraically closed
(geometric fibers) or finite (rational fibers). -/
theorem exists_nonzero_uniform_bound_of_generic_finite
    (S : Presentation k ((P ⊕ R) ⊕ X)) [IsAlgClosed L]
    (c₀ : P → L) (hc₀ : AlgebraicIndependent k c₀)
    (hfin : ∀ r : R → L, (S.fiber (Sum.elim c₀ r)).Finite) :
    ∃ h : MvPolynomial P k, h ≠ 0 ∧
      ∀ (F : Type v) [Field F] [Algebra k F] (c : P → F), aeval c h ≠ 0 →
        ∀ r : R → F, (S.fiber (Sum.elim c r)).Finite ∧
          (S.fiber (Sum.elim c r)).ncard ≤ S.finiteBound := by
  obtain ⟨h, hh⟩ := S.exists_exceptional_of_generic_finite c₀ hc₀ hfin
  exact ⟨h, hh.1, fun F _ _ c hc r => hh.fiber c hc r⟩

/-- Canonical generic-coefficient interface, with both the universal natural
number and the exceptional coefficient polynomial made explicit. -/
theorem exists_uniform_bound_of_canonical_generic_finite
    (S : Presentation k ((P ⊕ R) ⊕ X))
    (hfin : ∀ r : R → GenericField k P,
      (S.fiber (Sum.elim (genericCoefficients k P) r)).Finite) :
    ∃ U : ℕ, ∃ h : MvPolynomial P k, h ≠ 0 ∧
      (∀ (F : Type v) [Field F] [IsAlgClosed F] [Algebra k F] (a : P ⊕ R → F),
        (S.fiber a).Finite → (S.fiber a).ncard ≤ U) ∧
      (∀ (F : Type v) [Field F] [Algebra k F] (c : P → F), aeval c h ≠ 0 →
        ∀ r : R → F, (S.fiber (Sum.elim c r)).Finite ∧
          (S.fiber (Sum.elim c r)).ncard ≤ U) := by
  obtain ⟨h, hh⟩ := S.exists_exceptional_of_canonical_generic_finite hfin
  exact ⟨S.finiteBound, h, hh.1, fun F _ _ _ a ha => S.ncard_fiber_le a ha,
    fun F _ _ c hc r => hh.fiber c hc r⟩

end Coefficients

end Presentation

end Submission.Lower.Geometry
