import Mathlib

/-!
Elementary polynomial-parameter lemmas for constructing sparse graphs.  We use
polynomial relations and the grid bound, not estimates for points on varieties.
-/

open MvPolynomial
open scoped BigOperators

namespace Erdos571.Lower

/-- A polynomial map from `I` parameters to more than `#I` coordinates has image
inside a hypersurface. -/
theorem polynomial_relation {F I J : Type} [Field F] [Fintype I] [Fintype J]
    (h : Fintype.card I < Fintype.card J) (v : J → MvPolynomial I F) :
    ∃ P : MvPolynomial J F, P ≠ 0 ∧ aeval v P = 0 := by
  have hc : ¬ AlgebraicIndependent F v := by
    intro hv
    have ht := hv.cardinalMk_le_trdeg
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
      Cardinal.mk_fintype, Nat.cast_le] at ht
    omega
  rw [algebraicIndependent_iff] at hc
  push Not at hc
  obtain ⟨P, he, hn⟩ := hc
  exact ⟨P, hn, he⟩

/-- The polynomial grid bound, using a total-degree bound for convenience. -/
theorem grid_hit {F I : Type} [Field F] [Finite I] (P : MvPolynomial I F) (hP : P ≠ 0)
    (S : I → Finset F) (hS : ∀ i, P.totalDegree < (S i).card) :
    ∃ x : I → F, (∀ i, x i ∈ S i) ∧ eval x P ≠ 0 := by
  classical
  by_contra! h
  exact hP (eq_zero_of_eval_zero_at_prod_finset P S
    (fun i ↦ (degreeOf_le_totalDegree ..).trans_lt (hS i)) h)

lemma map_degree_le {R S I : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial I R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

/-- Passing to a larger field, a nonzero polynomial has a nonzero value once the
field is larger than its total degree. -/
theorem aeval_hit {F K I : Type} [Field F] [Field K] [Fintype K] [Algebra F K] [Finite I]
    (P : MvPolynomial I F) (hP : P ≠ 0) (hK : P.totalDegree < Fintype.card K) :
    ∃ x : I → K, aeval x P ≠ 0 := by
  have hm : map (algebraMap F K) P ≠ 0 := by
    exact fun he => hP ((map_injective _ (algebraMap F K).injective) (he.trans (map_zero _).symm))
  obtain ⟨x, _, hx⟩ := grid_hit (map (algebraMap F K) P) hm (fun _ ↦ Finset.univ) (fun _ ↦ by
    simpa using (map_degree_le _ P).trans_lt hK)
  exact ⟨x, by simpa only [aeval_def, eval₂_eq_eval_map] using hx⟩

private theorem eval_field_split {F K I J : Type} [Field F] [Field K] [Algebra F K]
    (x : I → K) (c : J → K) (P : MvPolynomial (I ⊕ J) F) :
    eval x (map (aeval c : MvPolynomial J F →ₐ[F] K).toRingHom (sumRingEquiv F I J P)) =
      aeval (Sum.elim x c) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [sumRingEquiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hi => simp only [map_mul, hi]; congr 1; cases i <;> simp

/-- Avoid one hypersurface identically in the remaining variables.  Both the
required field size and the required size of the residual grid are uniform in
the extension field. -/
theorem specialize_grid {F I J : Type} [Field F] [Finite I] [Finite J]
    (P : MvPolynomial (I ⊕ J) F) (hP : P ≠ 0) :
    ∃ n d : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra F K], n < Fintype.card K →
      ∃ c : J → K, ∀ (S : I → Finset K), (∀ i, d < (S i).card) →
        ∃ x : I → K, (∀ i, x i ∈ S i) ∧ aeval (Sum.elim x c) P ≠ 0 := by
  classical
  let Q := sumRingEquiv F I J P
  have hn : Q ≠ 0 := (map_ne_zero_iff (sumRingEquiv F I J) (sumRingEquiv F I J).injective).mpr hP
  obtain ⟨u, hu⟩ : ∃ u, coeff u Q ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.ext _ _ fun u => (h u).trans (coeff_zero u).symm)
  refine ⟨(coeff u Q).totalDegree, Q.totalDegree, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hc⟩ := aeval_hit (coeff u Q) hu hK
  let e := (aeval c : MvPolynomial J F →ₐ[F] K).toRingHom
  have hm : map e Q ≠ 0 := fun h ↦ hc <| by simpa [e, coeff_map] using congrArg (coeff u) h
  refine ⟨c, fun S hS ↦ ?_⟩
  obtain ⟨x, hx, hv⟩ := grid_hit (map e Q) hm S
    (fun i ↦ (map_degree_le e Q).trans_lt (hS i))
  exact ⟨x, hx, by simpa only [e, Q, eval_field_split] using hv⟩

end Erdos571.Lower
