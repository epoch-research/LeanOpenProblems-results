import Submission.E571.Interfaces

/-! # Uniform specialization and avoidance on grids

Write a nonzero polynomial in the distinguished coordinates with polynomial coefficients
in the graph parameters. One coefficient can be made nonzero in every sufficiently large
extension. Multiplying by a Vandermonde determinant permits requiring distinct grid entries.
-/

namespace E571.Lower
open MvPolynomial Function Matrix
noncomputable section

private theorem degree_map_le {k K I : Type} [CommRing k] [CommRing K] (f : k →+* K)
    (P : MvPolynomial I k) (i : I) : (map f P).degreeOf i ≤ P.totalDegree := by
  exact (show (map f P).degreeOf i ≤ P.degreeOf i by
    simp only [degreeOf_eq_sup]; exact Finset.sup_mono (support_map_subset f P)).trans
    (degreeOf_le_totalDegree _ _)

private theorem eval_split {k K I J : Type} [Field k] [Field K] [Algebra k K]
    (z : I → K) (θ : J → K) (P : MvPolynomial (I ⊕ J) k) :
    eval z (map (aeval θ).toRingHom (sumRingEquiv k I J P)) = aeval (Sum.elim z θ) P := by
  have he : ((MvPolynomial.eval z).comp (map (aeval θ : MvPolynomial J k →ₐ[k] K).toRingHom)).comp
      (sumRingEquiv k I J).toRingHom = (aeval (Sum.elim z θ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp
    · rintro (i|j) <;> simp
  exact RingHom.congr_fun he P

/-- Choose the parameters first; the large set `S` may then depend on that choice. -/
theorem grid_specialize {k J : Type} [Field k] [Fintype J] {h : ℕ}
    (P : MvPolynomial (Fin h ⊕ J) k) (hP : P ≠ 0) :
    ∃ L N : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K],
      L < Fintype.card K → ∃ θ : J → K, ∀ S : Finset K, N < S.card →
        ∃ z : Fin h → K, (∀ i, z i ∈ S) ∧ Injective z ∧ aeval (Sum.elim z θ) P ≠ 0 := by
  classical
  let Δ : MvPolynomial (Fin h ⊕ J) k := (vandermonde fun i : Fin h => X (Sum.inl i)).det
  have hΔ : Δ ≠ 0 := det_vandermonde_ne_zero_iff.mpr (X_injective.comp Sum.inl_injective)
  let Q := sumRingEquiv k (Fin h) J (P * Δ)
  have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr (mul_ne_zero hP hΔ)
  obtain ⟨m, hm⟩ := support_nonempty.mpr hQ
  let c := coeff m Q
  have hc : c ≠ 0 := mem_support_iff.mp hm
  refine ⟨c.totalDegree, Q.totalDegree, ?_⟩
  intro K _ _ _ hL
  obtain ⟨θ, hθ⟩ : ∃ θ : J → K, aeval θ c ≠ 0 := by
    by_contra! hn
    let f := algebraMap k K
    apply hc ((map_eq_zero_iff (map f) (map_injective f f.injective)).mp ?_)
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ)
    · intro i; simpa using (degree_map_le f c i).trans_lt hL
    · intro x _; simpa only [aeval_def, eval₂_eq_eval_map] using hn x
  let g := (aeval θ : MvPolynomial J k →ₐ[k] K).toRingHom
  have hg : map g Q ≠ 0 := by
    intro he; apply hθ; change g (coeff m Q) = 0; rw [← coeff_map, he, coeff_zero]
  refine ⟨θ, fun S hS => ?_⟩
  obtain ⟨z, hz, hn⟩ : ∃ z : Fin h → K, (∀ i, z i ∈ S) ∧ eval z (map g Q) ≠ 0 := by
    by_contra! hn
    exact hg (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
      (fun i => (degree_map_le g Q i).trans_lt hS) hn)
  change eval z (map (aeval θ).toRingHom (sumRingEquiv k (Fin h) J (P * Δ))) ≠ 0 at hn
  rw [eval_split, map_mul, mul_ne_zero_iff] at hn
  refine ⟨z, hz, det_vandermonde_ne_zero_iff.mp ?_, hn.1⟩
  simpa [Δ, det_vandermonde] using hn.2

end
end E571.Lower
