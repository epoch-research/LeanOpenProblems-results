import Submission.Lower.Defs

/-! # Specializing coefficient variables while retaining a grid obstruction -/

namespace Erdos571.Alg

open MvPolynomial

private theorem exists_grid_eval_ne_zero {F σ : Type} [Field F] [Finite σ]
    {p : MvPolynomial σ F} (hp : p ≠ 0) {A : Finset F} (hA : p.totalDegree < A.card) :
    ∃ x : σ → F, (∀ i, x i ∈ A) ∧ eval x p ≠ 0 := by
  classical
  by_contra! h
  exact hp (eq_zero_of_eval_zero_at_prod_finset p (fun _ ↦ A)
    (fun i ↦ (degreeOf_le_totalDegree p i).trans_lt hA) h)

/-- Substitution by constants or linear polynomials cannot raise total degree. -/
private theorem totalDegree_linear_subst_le {R σ τ : Type} [CommSemiring R]
    (p : MvPolynomial σ R) (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂ C g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, eval₂_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

/-- Over a sufficiently large finite extension we can fix the `I` variables so that
vanishing on all injective marker tuples in any grid bounds the size of that grid. -/
theorem grid_specialize {k I : Type} [Field k] [Fintype I] {s : ℕ}
    (P : MvPolynomial (I ⊕ Fin s) k) (hP : P ≠ 0) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], D < Fintype.card K →
      ∃ c : I → K, ∀ (A : Finset K),
        (∀ z : Fin s → K, (∀ i, z i ∈ A) → Function.Injective z →
          MvPolynomial.eval₂ (algebraMap k K) (Sum.elim c z) P = 0) → A.card ≤ D := by
  classical
  let V : MvPolynomial (I ⊕ Fin s) k :=
    (Matrix.vandermonde (fun i : Fin s ↦ X (Sum.inr i))).det
  have hV : V ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (X_injective.comp Sum.inr_injective)
  let Q := P * V
  have hQ : Q ≠ 0 := mul_ne_zero hP hV
  refine ⟨Q.totalDegree, ?_⟩
  intro K _ _ _ hK
  -- A nonzero point on the full grid supplies the fixed coefficient values.
  let S := MvPolynomial.map (algebraMap k K) Q
  have hS : S ≠ 0 := by
    simpa only [map_zero] using (map_injective (algebraMap k K) (algebraMap k K).injective).ne hQ
  have hdegS : S.totalDegree ≤ Q.totalDegree := Finset.sup_mono (support_map_subset _ _)
  obtain ⟨x, _, hx⟩ := exists_grid_eval_ne_zero hS (A := Finset.univ)
    (by simpa only [Finset.card_univ] using hdegS.trans_lt hK)
  let c := x ∘ Sum.inl
  let g : I ⊕ Fin s → MvPolynomial (Fin s) K := Sum.elim (C ∘ c) X
  let q := eval₂ C g S
  have heval (z : Fin s → K) : eval z q = eval (Sum.elim c z) S := by
    simp only [q, ← eval_assoc]
    apply congrArg (fun w ↦ eval w S)
    funext i
    cases i <;> simp [g]
  have hq : q ≠ 0 := by
    intro h
    apply hx
    simpa only [h, map_zero, c, Sum.elim_comp_inl_inr] using (heval (x ∘ Sum.inr)).symm
  have hdegq : q.totalDegree ≤ S.totalDegree := by
    apply totalDegree_linear_subst_le
    rintro (i | j) <;> simp [g]
  -- A second nonzero evaluation, now on the marker grid, has distinct markers.
  refine ⟨c, fun A hA ↦ le_of_not_gt fun hbig ↦ ?_⟩
  obtain ⟨z, hz, hn⟩ := exists_grid_eval_ne_zero hq ((hdegq.trans hdegS).trans_lt hbig)
  have hprod : eval₂ (algebraMap k K) (Sum.elim c z) P * (Matrix.vandermonde z).det ≠ 0 := by
    simpa only [heval, S, ← eval₂_eq_eval_map, Q, V, eval₂_mul, Matrix.det_vandermonde,
      eval₂_prod, eval₂_sub, eval₂_X, Sum.elim_inr] using hn
  exact (left_ne_zero_of_mul hprod) (hA z hz (Matrix.det_vandermonde_ne_zero_iff.mp
    (right_ne_zero_of_mul hprod)))

end Erdos571.Alg
