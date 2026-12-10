import Mathlib

namespace Erdos571.Lower

open MvPolynomial

noncomputable section

private def swappedPoly {W J : Type*} (Q : MvPolynomial (W ⊕ J) (ZMod 2)) :
    MvPolynomial J (MvPolynomial W (ZMod 2)) :=
  sumAlgEquiv (ZMod 2) J W (rename (Equiv.sumComm W J) Q)

private theorem eval_swappedPoly {W J K : Type*} [Field K] [Algebra (ZMod 2) K]
    (P : MvPolynomial (W ⊕ J) (ZMod 2)) (p : W → K) (y : J → K) :
    eval y (MvPolynomial.map (aeval p).toRingHom (swappedPoly P)) =
      aeval (Sum.elim p y) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [swappedPoly]
  | add P Q iP iQ => simpa [swappedPoly] using congrArg₂ (· + ·) iP iQ
  | mul_X P i iP =>
    cases i with
    | inl w => simpa [swappedPoly] using congrArg (· * p w) iP
    | inr j => simpa [swappedPoly] using congrArg (· * y j) iP

open scoped Classical in
private def distinctPoly (W J : Type*) [Fintype J] :
    MvPolynomial (W ⊕ J) (ZMod 2) :=
  ∏ i : J, ∏ j : J, if i = j then 1 else X (Sum.inr i) - X (Sum.inr j)

private theorem distinctPoly_ne_zero (W J : Type*) [Fintype J] : distinctPoly W J ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.mpr fun eq => h (Sum.inr.inj (MvPolynomial.X_injective eq))

private theorem injective_of_eval_distinctPoly_ne_zero {W J K : Type*} [Fintype J] [Field K]
    [Algebra (ZMod 2) K] (p : W → K) (y : J → K)
    (h : aeval (Sum.elim p y) (distinctPoly W J) ≠ 0) : Function.Injective y := by
  classical
  intro i j h'
  by_contra hij
  apply h
  simp only [distinctPoly, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hij, h']

/-- A nonzero relation in parameters and samples does not vanish on all *distinct* samples
from a large set, outside a single polynomial condition on the parameters. -/
theorem exists_grid_condition {W J : Type*} [Fintype J]
    (Q : MvPolynomial (W ⊕ J) (ZMod 2)) (hne : Q ≠ 0) :
    ∃ (B : MvPolynomial W (ZMod 2)) (d : ℕ), B ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (p : W → K), aeval p B ≠ 0 →
        ∀ S : Finset K, d < S.card → ∃ y : J → K,
          (∀ j, y j ∈ S) ∧ Function.Injective y ∧ aeval (Sum.elim p y) Q ≠ 0 := by
  classical
  let Q' := Q * distinctPoly W J
  have hQ' : Q' ≠ 0 := mul_ne_zero hne (distinctPoly_ne_zero W J)
  let T := swappedPoly Q'
  have hT : T ≠ 0 := by
    intro h
    apply hQ'
    apply MvPolynomial.rename_injective (Equiv.sumComm W J) (Equiv.sumComm W J).injective
    apply (sumAlgEquiv (ZMod 2) J W).injective
    simpa [T, swappedPoly] using h
  obtain ⟨v, hv⟩ := support_nonempty.mpr hT
  refine ⟨T.coeff v, T.totalDegree, mem_support_iff.mp hv, ?_⟩
  intro K _ _ p hp S hS
  let U : MvPolynomial J K := MvPolynomial.map (aeval p).toRingHom T
  have hU : U ≠ 0 := by
    intro h
    have := congrArg (coeff v) h
    exact hp (by simpa [U, MvPolynomial.coeff_map] using this)
  have hex : ∃ y : J → K, (∀ j, y j ∈ S) ∧ eval y U ≠ 0 := by
    by_contra! h
    apply hU
    apply eq_zero_of_eval_zero_at_prod_finset U (fun _ : J => S) ?_ h
    exact fun j => (degreeOf_le_totalDegree U j).trans_lt <|
      (Finset.sup_mono (MvPolynomial.support_map_subset (aeval p).toRingHom T)).trans_lt hS
  obtain ⟨y, hy, hy'⟩ := hex
  change eval y (MvPolynomial.map (aeval p).toRingHom (swappedPoly Q')) ≠ 0 at hy'
  rw [eval_swappedPoly] at hy'
  change aeval (Sum.elim p y) (Q * _) ≠ 0 at hy'
  rw [map_mul, mul_ne_zero_iff] at hy'
  exact ⟨y, hy, injective_of_eval_distinctPoly_ne_zero p y hy'.2, hy'.1⟩

end

end Erdos571.Lower
