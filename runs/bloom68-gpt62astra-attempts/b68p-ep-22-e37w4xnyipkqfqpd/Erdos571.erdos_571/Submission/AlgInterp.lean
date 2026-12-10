import Submission.AlgGraph

/-! Interpolation at distinct query points.  The rows of the box-monomial
matrix are independent over the field containing the query coordinates. -/
namespace E571.Alg
open Function MvPolynomial

private theorem annihilate_poly {E Z K : Type*} [Fintype E] [Fintype Z] [Field K]
    {d : ℕ} (x : E → Z → K) (c : E → K)
    (hc : ∀ j : Z → Fin d, ∑ e, c e * mon (x e) j = 0)
    (p : MvPolynomial Z K) (hp : p.totalDegree < d) :
    ∑ e, c e * eval (x e) p = 0 := by
  classical
  simp_rw [eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  let j : Z → Fin d := fun z => ⟨m z,
    (le_degreeOf_of_mem_support z hm).trans_lt ((degreeOf_le_totalDegree p z).trans_lt hp)⟩
  simpa [mon, j, Finset.mul_sum, mul_left_comm] using congrArg (p.coeff m * ·) (hc j)

/-- An individual-degree box separates all rows at fewer than `d` distinct points. -/
theorem rows_independent {E Z K : Type*} [Fintype E] [Fintype Z] [Field K]
    {d : ℕ} (hd : Fintype.card E < d) (x : E → Z → K) (hx : Injective x) :
    LinearIndependent K (fun e => (mon (x e) : (Z → Fin d) → K)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc e₀
  have hm (j : Z → Fin d) : ∑ e, c e * mon (x e) j = 0 := by
    simpa [Finset.sum_apply] using congrFun hc j
  let T := {e : E // e ≠ e₀}
  have hsep (f : T) : ∃ z, x e₀ z ≠ x f z := by
    by_contra! h
    exact f.2 (hx (funext h)).symm
  choose k hk using hsep
  let p : MvPolynomial Z K := ∏ f : T, (X (k f) - C (x f (k f)))
  have hp : p.totalDegree < d := by
    refine (totalDegree_finsetProd _ _).trans_lt ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => 1) fun f _ => ?_) ?_
    · exact (totalDegree_sub_C_le _ _).trans (by simp)
    · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      exact (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun e => e ≠ e₀))).trans_lt hd
  have hh := annihilate_poly x c hm p hp
  rw [Finset.sum_eq_single e₀] at hh
  · refine (mul_eq_zero.mp hh).resolve_right ?_
    simpa [p, Finset.prod_ne_zero_iff, sub_ne_zero] using hk
  · intro e _ he
    have hev : eval (x e) p = 0 := by
      simp only [p, map_prod, map_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨e,he⟩ : T)) (sub_self _)
    simp [hev]
  · simp
end E571.Alg
