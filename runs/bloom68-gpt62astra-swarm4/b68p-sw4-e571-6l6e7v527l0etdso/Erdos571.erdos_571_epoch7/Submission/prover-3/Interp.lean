import FormalConjecturesUtil

/-! # Independence of monomial evaluation rows at finitely many distinct points -/

namespace E571

/-- Exponent vectors with every exponent at most `D`. -/
abbrev Mons (D : ℕ) (V : Type) := V → Fin (D + 1)

/-- The value of the monomial with exponent vector `m` at the point `x`. -/
def mon {L : Type} [Field L] {D : ℕ} {V : Type} [Fintype V]
    (x : V → L) (m : Mons D V) : L := ∏ j, x j ^ (m j : ℕ)

open MvPolynomial

/-- A cardinal polynomial: each other point supplies one affine linear factor. -/
private theorem exists_cardinal_poly {L V E : Type} [Field L] [Fintype E] [DecidableEq E]
    (pts : E → V → L) (inj : Function.Injective pts) (e : E) :
    ∃ p : MvPolynomial V L, p.totalDegree ≤ Fintype.card E ∧
      ∀ i, eval (pts i) p = if i = e then 1 else 0 := by
  classical
  have sep (a : {i : E // i ≠ e}) : ∃ j, pts e j ≠ pts a j := by
    by_contra! h
    exact a.property (inj (funext h)).symm
  choose j hj using sep
  let factor (a : {i : E // i ≠ e}) : MvPolynomial V L :=
    (pts e (j a) - pts a (j a))⁻¹ • (X (j a) - C (pts a (j a)))
  have hdeg (a) : (factor a).totalDegree ≤ 1 :=
    (totalDegree_smul_le _ _).trans ((totalDegree_sub_C_le _ _).trans (totalDegree_X _).le)
  refine ⟨∏ a, factor a, ?_, ?_⟩
  · calc
      _ ≤ ∑ a, (factor a).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _ : {i : E // i ≠ e}, 1 := Finset.sum_le_sum fun a _ => hdeg a
      _ = Fintype.card {i : E // i ≠ e} := by simp
      _ ≤ Fintype.card E := Fintype.card_subtype_le _
  · intro i
    rw [map_prod]
    by_cases hi : i = e
    · subst i
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro a _
      simp [factor, sub_ne_zero.mpr (hj a)]
    · rw [if_neg hi]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : {a : E // a ≠ e})) (by simp [factor])

/-- A relation vanishing on the bounded monomials vanishes on every polynomial
of total degree at most `D`, by expanding its evaluation over its support. -/
private theorem sum_eval_eq_zero {L V E : Type} [Field L] [Fintype V] [Fintype E] {D : ℕ}
    (pts : E → V → L) (c : E → L)
    (hc : ∀ m : Mons D V, ∑ i, c i * mon (pts i) m = 0)
    (p : MvPolynomial V L) (hp : p.totalDegree ≤ D) :
    ∑ i, c i * eval (pts i) p = 0 := by
  classical
  simp only [eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  let m : Mons D V := fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j hd).trans ((p.degreeOf_le_totalDegree j).trans hp))⟩
  calc
    ∑ i, c i * (p.coeff d * ∏ j, pts i j ^ d j) = p.coeff d * ∑ i, c i * mon (pts i) m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := by rw [hc, mul_zero]

/-- Distinct points give linearly independent rows of the bounded monomial evaluation matrix. -/
theorem eval_rows_indep {L : Type} [Field L] {V E : Type} [Fintype V] [Fintype E] {D : ℕ}
    (hD : Fintype.card E ≤ D) (pts : E → V → L) (inj : Function.Injective pts) :
    LinearIndependent L (fun e (m : Mons D V) => mon (pts e) m) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc e
  have hm (m : Mons D V) : ∑ i, c i * mon (pts i) m = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc m
  obtain ⟨p, hd, heval⟩ := exists_cardinal_poly pts inj e
  simpa [heval, mul_ite] using sum_eval_eq_zero pts c hm p (hd.trans hD)

end E571
