import Submission.FlowDefs

/-! A unimodular square completion gives the entire integer kernel of the
actual signed maximal-minor vector, by Cramer's rule. -/
namespace ErdosFlow

open Matrix

/-- Prepend one column to a rectangular matrix. -/
def primitiveCompletion {n : ℕ} (w : Fin (n + 1) → ℤ)
    (P : Matrix (Fin (n + 1)) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i => Fin.cons (w i) (P i)

@[simp] theorem primitiveCompletion_zero {n : ℕ} (w : Fin (n + 1) → ℤ)
    (P : Matrix (Fin (n + 1)) (Fin n) ℤ) (i : Fin (n + 1)) :
    primitiveCompletion w P i 0 = w i := rfl

@[simp] theorem primitiveCompletion_succ {n : ℕ} (w : Fin (n + 1) → ℤ)
    (P : Matrix (Fin (n + 1)) (Fin n) ℤ) (i : Fin (n + 1)) (j : Fin n) :
    primitiveCompletion w P i j.succ = P i j := rfl

/-- Laplace expansion of a completion is pairing with the actual normal. -/
theorem det_primitiveCompletion {n : ℕ} (w : Fin (n + 1) → ℤ)
    (P : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    (primitiveCompletion w P).det = ∑ i, normal P i * w i := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hsub : (primitiveCompletion w P).submatrix i.succAbove Fin.succ =
      P.submatrix i.succAbove id := rfl
  rw [hsub, primitiveCompletion_zero, normal]
  ring

/-- If a rectangular integer matrix has a unimodular square completion,
its columns generate the full integer kernel of its signed minors. -/
theorem kernel_eq_range_of_unimodular_completion {n : ℕ}
    (P : Matrix (Fin (n + 1)) (Fin n) ℤ) (w : Fin (n + 1) → ℤ)
    (hunit : IsUnit (primitiveCompletion w P).det)
    (v : Fin (n + 1) → ℤ) (hv : (∑ i, normal P i * v i) = 0) :
    ∃ z : Fin n → ℤ, P.mulVec z = v := by
  let A := primitiveCompletion w P
  let x := A⁻¹.mulVec v
  have hx : A.mulVec x = v := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hcramer : Matrix.cramer A v 0 = 0 := by
    rw [Matrix.cramer_apply]
    have hupdate : A.updateCol 0 v = primitiveCompletion v P := by
      ext i j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [A]
    rw [hupdate, det_primitiveCompletion, hv]
  have hzero : x 0 = 0 := by
    have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A v hunit) 0
    change A.det * x 0 = Matrix.cramer A v 0 at h
    rw [hcramer] at h
    exact (mul_eq_zero.mp h).resolve_left hunit.ne_zero
  refine ⟨fun j => x j.succ, ?_⟩
  funext i
  have hi := congrFun hx i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, A, hzero] using hi

end ErdosFlow
