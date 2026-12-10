import FormalConjecturesUtil

/-!
# Unimodular diagonalization of nonsingular integer matrices

The basis argument is adapted from Chris Birkbeck's `TauCeti.LinearAlgebra.Matrix.SmithNormalForm`
(Apache-2.0). Only diagonalization, not sign correction or the divisibility chain, is needed here.
-/

namespace Erdos1

/-- A nonsingular square integer matrix is equivalent to a diagonal matrix by integral
changes of basis with unit determinants. -/
theorem int_diagonalization {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hM : M.det ≠ 0) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℤ) (s : Fin d → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ U * M * V = Matrix.diagonal s := by
  classical
  have hinj : Function.Injective M.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hM
  let e := Pi.basisFun ℤ (Fin d)
  obtain ⟨b, s, cRange, hc⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq e (LinearMap.finrank_range_of_inj hinj)
  -- Pull the Smith basis of the image back to an integral basis of the source.
  let c := cRange.map (LinearEquiv.ofInjective M.mulVecLin hinj).symm
  have hcol (j : Fin d) : M.mulVec (c j) = s j • b j := by
    change M.mulVecLin (c j) = _
    rw [show c j = (LinearEquiv.ofInjective M.mulVecLin hinj).symm (cRange j) from rfl,
      LinearEquiv.ofInjective_symm_apply, hc]
  let P := e.toMatrix b
  let Q := e.toMatrix c
  have hP : IsUnit P.det := e.isUnit_det b
  have hQ : IsUnit Q.det := e.isUnit_det c
  have heq : M * Q = P * Matrix.diagonal s := by
    ext k j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [P, Q, e, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [← M.mulVec_apply_eq_sum (c j) k, hcol j]
    simp [mul_comm]
  refine ⟨P⁻¹, Q, s, P.isUnit_nonsing_inv_det hP, hQ, ?_⟩
  rw [Matrix.mul_assoc, heq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

/-- A single positive natural number clears every entry of a finite rational matrix. -/
theorem rat_clear_denominators {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℚ) :
    ∃ (h : ℕ) (M : Matrix m n ℤ), 0 < h ∧ M.map (Int.cast : ℤ → ℚ) = (h : ℚ) • B := by
  refine ⟨B.den, B.num, Nat.pos_of_ne_zero B.den_ne_zero, ?_⟩
  ext i j
  simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using
    (div_eq_iff (Nat.cast_ne_zero.mpr B.den_ne_zero)).mp (B.num_div_den i j)

end Erdos1
