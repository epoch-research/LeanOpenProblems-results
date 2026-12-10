import Submission.PortalCycle
import Submission.PortalBlock

/-! The determinant multiplier is computed in the space of block sums.
The factorization uses only `V * A = h • V`, not invertibility of `C`. -/

namespace E1.Portal

open Matrix Equiv
open scoped BigOperators Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_parent_real {d : ℕ} (hd : 2 ≤ d) (he : Even (d-1))
    (C : Matrix ι ι ℝ) (p : ι) (h : ℝ) (hh : h ≠ 0) (hc : ∀ j, ∑ i, C i j = h) :
    (parent C p (finRotate d)).det = C.det ^ d * (1 + h⁻¹ ^ d) := by
  let A : Matrix (Fin d × ι) (Fin d × ι) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ C
  let U : Matrix (Fin d × ι) (Fin d) ℝ := of fun i j =>
    if i.1 = finRotate d j then (if i.2 = p then 1 else 0) else 0
  let V : Matrix (Fin d) (Fin d × ι) ℝ := of fun i j => if i = j.1 then 1 else 0
  have update : parent C p (finRotate d) = A + U * V := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [parent, A, U, V, Matrix.one_apply, Matrix.mul_apply, mul_ite, ite_mul]
  have VA : V * A = h • V := by
    ext i ⟨j,y⟩
    simp [A, V, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      Finset.sum_ite_irrel, hc, mul_ite]
  have VU : V * U = of fun i j : Fin d => if i = finRotate d j then 1 else 0 := by
    ext i j
    simp [V, U, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel]
  have factor : parent C p (finRotate d) = (1 + (h⁻¹ • U) * V) * A := by
    rw [update, add_mul, one_mul, Matrix.mul_assoc, VA, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ hh, one_smul]
  rw [factor, det_mul, det_one_add_mul_comm, Matrix.mul_smul, VU, det_cycle hd he]
  simp [A, det_kronecker, mul_comm]

/-- Unnormalized integer determinant update, expressed in the reals. -/
theorem det_parent {d : ℕ} (hd : 2 ≤ d) (he : Even (d-1))
    (C : Matrix ι ι ℤ) (p : ι) (h : ℤ) (hh : h ≠ 0) (hc : ∀ j, ∑ i, C i j = h) :
    ((parent C p (finRotate d)).det : ℝ) = (C.det : ℝ) ^ d * (1 + (h : ℝ)⁻¹ ^ d) := by
  let Cr := C.map (fun x : ℤ => (x : ℝ))
  have map_parent : (parent C p (finRotate d)).map (fun x : ℤ => (x : ℝ)) =
      parent Cr p (finRotate d) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [parent, Matrix.map_apply, of_apply, Cr]
    split_ifs <;> simp
  rw [Int.cast_det, map_parent, det_parent_real hd he Cr p h (by exact_mod_cast hh),
    Int.cast_det C]
  intro j
  simp [Cr, ← Int.cast_sum, hc]

end E1.Portal
