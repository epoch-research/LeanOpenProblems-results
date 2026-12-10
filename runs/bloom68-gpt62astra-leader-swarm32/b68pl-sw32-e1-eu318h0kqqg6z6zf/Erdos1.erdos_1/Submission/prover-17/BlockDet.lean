import Submission.CycleDet

/-! # Determinant of the single-input coupled block matrix -/

namespace Erdos1Construction
open Matrix
open scoped BigOperators Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_block_aux {p : ℕ} {B : Matrix ι ι ℚ} {h : ι} {s : ℚ}
    (hc : ColSum B s) (hs : s ≠ 0) :
    (block p B h).det = B.det^(2*p+1) *
      (Matrix.of fun i j : Cycle p => (if i = j then 1 else 0) +
        (if j = nxt i then (1/2:ℚ)/s else 0)).det := by
  classical
  -- The coupling is a low-rank correction of the repeated diagonal block.
  let D := (1 : Matrix (Cycle p) (Cycle p) ℚ) ⊗ₖ B
  let V : Matrix (Cycle p) (Cycle p × ι) ℚ := fun i k => if k.1 = i then 1 else 0
  let U : Matrix (Cycle p × ι) (Cycle p) ℚ := fun k j =>
    if k.2 = h ∧ j = nxt k.1 then (1/2:ℚ)/s else 0
  have vd (i j : Cycle p) (y : ι) :
      (V * D) i (j,y) = if j = i then s else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [V, D, kronecker_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, hc y]
    split_ifs <;> simp_all
  have vu (i j : Cycle p) :
      (V * U) i j = if j = nxt i then (1/2:ℚ)/s else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [V, U, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj : j = nxt i <;> simp [hj]
  have fac : block p B h = (1 + U * V) * D := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [block, D, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      vd, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, U]
    by_cases hcoup : x = h ∧ j = nxt i <;> simp [hcoup, hs]
  have red : 1 + V * U = (Matrix.of fun i j : Cycle p => (if i = j then 1 else 0) +
      (if j = nxt i then (1/2:ℚ)/s else 0)) := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply, vu]
    rfl
  have ddet : D.det = B.det ^ (2*p+1) := by
    simp [D, Matrix.det_kronecker, Cycle]
  rw [fac, Matrix.det_mul, Matrix.det_one_add_mul_comm, red, ddet, mul_comm]

/-- Determinant of an odd cycle of single-port coupled blocks. -/
theorem det_block {p : ℕ} {B : Matrix ι ι ℚ} {h : ι} {s : ℚ}
    (hp : 0 < p) (hc : ColSum B s) (_hd : B.det ≠ 0) (hs : s ≠ 0) :
    (block p B h).det = B.det ^ (2*p+1) * (1 + ((1/2:ℚ)/s) ^ (2*p+1)) := by
  rw [det_block_aux hc hs]
  exact congrArg (B.det^(2*p+1)*·) (det_cycle hp _)

end Erdos1Construction
