import Submission.Core

/-! # A basis for a codimension-one sublattice and its minors -/

open scoped BigOperators Matrix
namespace Erdos1Construction

/-- Columns given by the images of the standard root-lattice basis `eⱼ-e_last`. -/
def rootDiff {R : Type*} [Sub R] {d : ℕ}
    (B : Matrix (Fin (d+1)) (Fin (d+1)) R) : Matrix (Fin (d+1)) (Fin d) R :=
  fun i j => B i j.castSucc - B i (Fin.last d)

/-- A signed maximal minor, times the common column sum, is the full determinant. -/
theorem signed_det_rootDiff {R : Type*} [CommRing R]
    {d : ℕ} {B : Matrix (Fin (d+1)) (Fin (d+1)) R} {b : R}
    (hb : ∀ j, ∑ i, B i j = b) (i : Fin (d+1)) :
    (-1 : R) ^ (i.val + d) * ((rootDiff B).submatrix i.succAbove id).det * b = B.det := by
  classical
  let c : Fin (d+1) → R := fun j => if j = Fin.last d then 0 else -1
  let M : Matrix (Fin (d+1)) (Fin (d+1)) R := fun i j => B i j + c j * B i (Fin.last d)
  have hdet : M.det = B.det := by
    rw [← Matrix.det_transpose M, ← Matrix.det_transpose B]
    exact Matrix.det_eq_of_forall_row_eq_smul_add_const c (Fin.last d) (by simp [c]) (fun _ _ => rfl)
  have hcols : ∀ j ≠ Fin.last d, ∑ i, M i j = 0 := by
    intro j hj
    simp [M, c, hj, Finset.sum_add_distrib, Finset.sum_neg_distrib, hb]
  have heq := Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det M i (Fin.last d) hcols
  have hM : M.submatrix i.succAbove (Fin.last d).succAbove = (rootDiff B).submatrix i.succAbove id := by
    ext r s
    change M (i.succAbove r) ((Fin.last d).succAbove s) = B (i.succAbove r) s.castSucc - B (i.succAbove r) (Fin.last d)
    simp [M, c, sub_eq_add_neg]
  rw [hdet, hM] at heq
  rw [heq]
  simp [M, c, hb, mul_comm, mul_left_comm, mul_assoc]

/-- Add one coordinate to make the sum of the coefficients zero. -/
def rootSnoc {R : Type*} [AddCommGroup R] {d : ℕ} (x : Fin d → R) : Fin (d+1) → R :=
  Fin.snoc x (-(∑ j, x j))

theorem rootDiff_mulVec {R : Type*} [Ring R] {d : ℕ}
    (B : Matrix (Fin (d+1)) (Fin (d+1)) R) (x : Fin d → R) :
    (rootDiff B).mulVec x = B.mulVec (rootSnoc x) := by
  funext i
  change (∑ j, (B i j.castSucc - B i (Fin.last d)) * x j) = ∑ j, B i j * rootSnoc x j
  rw [Fin.sum_univ_castSucc]
  simp [rootSnoc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg]

theorem rootDiff_injective {d : ℕ} {B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ} (hd : B.det ≠ 0) :
    Function.Injective (rootDiff B).mulVec := by
  intro x y heq
  simp only [rootDiff_mulVec] at heq
  have he := Matrix.mulVec_injective_of_det_ne_zero hd heq
  funext i
  simpa [rootSnoc] using congrFun he i.castSucc

theorem rootDiff_safe {d : ℕ} {B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ} (hb : Safe B) :
    ∀ z : Fin d → ℤ, (∀ i, |(rootDiff B).mulVec (fun j => (z j : ℚ)) i| < 1) → z = 0 := by
  intro z hz
  have hcast : (fun j => ((rootSnoc z j : ℤ) : ℚ)) = rootSnoc (fun j => (z j : ℚ)) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [rootSnoc]
  have h0 := hb (rootSnoc z) (fun i => by rw [hcast, ← rootDiff_mulVec]; exact hz i)
  funext i
  simpa [rootSnoc] using congrFun h0 i.castSucc

end Erdos1Construction
