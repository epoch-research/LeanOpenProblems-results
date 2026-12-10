import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Simultaneous primitive perturbation of integer matrices

For a matrix with zero column sums, the first `d` rows determine the last row.
Diagonalize the top square by integral changes of basis. In these coordinates,
adding a fixed subdiagonal of ones makes the minor below the first row unit
upper triangular, independently of the dilation factor.
-/

namespace Erdos1.Port

open Matrix
open scoped BigOperators Matrix

private abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
private abbrev Rect (d : ℕ) := Matrix (Fin (d + 1)) (Fin d) ℤ

variable {d : ℕ}

/-- Matrix form of the basis-level Smith decomposition. We need neither signs nor
any divisibility condition on the diagonal. -/
private theorem diagonal_factorization (C : Sq d) (hC : C.det ≠ 0) :
    ∃ (U V : Sq d) (a : Fin d → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ C = U * diagonal a * V := by
  let e := Pi.basisFun ℤ (Fin d)
  have hi : Function.Injective C.mulVecLin := mulVec_injective_of_det_ne_zero hC
  obtain ⟨b, a, bRan, hb⟩ := Submodule.exists_smith_normal_form_of_rank_eq e
    (LinearMap.finrank_range_of_inj hi)
  let c := bRan.map (LinearEquiv.ofInjective C.mulVecLin hi).symm
  have hcol (j : Fin d) : C *ᵥ c j = a j • b j := by
    change C.mulVecLin (c j) = _
    rw [show c j = (LinearEquiv.ofInjective C.mulVecLin hi).symm (bRan j) from
      Module.Basis.map_apply .., LinearEquiv.ofInjective_symm_apply, hb j]
  have hmat : C * e.toMatrix c = e.toMatrix b * diagonal a := by
    ext i j
    rw [mul_diagonal]
    change (C *ᵥ c j) i = b j i * a j
    rw [hcol]
    simp [mul_comm]
  refine ⟨e.toMatrix b, c.toMatrix e, a, e.isUnit_det b, c.isUnit_det e, ?_⟩
  rw [← hmat, Matrix.mul_assoc, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.mul_one]

/-- Embed the first `d` coordinates without changing them. Right multiplication
by this matrix selects the first `d` columns. -/
private def topInclusion (d : ℕ) : Rect d := fun i j => if i = j.castSucc then 1 else 0

private theorem mul_topInclusion_apply (W : Sq (d + 1)) (i : Fin (d + 1)) (j : Fin d) :
    (W * topInclusion d) i j = W i j.castSucc := by
  simp [mul_apply, topInclusion, mul_ite]

/-- Append the coordinate vector `eᵣ` as last column. -/
private def appendCol (B : Rect d) (r : Fin (d + 1)) : Sq (d + 1) :=
  fun i => Fin.snoc (B i) (if i = r then 1 else 0)

private theorem appendCol_mul_topInclusion (B : Rect d) (r : Fin (d + 1)) :
    appendCol B r * topInclusion d = B := by
  ext i j
  simp [mul_topInclusion_apply, appendCol]

/-- Appending `eᵣ` completes a unit minor omitting row `r` to a unit determinant. -/
private theorem isUnit_det_appendCol (B : Rect d) (r : Fin (d + 1))
    (h : IsUnit (B.submatrix r.succAbove id).det) : IsUnit (appendCol B r).det := by
  have hminor (i : Fin (d + 1)) :
      (appendCol B r).submatrix i.succAbove (Fin.last d).succAbove = B.submatrix i.succAbove id := by
    ext k j
    simp [submatrix_apply, appendCol]
  have hlast (i : Fin (d + 1)) : appendCol B r i (Fin.last d) = if i = r then 1 else 0 := by
    simp [appendCol]
  rw [det_succ_column _ (Fin.last d)]
  simp only [hminor, hlast, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (isUnit_one.neg.pow _).mul h

/-- In reduced coordinates this is the (rectangular) subdiagonal of ones. -/
private def subdiag (d : ℕ) : Rect d := fun i j => if i = j.succ then 1 else 0

private theorem reduced_completion (a : Fin d → ℤ) (t : ℕ) :
    IsUnit (appendCol (t • (topInclusion d * diagonal a) + subdiag d) 0).det := by
  let B := t • (topInclusion d * diagonal a) + subdiag d
  change IsUnit (appendCol B 0).det
  apply isUnit_det_appendCol
  rw [Fin.succAbove_zero]
  have hentry {i j : Fin d} (h : j ≤ i) : B i.succ j = if i = j then 1 else 0 := by
    have hne : i.succ ≠ j.castSucc := (Fin.castSucc_lt_succ_iff.mpr h).ne'
    simp [B, topInclusion, subdiag, mul_diagonal, hne]
  have htri : (B.submatrix Fin.succ id).IsUpperTriangular := by
    intro i j h
    change j < i at h
    change B i.succ j = 0
    rw [hentry h.le, if_neg h.ne']
  rw [det_of_isUpperTriangular htri]
  simp [submatrix_apply, hentry le_rfl]

/-- Embed coordinates as the first `d` entries of a vector of sum zero. -/
private def sumZeroInclusion (d : ℕ) : Rect d :=
  fun i j => Fin.snoc (α := fun _ => ℤ) (fun k => (1 : Sq d) k j) (-1) i

private theorem sumZeroInclusion_mul_top (A : Rect d) (hA : ∀ j, (∑ i, A i j) = 0) :
    sumZeroInclusion d * A.submatrix Fin.castSucc id = A := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h := hA j
    rw [Fin.sum_univ_castSucc] at h
    simp only [mul_apply, sumZeroInclusion, Fin.snoc_last, submatrix_apply, id_eq, neg_one_mul,
      Finset.sum_neg_distrib]
    omega
  · simp [mul_apply, sumZeroInclusion, submatrix_apply, one_apply, ite_mul]

/-- Lift a change of basis `U` by using `B * U` for the first columns and `e_last`
for the last. Only the top square of `B` matters for the determinant. -/
private theorem lifted_change_isUnit (B : Rect d) (hB : B.submatrix Fin.castSucc id = 1)
    (U : Sq d) (hU : IsUnit U.det) : IsUnit (appendCol (B * U) (Fin.last d)).det := by
  apply isUnit_det_appendCol
  rw [Fin.succAbove_last]
  change IsUnit ((B.submatrix Fin.castSucc id) * U).det
  rwa [hB, Matrix.one_mul]

/-- A *single* integer perturbation works for every natural dilation of `A`:
its perturbed columns are the first columns of a unimodular integer matrix.
The nonzero top minor already implies full column rank. -/
theorem exists_primitive_perturbation (A : Matrix (Fin (d + 1)) (Fin d) ℤ)
    (hsum : ∀ j, (∑ i, A i j) = 0) (hdet : (A.submatrix Fin.castSucc id).det ≠ 0) :
    ∃ E : Matrix (Fin (d + 1)) (Fin d) ℤ, ∀ t : ℕ,
      ∃ W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
        IsUnit W.det ∧ ∀ i j, W i j.castSucc = (t • A + E) i j := by
  obtain ⟨U, V, a, hU, hV, hfac⟩ := diagonal_factorization _ hdet
  let K := topInclusion d
  let Z := sumZeroInclusion d
  let D := K * diagonal a
  let L := appendCol (Z * U) (Fin.last d)
  let R := appendCol (K * V) (Fin.last d)
  have hL : L * K = Z * U := appendCol_mul_topInclusion ..
  have hR : R * K = K * V := appendCol_mul_topInclusion ..
  have huL : IsUnit L.det := lifted_change_isUnit Z (by
    ext i j; simp [Z, sumZeroInclusion, submatrix_apply, one_apply]) U hU
  have huR : IsUnit R.det := lifted_change_isUnit K (by
    ext i j; simp [K, topInclusion, submatrix_apply, one_apply]) V hV
  have hA : L * D * V = A := calc
    L * D * V = (Z * U) * diagonal a * V := by dsimp only [D]; rw [← Matrix.mul_assoc, hL]
    _ = Z * (U * diagonal a * V) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [← hfac]; exact sumZeroInclusion_mul_top A hsum
  refine ⟨L * subdiag d * V, fun t => ?_⟩
  let M := appendCol (t • D + subdiag d) 0
  refine ⟨L * M * R, ?_, ?_⟩
  · rw [det_mul, det_mul]
    exact (huL.mul (reduced_completion a t)).mul huR
  · have hcols : L * M * R * K = t • A + L * subdiag d * V := calc
      L * M * R * K = (L * M) * (K * V) := by rw [Matrix.mul_assoc (L * M), hR]
      _ = L * (M * K) * V := by simp only [Matrix.mul_assoc]
      _ = L * (t • D + subdiag d) * V := by rw [show M * K = _ from appendCol_mul_topInclusion ..]
      _ = t • A + L * subdiag d * V := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA]
    intro i j
    exact (mul_topInclusion_apply (L * M * R) i j).symm.trans (congrArg (fun B : Rect d => B i j) hcols)

end Erdos1.Port
