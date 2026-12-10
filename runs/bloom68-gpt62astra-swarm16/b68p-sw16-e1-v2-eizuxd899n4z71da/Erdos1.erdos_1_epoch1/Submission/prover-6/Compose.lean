import Submission.LiftCore
import Submission.CycleDet

/-! Compose an anchored matrix with coordinate-sum splitting and odd cyclic blocks. -/

open scoped BigOperators Matrix Kronecker
namespace CyclicPack

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Internal coordinates of block `i`; the last coordinate makes its sum the old output. -/
def blockVec (A : Matrix I I ℚ) (k : ℕ) (v : I × Fin (2*k+1) → ℚ) (i : I) :
    Fin (2*k+1) → ℚ :=
  Fin.snoc (fun j => v (i,j.castSucc))
    ((A *ᵥ (fun i => v (i,Fin.last (2*k)))) i - ∑ j : Fin (2*k), v (i,j.castSucc))

/-- Split via `liftCoreMat`, then act by the same cyclic block on each fibre. -/
def composeMat (A : Matrix I I ℚ) (k : ℕ) : Matrix (I × Fin (2*k+1)) (I × Fin (2*k+1)) ℚ :=
  ((1 : Matrix I I ℚ) ⊗ₖ cycleMat k) * liftCoreMat (2*k) A

theorem composeMat_det (A : Matrix I I ℚ) (k : ℕ) :
    (composeMat A k).det = (1+(1/2:ℚ)^(2*k+1))^Fintype.card I*A.det := by
  simp [composeMat, Matrix.det_mul, Matrix.det_kronecker, det_cycleMat, det_liftCoreMat]

private theorem eq_blockVec (A : Matrix I I ℚ) (k : ℕ) (v : I × Fin (2*k+1) → ℚ) (i : I) :
    (fun t => (liftCoreMat (2*k) A *ᵥ v) (i,t)) = blockVec A k v i := by
  funext t; induction t using Fin.lastCases with
  | last => simpa [blockVec] using liftCoreMat_mulVec_last (2*k) A v i
  | cast t => simpa [blockVec] using liftCoreMat_mulVec_castSucc (2*k) A v i t

private theorem composeMat_act' (A : Matrix I I ℚ) (k : ℕ) (v : I × Fin (2*k+1) → ℚ)
    (i : I) (j : Fin (2*k+1)) :
    ((composeMat A k) *ᵥ v) (i,j) = (cycleMat k *ᵥ blockVec A k v i) j := by
  classical
  rw [← eq_blockVec, composeMat, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul]

theorem composeMat_act (A : Matrix I I ℚ) (k : ℕ) (v : I × Fin (2*k+1) → ℚ)
    (i : I) (j : Fin (2*k+1)) :
    ((composeMat A k) *ᵥ v) (i,j) =
       blockVec A k v i j + blockVec A k v i (finRotate (2*k+1) j)/2 := by
  rw [composeMat_act', cycleMat_mulVec]

omit [DecidableEq I] in
theorem sum_blockVec (A : Matrix I I ℚ) (k : ℕ) (v : I × Fin (2*k+1) → ℚ) (i : I) :
    (∑ j, blockVec A k v i j) = (A *ᵥ fun l => v (l,Fin.last (2*k))) i := by
  rw [Fin.sum_univ_castSucc]
  simp [blockVec]

private theorem sum_act (A : Matrix I I ℚ) (k : ℕ) (v : I × Fin (2*k+1) → ℚ)
    (a : I) (h : ℚ) (ha : ∀ j, ∑ i, A i j = if j=a then h else 0) :
    (∑ p, ((composeMat A k) *ᵥ v) p) = ((3/2)*h) * v (a, Fin.last (2*k)) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [composeMat_act', sum_cycleMat_mulVec, sum_blockVec]
  rw [← Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ha]
  simp [ite_mul, mul_assoc]

theorem composeMat_cols (A : Matrix I I ℚ) (k : ℕ) (a : I) (h : ℚ)
    (ha : ∀ j, ∑ i, A i j = if j=a then h else 0) (j : I × Fin (2*k+1)) :
    (∑ i, composeMat A k i j) = if j=(a,Fin.last (2*k)) then (3/2)*h else 0 := by
  simpa [Pi.single_apply, Matrix.col_apply, eq_comm] using
    sum_act A k (Pi.single j 1) a h ha

end CyclicPack
