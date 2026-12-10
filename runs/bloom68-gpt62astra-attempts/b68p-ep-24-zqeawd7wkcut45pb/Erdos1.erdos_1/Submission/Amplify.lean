import Submission.Base

namespace Erdos1Construction

private def emptyBlock : Block 2 where
  dim := 0
  mat := 1
  lower := by intro i; exact i.elim0
  posDiag := fun i => i.elim0
  short := fun z hz => (hz (Subsingleton.elim z 0)).elim

private def joinMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (D : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D)

private theorem vecMul_joinMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) (z : Fin (m + n) → ℤ) :
    Matrix.vecMul z (joinMat A D) = Fin.append (Matrix.vecMul (z ∘ Fin.castAdd n) A)
      (Matrix.vecMul (z ∘ Fin.natAdd m) D) := by
  funext j
  induction j using Fin.addCases <;>
    simp [joinMat, Matrix.vecMul, dotProduct, Fin.sum_univ_add]

/-- The second block's clearance absorbs all possible cancellation by the first. -/
private def joinBlock (A : Block 2) (D : Block (2 + A.dim)) : Block 2 where
  dim := A.dim + D.dim
  mat := joinMat A.mat D.mat
  lower := by
    intro i j
    change i < j → _
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rename_i i j
      intro hij
      simpa [joinMat] using (A.lower (i := i) (j := j) hij)
    · simp [joinMat]
    · simp [joinMat]
    · intro hij
      simpa [joinMat] using (D.lower ((Fin.natAdd_lt_natAdd_iff _).mp hij))
  posDiag := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [joinMat] using A.posDiag i
    | right i => simpa [joinMat] using D.posDiag i
  short := by
    intro z hz hbox
    let x := z ∘ Fin.castAdd D.dim
    let y := z ∘ Fin.natAdd A.dim
    let u := Matrix.vecMul x A.mat
    let v := Matrix.vecMul y D.mat
    have hsplit : Matrix.vecMul z (joinMat A.mat D.mat) = Fin.append u v := vecMul_joinMat _ _ _
    rw [hsplit] at hbox ⊢
    have hu (i : Fin A.dim) : |u i| ≤ 1 := by
      simpa only [Fin.append_left] using hbox (Fin.castAdd D.dim i)
    have hv (j : Fin D.dim) : |v j| ≤ 1 := by
      simpa only [Fin.append_right] using hbox (Fin.natAdd A.dim j)
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Nat.cast_ofNat]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hx
        apply hz
        funext i
        induction i using Fin.addCases with
        | left i => exact congrFun hx i
        | right j => exact congrFun hy j
      have hv0 : v = 0 := by simp [v, hy]
      simpa [hv0] using A.short x hx hu
    · have hbig : (2 : ℤ) + A.dim ≤ |∑ j, v j| := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using D.short y hy hv
      have hsmall : |∑ i, u i| ≤ (A.dim : ℤ) := by
        calc
          _ ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin A.dim, (1 : ℤ) := Finset.sum_le_sum fun i _ => hu i
          _ = _ := by simp
      calc
        (2 : ℤ) ≤ |∑ j, v j| - |∑ i, u i| := by omega
        _ ≤ |(∑ i, u i) + ∑ j, v j| := by
          simpa only [abs_neg, sub_neg_eq_add, add_comm (∑ j, v j)] using
            abs_sub_abs_le_abs_sub (∑ j, v j) (-(∑ i, u i))

/-- Iterate the determinant saving while keeping clearance at least two. -/
theorem amplify (cheap : ∀ T : ℕ, ∃ B : Block T, 4 * B.mat.det ≤ 3 * (2 : ℤ) ^ B.dim) (k : ℕ) :
    ∃ B : Block 2, (4 : ℤ) ^ k * B.mat.det ≤ (3 : ℤ) ^ k * 2 ^ B.dim := by
  induction k with
  | zero =>
    refine ⟨emptyBlock, ?_⟩
    change (4 : ℤ) ^ 0 * (1 : Matrix (Fin 0) (Fin 0) ℤ).det ≤ (3 : ℤ) ^ 0 * 2 ^ 0
    simp
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := cheap (2 + A.dim)
    refine ⟨joinBlock A D, ?_⟩
    have hdet : 0 ≤ D.mat.det := by
      rw [Matrix.det_of_isLowerTriangular _ D.lower]
      exact Finset.prod_nonneg fun i _ => (show (0 : ℤ) ≤ 1 by decide).trans (D.posDiag i)
    change (4 : ℤ) ^ (k + 1) * (joinMat A.mat D.mat).det ≤
      (3 : ℤ) ^ (k + 1) * 2 ^ (A.dim + D.dim)
    rw [joinMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      pow_succ (4 : ℤ), pow_succ (3 : ℤ), pow_add]
    calc
      _ = (4 ^ k * A.mat.det) * (4 * D.mat.det) := by ring
      _ ≤ (3 ^ k * 2 ^ A.dim) * (3 * 2 ^ D.dim) := mul_le_mul hA hD (by positivity) (by positivity)
      _ = _ := by ring

end Erdos1Construction

