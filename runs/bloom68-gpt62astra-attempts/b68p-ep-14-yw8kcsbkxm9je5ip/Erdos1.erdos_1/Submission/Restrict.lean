import Submission.Defs

namespace E1Construction

open scoped BigOperators Matrix

/-- The determinant on sum-zero vectors times the action on total sums is `G.det`. -/
theorem det_onDiff_mul {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (s : ℤ)
    (hm : ∀ j, ∑ i, G i j = s) : (onDiff G).det * s = G.det := by
  -- Replacing the last row by the sum of all rows leaves the determinant unchanged.
  let R := G.updateRow (Fin.last d) (fun _ => s)
  have hsum : (∑ i, G i) = fun _ => s := by
    funext j
    exact (Finset.sum_apply j Finset.univ (fun i => G i)).trans (hm j)
  have hR : R.det = G.det := by
    simpa only [one_smul, hsum, R] using
      Matrix.det_updateRow_sum G (Fin.last d) (fun _ => (1 : ℤ))
  -- Subtract the last column from every earlier column.
  let c : Fin (d+1) → ℤ := Fin.lastCases 0 (fun _ => -1)
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := fun i j => R i j + c j * R i (Fin.last d)
  have hB : B.det = R.det := by
    rw [← Matrix.det_transpose B, ← Matrix.det_transpose R]
    exact Matrix.det_eq_of_forall_row_eq_smul_add_const c (Fin.last d) (by simp [c])
      (fun _ _ => rfl)
  have hminor : B.submatrix Fin.castSucc Fin.castSucc = onDiff G := by
    ext i j
    change B i.castSucc j.castSucc = onDiff G i j
    simp [B, R, c, onDiff, sub_eq_add_neg]
  have hzero (j : Fin d) : B (Fin.last d) j.castSucc = 0 := by simp [B, R, c]
  have hlast : B (Fin.last d) (Fin.last d) = s := by simp [B, R, c]
  have hsign : (-1 : ℤ) ^ (d + d) = 1 := (show Even (d + d) from ⟨d, rfl⟩).neg_one_pow
  calc
    (onDiff G).det * s = B.det := by
      rw [Matrix.det_succ_row B (Fin.last d), Fin.sum_univ_castSucc]
      simp [hzero, hlast, hminor, hsign, mul_comm]
    _ = G.det := hB.trans hR

/-- In balanced coordinates the action of `G` is exactly `onDiff G`. -/
theorem mulVec_balance {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (s : ℤ)
    (hm : ∀ j, ∑ i, G i j = s) (v : Fin d → ℤ) :
    G *ᵥ balance v = balance (onDiff G *ᵥ v) := by
  have hinit (i : Fin d) : (G *ᵥ balance v) i.castSucc = (onDiff G *ᵥ v) i := by
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [Fin.sum_univ_castSucc]
    simp only [balance, Fin.lastCases_castSucc, Fin.lastCases_last, onDiff, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, mul_neg]
    exact (sub_eq_add_neg _ _).symm
  -- The column sums give total output `s` times total input, hence zero.
  have hzero : ∑ i, (G *ᵥ balance v) i = 0 := by
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hm, ← Finset.mul_sum]
    rw [Fin.sum_univ_castSucc]
    simp [balance]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at hzero
    simp only [hinit] at hzero
    simpa only [balance, Fin.lastCases_last] using eq_neg_of_add_eq_zero_right hzero
  · simpa only [balance, Fin.lastCases_castSucc] using hinit j

end E1Construction
