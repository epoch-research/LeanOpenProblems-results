import Submission.Defs

namespace E1Construction

open scoped BigOperators Matrix

private theorem abs_fromSum_le {d : ℕ} (y : Fin (d + 1) → ℤ) (i : Fin (d + 1)) :
    |fromSum y i| ≤ ∑ j, |y j| := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [fromSum, Fin.lastCases_last, Fin.sum_univ_castSucc (fun j => |y j|), add_comm]
    exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  · rw [fromSum, Fin.lastCases_castSucc]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ j.castSucc)

/-- Apply the adjugate and use `1 ≤ |det A|` to control the size of the input. -/
private theorem adjugate_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (ha : A.det ≠ 0)
    (z : Fin d → ℤ) {M : ℤ} (hv : ∀ j, |(A *ᵥ z) j| ≤ M) :
    ∑ i, |z i| ≤ (∑ i, ∑ j, |A.adjugate i j|) * M := by
  have hdet : 1 ≤ |A.det| := Int.add_one_le_iff.mpr (abs_pos.mpr ha)
  have hinv : A.adjugate *ᵥ (A *ᵥ z) = A.det • z := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : A.det * z i = ∑ j, A.adjugate i j * (A *ᵥ z) j := congrFun hinv.symm i
  calc
    |z i| ≤ |A.det| * |z i| := le_mul_of_one_le_left (abs_nonneg _) hdet
    _ = |∑ j, A.adjugate i j * (A *ᵥ z) j| := by rw [← abs_mul, hi]
    _ ≤ ∑ j, |A.adjugate i j * (A *ᵥ z) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |A.adjugate i j|) * M := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private theorem shift_bound (q K : ℕ) (b n : ℤ) (hn : |n| ≤ (K : ℤ) * |b|) :
    (q : ℤ) * |b| ≤ |((q + K : ℕ) : ℤ) * b + n| := by
  have h := abs_sub (((q + K : ℕ) : ℤ) * b + n) n
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h
  simp only [Nat.cast_add, add_mul] at h ⊢
  linarith only [h, hn]

/-- A fixed outward shift absorbs the noise term at a largest balanced coordinate. -/
theorem outward_shift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (ha : A.det ≠ 0)
    (hc : ∀ z : Fin d → ℤ, (∀ i, |balance (A *ᵥ z) i| < 2) → z = 0) :
    ∃ K : ℕ, ∀ (q : ℕ) (z : Fin d → ℤ),
      (∀ i, |travel A ((q + K : ℕ) : ℤ) z i| < 2 * (q : ℤ)) → z = 0 := by
  let K := ∑ i, ∑ j, (A.adjugate i j).natAbs
  refine ⟨K, ?_⟩
  intro q z hz
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => |balance (A *ᵥ z) i|)
  let M := |balance (A *ᵥ z) k|
  have hv (j : Fin d) : |(A *ᵥ z) j| ≤ M := by
    simpa only [M, balance, Fin.lastCases_castSucc] using hk j.castSucc
  have hn : |fromSum (Fin.cons 0 z) k| ≤ (K : ℤ) * M := calc
    _ ≤ ∑ j, |z j| := by simpa [Fin.sum_univ_succ] using abs_fromSum_le (Fin.cons 0 z) k
    _ ≤ _ := by simpa only [K, Nat.cast_sum, Int.natCast_natAbs] using adjugate_bound A ha z hv
  have hlt : (q : ℤ) * M < (q : ℤ) * 2 := calc
    _ ≤ |travel A ((q + K : ℕ) : ℤ) z k| := shift_bound q K _ _ hn
    _ < 2 * (q : ℤ) := hz k
    _ = _ := mul_comm _ _
  exact hc z fun i => (hk i).trans_lt (lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg q))

end E1Construction
