import Submission.Stair

/-! # Small vectors in a scaled staircase

The adjugate controls the input by the largest output coordinate of `H`.
We include the negative sum as one extra coordinate of the output, so the
same maximum argument controls both conclusions.
-/

namespace E1D

/-- Since the determinant is a positive integer, the adjugate bounds the
ℓ¹ norm of `z` in terms of any common bound on the coordinates of `Hz`. -/
private theorem stair_inverse_bound {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hdet : 0 < H.det) : ∃ K : ℤ, ∀ (z : Fin d → ℤ) (M : ℤ),
      (∀ i, |H.mulVec z i| ≤ M) → ∑ i, |z i| ≤ K * M := by
  classical
  refine ⟨∑ i, ∑ j, |H.adjugate i j|, ?_⟩
  intro z M hM
  have hadj : H.adjugate.mulVec (H.mulVec z) = H.det • z := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    |z i| ≤ H.det * |z i| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    _ = |H.adjugate.mulVec (H.mulVec z) i| := by
      simp [hadj, abs_mul, abs_of_pos hdet]
    _ ≤ ∑ j, |H.adjugate i j * H.mulVec z j| :=
      Finset.abs_sum_le_sum_abs (fun j ↦ H.adjugate i j * H.mulVec z j) Finset.univ
    _ ≤ ∑ j, |H.adjugate i j| * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = (∑ j, |H.adjugate i j|) * M := (Finset.sum_mul ..).symm

/-- The unscaled perturbation in row `r`. -/
private def stairShift {d : ℕ} (z : Fin d → ℤ) (r : ℕ) : ℤ :=
  ∑ j, if r = j.val + 1 then z j else 0

private theorem stairShift_bound {d : ℕ} (z : Fin d → ℤ) (r : ℕ) :
    |stairShift z r| ≤ ∑ j, |z j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases h : r = j.val + 1 <;> simp [h]

/-- Extending by the negative sum gives a vector of total sum zero. -/
private def stairExt {d : ℕ} (y : Fin d → ℤ) : Fin (d+1) → ℤ :=
  Fin.lastCases (motive := fun _ ↦ ℤ) (-(∑ i, y i)) y

/-- After putting the last row in the same form as the others, its error
is one last-row shift minus the sum of all the top-row shifts. -/
private theorem stair_error_bound {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ)
    (x : Fin (d+1) → ℤ) (z : Fin d → ℤ)
    (htop : ∀ i : Fin d, (stairQ H s).mulVec z i.castSucc = x i.castSucc)
    (hlast : (stairQ H s).mulVec z (Fin.last d) = ∑ i, x i) (i : Fin (d+1)) :
    |x i - s * stairExt (H.mulVec z) i| ≤ ((d : ℤ) + 1) * ∑ j, |z j| := by
  let L := ∑ j, |z j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ abs_nonneg (z j)
  have top (j : Fin d) : s * H.mulVec z j + stairShift z j.val = x j.castSucc := by
    simpa only [Matrix.mulVec, dotProduct, stairQ_castSucc, add_mul, mul_assoc, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum, stairShift] using htop j
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have last : stairShift z d = ∑ j : Fin d, x j.castSucc + x (Fin.last d) := by
      simpa only [Matrix.mulVec, dotProduct, stairQ_last, ite_mul, one_mul, zero_mul,
        stairShift, eq_comm, Fin.sum_univ_castSucc x] using hlast
    have hsum : ∑ j : Fin d, x j.castSucc =
        s * (∑ j, H.mulVec z j) + ∑ j : Fin d, stairShift z j.val := by
      simp only [← top, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum] at last
    simp only [stairExt, Fin.lastCases_last]
    rw [show x (Fin.last d) - s * (-(∑ j, H.mulVec z j)) =
      stairShift z d - ∑ j : Fin d, stairShift z j.val by linarith only [last]]
    calc
      _ ≤ |stairShift z d| + |∑ j : Fin d, stairShift z j.val| := abs_sub _ _
      _ ≤ L + ∑ j : Fin d, |stairShift z j.val| :=
        add_le_add (stairShift_bound z d) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ L + ∑ _ : Fin d, L := add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ stairShift_bound z j.val)
      _ = ((d : ℤ) + 1) * L := by simp [add_mul, add_comm]
  · simp only [stairExt, Fin.lastCases_castSucc, ← top, add_sub_cancel_left]
    exact (stairShift_bound z j.val).trans (le_mul_of_one_le_left hL (by omega))

/-- For a sufficiently large fixed offset, a staircase representation of a
small vector forces both `Hz` and its coordinate sum to have magnitude at
most one. No lower bound on `t` is needed. -/
theorem stair_small {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (hpos : ∀ i, 0 < H i i) :
    ∃ E : ℕ, ∀ (t : ℕ) (x : Fin (d+1) → ℤ) (z : Fin d → ℤ),
      (∀ i, |x i| < 2*(t:ℤ)) →
      (∀ i : Fin d, (stairQ H (↑(t+E) : ℤ)).mulVec z i.castSucc = x i.castSucc) →
      (stairQ H (↑(t+E) : ℤ)).mulVec z (Fin.last d) = ∑ i, x i →
      ((∀ i, |H.mulVec z i| ≤ 1) ∧ |∑ i, H.mulVec z i| ≤ 1) := by
  have htri : H.IsUpperTriangular := fun i j hij ↦ hH i j hij
  have hdet : 0 < H.det := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_pos fun i _ ↦ hpos i
  obtain ⟨K, hK⟩ := stair_inverse_bound H hdet
  obtain ⟨E, hE⟩ := exists_nat_ge (((d : ℤ) + 1) * K)
  refine ⟨E, ?_⟩
  intro t x z hx htop hlast
  let y := stairExt (H.mulVec z)
  obtain ⟨q, hq⟩ := Finite.exists_max (fun i ↦ |y i|)
  let M := |y q|
  have htopM (i : Fin d) : |H.mulVec z i| ≤ M := by
    simpa only [M, y, stairExt, Fin.lastCases_castSucc] using hq i.castSucc
  have hscale : ((d : ℤ) + 1) * ∑ j, |z j| ≤ (E : ℤ) * M := calc
    _ ≤ ((d : ℤ) + 1) * (K * M) := mul_le_mul_of_nonneg_left (hK z M htopM) (by positivity)
    _ = (((d : ℤ) + 1) * K) * M := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (abs_nonneg (y q))
  let s : ℤ := ↑(t+E)
  have hmax : s * M < 2 * (t : ℤ) + (E : ℤ) * M := calc
    s * M = |x q - (x q - s * y q)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_nonneg (show 0 ≤ s from Int.natCast_nonneg _)]
    _ ≤ |x q| + |x q - s * y q| := abs_sub _ _
    _ < _ := add_lt_add_of_lt_of_le (hx q) ((stair_error_bound H s x z htop hlast q).trans hscale)
  have hsmall : M ≤ 1 := by
    by_contra! h
    have h₂ : 2 ≤ M := by omega
    have ht := mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg t)
    rw [show s = (t : ℤ) + E from Nat.cast_add .., add_mul] at hmax
    linarith only [ht, hmax]
  refine ⟨fun i ↦ (htopM i).trans hsmall, ?_⟩
  simpa only [y, stairExt, Fin.lastCases_last, abs_neg] using (hq (Fin.last d)).trans hsmall

end E1D
