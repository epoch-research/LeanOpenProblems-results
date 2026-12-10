import Submission.Stair

/-! # Excluding short relations on staircase weights

The change of variables dual to `stairWeights` replaces the last coordinate
by the coordinate sum. Undoing it on a staircase image leaves a vector with
leading term `(Hz, -∑ Hz)` and a row error bounded by `∑ j, |z j|`.
The sum of absolute adjugate entries gives a scale-independent offset.
-/

namespace E1D

/-- Add the last normal coordinate to each of its predecessors. -/
def stairWeights {d : ℕ} (c : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.lastCases (motive := fun _ ↦ ℤ) (c (Fin.last d)) (fun i ↦ c i.castSucc + c (Fin.last d))

@[simp] theorem stairWeights_castSucc {d : ℕ} (c : Fin (d+1) → ℤ) (i : Fin d) :
    stairWeights c i.castSucc = c i.castSucc + c (Fin.last d) := by simp [stairWeights]

@[simp] theorem stairWeights_last {d : ℕ} (c : Fin (d+1) → ℤ) :
    stairWeights c (Fin.last d) = c (Fin.last d) := by simp [stairWeights]

private def shear {d : ℕ} (y : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.lastCases (motive := fun _ ↦ ℤ) (∑ i, y i) (fun i ↦ y i.castSucc)

private theorem shear_pairing {d : ℕ} (y c : Fin (d+1) → ℤ) :
    ∑ i, shear y i * c i = ∑ i, y i * stairWeights c i := by
  simp only [Fin.sum_univ_castSucc, shear, Fin.lastCases_castSucc, Fin.lastCases_last,
    stairWeights_castSucc, stairWeights_last, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  ring

private theorem eq_zero_of_shear_eq_zero {d : ℕ} (y : Fin (d+1) → ℤ) (h : shear y = 0) : y = 0 := by
  have ht (i : Fin d) : y i.castSucc = 0 := by simpa [shear] using congrFun h i.castSucc
  funext i
  refine Fin.lastCases ?_ ht i
  simpa [shear, Fin.sum_univ_castSucc y, ht] using congrFun h (Fin.last d)

-- Each input coordinate occurs exactly once in the subdiagonal perturbation.
private def shift {d : ℕ} (z : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.cases 0 z

private theorem shift_eval {d : ℕ} (z : Fin d → ℤ) (i : Fin (d+1)) :
    (∑ j : Fin d, if i.val = j.val + 1 then z j else 0) = shift z i := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [shift]
  · simp [shift, ← Fin.ext_iff]

private theorem row_top {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ)
    (z : Fin d → ℤ) (i : Fin d) :
    (stairQ H s).mulVec z i.castSucc = s * H.mulVec z i + shift z i.castSucc := by
  simp only [Matrix.mulVec, dotProduct, stairQ_castSucc, add_mul, mul_assoc, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← shift_eval z i.castSucc]
  rfl

private theorem row_last {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ) (z : Fin d → ℤ) :
    (stairQ H s).mulVec z (Fin.last d) = shift z (Fin.last d) := by
  simpa only [Matrix.mulVec, dotProduct, stairQ_last, ite_mul, one_mul, zero_mul, Fin.val_last,
    eq_comm] using shift_eval z (Fin.last d)

private def leadRows {d : ℕ} (v : Fin d → ℤ) : Fin (d+1) → ℤ :=
  Fin.lastCases (motive := fun _ ↦ ℤ) (-(∑ i, v i)) v

/-- In a top row the error is a single shift; in the last row it is the
last shift minus the sum of the other shifts. -/
private theorem row_error {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ)
    (y : Fin (d+1) → ℤ) (z : Fin d → ℤ) (hz : (stairQ H s).mulVec z = shear y) (i : Fin (d+1)) :
    |y i - s * leadRows (H.mulVec z) i| ≤ ∑ j, |z j| := by
  have htotal : ∑ k, |shift z k| = ∑ j, |z j| := by rw [Fin.sum_univ_succ]; simp [shift]
  have ht (j : Fin d) : y j.castSucc = s * H.mulVec z j + shift z j.castSucc := by
    simpa [shear, row_top] using (congrFun hz j.castSucc).symm
  rw [← htotal]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hl : shift z (Fin.last d) = ∑ j : Fin d, y j.castSucc + y (Fin.last d) := by
      simpa only [row_last, shear, Fin.lastCases_last, Fin.sum_univ_castSucc y] using
        congrFun hz (Fin.last d)
    simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum] at hl
    have herr : y (Fin.last d) - s * (-(∑ j, H.mulVec z j)) =
        shift z (Fin.last d) - ∑ j : Fin d, shift z j.castSucc := by linarith only [hl]
    simp only [leadRows, Fin.lastCases_last, herr]
    calc
      _ ≤ |shift z (Fin.last d)| + |∑ j : Fin d, shift z j.castSucc| := abs_sub _ _
      _ ≤ |shift z (Fin.last d)| + ∑ j : Fin d, |shift z j.castSucc| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by rw [Fin.sum_univ_castSucc (fun k ↦ |shift z k|), add_comm]
  · simp only [ht, leadRows, Fin.lastCases_castSucc, add_sub_cancel_left]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (shift z k)) (Finset.mem_univ j.castSucc)

/-- The determinant is a positive integer, so multiplication by it cannot
shrink an integer in absolute value. Apply this to `adj(H) Hz = det(H) z`. -/
private theorem adjugate_bound {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (hdet : 0 < H.det) :
    ∃ K : ℕ, ∀ (z : Fin d → ℤ) (M : ℤ),
      (∀ i, |H.mulVec z i| ≤ M) → ∑ i, |z i| ≤ (K : ℤ) * M := by
  classical
  refine ⟨∑ i, ∑ j, (H.adjugate i j).natAbs, ?_⟩
  intro z M hM
  have hadj : H.adjugate.mulVec (H.mulVec z) = H.det • z := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Nat.cast_sum, Int.natCast_natAbs]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    |z i| ≤ H.det * |z i| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    _ = |H.adjugate.mulVec (H.mulVec z) i| := by simp [hadj, abs_mul, abs_of_pos hdet]
    _ ≤ ∑ j, |H.adjugate i j * H.mulVec z j| :=
      Finset.abs_sum_le_sum_abs (fun j ↦ H.adjugate i j * H.mulVec z j) Finset.univ
    _ ≤ ∑ j, |H.adjugate i j| * M := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- If every nonzero input has a leading row of magnitude at least two,
the transformed normal admits no nonzero short relation, uniformly for
all scales at least a fixed additive offset above `t`. -/
theorem stair_short {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (hpos : ∀ i, 0 < H i i)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 → (∃ i, 2 ≤ |H.mulVec z i|) ∨ 2 ≤ |∑ i, H.mulVec z i|) :
    ∃ K : ℕ, ∀ s t : ℕ, t + K ≤ s → ∀ (c : Fin (d+1) → ℤ),
      (∀ y : Fin (d+1) → ℤ, (∑ i, y i * c i = 0) ↔
        ∃ z : Fin d → ℤ, (stairQ H (s : ℤ)).mulVec z = y) →
      ∀ y : Fin (d+1) → ℤ, (∀ i, (y i).natAbs < 2 * t) →
        (∑ i, y i * stairWeights c i = 0) → y = 0 := by
  have hdet : 0 < H.det := by
    rw [Matrix.det_of_isUpperTriangular (show H.IsUpperTriangular from hH)]
    exact Finset.prod_pos fun i _ ↦ hpos i
  obtain ⟨K, hK⟩ := adjugate_bound H hdet
  refine ⟨K, ?_⟩
  intro s t hst c hker y hshort horth
  obtain ⟨z, hz⟩ := (hker (shear y)).mp ((shear_pairing y c).trans horth)
  by_cases hz0 : z = 0
  · subst z
    apply eq_zero_of_shear_eq_zero
    simpa using hz.symm
  let v := leadRows (H.mulVec z)
  obtain ⟨q, hq⟩ := Finite.exists_max (fun i ↦ |v i|)
  let M := |v q|
  have htop (i : Fin d) : |H.mulVec z i| ≤ M := by
    simpa only [M, v, leadRows, Fin.lastCases_castSucc] using hq i.castSucc
  have hlarge : 2 ≤ M := by
    rcases hmin z hz0 with ⟨i, hi⟩ | hi
    · exact hi.trans (htop i)
    · apply hi.trans
      simpa only [M, v, leadRows, Fin.lastCases_last, abs_neg] using hq (Fin.last d)
  have hres : |y q - (s : ℤ) * v q| ≤ (K : ℤ) * M :=
    (row_error H s y z hz q).trans (hK z M htop)
  have hmain : (s : ℤ) * M ≤ |y q| + |y q - (s : ℤ) * v q| := calc
    _ = |y q - (y q - (s : ℤ) * v q)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_nonneg (Int.natCast_nonneg s)]
    _ ≤ _ := abs_sub _ _
  have hscale : ((t : ℤ) + K) * M ≤ (s : ℤ) * M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hst) (abs_nonneg _)
  have ht : (t : ℤ) * 2 ≤ (t : ℤ) * M := mul_le_mul_of_nonneg_left hlarge (Int.natCast_nonneg t)
  have hsmall : |y q| < 2 * (t : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hshort q
  exfalso
  rw [add_mul] at hscale
  linarith only [hsmall, ht, hscale, hmain, hres]

end E1D
