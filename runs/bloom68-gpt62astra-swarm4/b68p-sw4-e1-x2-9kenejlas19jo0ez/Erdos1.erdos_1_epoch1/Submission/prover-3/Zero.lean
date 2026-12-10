import Submission.Stair

namespace E1D

/-- If the coordinates of `H.mulVec z` and their sum have absolute value at most one,
the balanced relation condition on `a` forces the represented vector `x` to vanish. -/
theorem kernel_zero {G : Type*} [AddCommGroup G] {d : ℕ} (a : Fin (d+1) → G)
    (ha : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i) = 0 →
      (∑ i, z i • a i) = 0 → z = 0)
    (H : Matrix (Fin d) (Fin d) ℤ) (hH : ∀ i j, j < i → H i j = 0)
    (hpos : ∀ i, 0 < H i i) (hrel : ∀ j, ∑ i, H i j • (a i.castSucc - a (Fin.last d)) = 0)
    (s : ℤ) (x : Fin (d+1) → ℤ) (z : Fin d → ℤ)
    (htop : ∀ i : Fin d, (stairQ H s).mulVec z i.castSucc = x i.castSucc)
    (hlast : (stairQ H s).mulVec z (Fin.last d) = ∑ i, x i)
    (h1 : ∀ i, |H.mulVec z i| ≤ 1) (h2 : |∑ i, H.mulVec z i| ≤ 1) : x = 0 := by
  let w : Fin (d+1) → ℤ :=
    Fin.lastCases (motive := fun _ ↦ ℤ) (-(∑ i, H.mulVec z i)) (H.mulVec z)
  have hbound (i : Fin (d+1)) : |w i| ≤ 1 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [w, Fin.lastCases_last, abs_neg] using h2
    · simpa only [w, Fin.lastCases_castSucc] using h1 j
  have hsum : ∑ i, w i = 0 := by rw [Fin.sum_univ_castSucc]; simp [w]
  -- Every column is a relation on the label differences, hence so is `Hz`.
  let b (i : Fin d) := a i.castSucc - a (Fin.last d)
  have hdiff : ∑ i, H.mulVec z i • b i = 0 := calc
    _ = ∑ i, ∑ j, z j • (H i j • b i) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, ← mul_smul, mul_comm]
    _ = ∑ j, z j • ∑ i, H i j • b i := by rw [Finset.sum_comm]; simp only [Finset.smul_sum]
    _ = 0 := by simp [b, hrel]
  have hword : ∑ i, w i • a i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa only [w, Fin.lastCases_castSucc, Fin.lastCases_last, neg_smul, Finset.sum_smul,
      b, smul_sub, Finset.sum_sub_distrib, ← sub_eq_add_neg] using hdiff
  have hw := ha w hbound hsum hword
  have hHz : H.mulVec z = 0 := by
    funext i
    simpa only [w, Fin.lastCases_castSucc, Pi.zero_apply] using congrFun hw i.castSucc
  have htri : H.IsUpperTriangular := hH
  have hdet : 0 < H.det := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_pos fun i _ ↦ hpos i
  have hz : z = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet.ne' hHz
  have hx (i : Fin d) : x i.castSucc = 0 := by simpa [hz] using (htop i).symm
  have hxlast : x (Fin.last d) = 0 := by
    simpa [hz, Fin.sum_univ_castSucc x, hx] using hlast.symm
  exact funext (Fin.lastCases hxlast hx)

end E1D
