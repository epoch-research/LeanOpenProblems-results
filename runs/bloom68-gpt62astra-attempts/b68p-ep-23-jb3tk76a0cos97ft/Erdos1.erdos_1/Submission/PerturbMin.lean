import Submission.Perturb

namespace HeightConstruction

open Matrix

/-- Homogenizing the columns commutes with taking their linear combination. Thus the
error in the dilated matrix is exactly the contribution from `pert C 0`. -/
private theorem pert_mulVec_eq {m : ℕ} (C : IMat m) (T : ℤ) (z : Fin m → ℤ)
    (i : Fin (m + 1)) : (pert C T).mulVec z i =
      T * homogenize (C.mulVec z) i + (pert C 0).mulVec z i := by
  have hh : (∑ j, homogenize (fun k => C k j) i * z j) = homogenize (C.mulVec z) i := by
    cases i using Fin.lastCases with
    | last =>
      simp only [homogenize, Fin.snoc_last, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
        mulVec, dotProduct]
      rw [Finset.sum_comm]
    | cast i => simp [homogenize, mulVec, dotProduct]
  calc
    _ = T * (∑ j, homogenize (fun k => C k j) i * z j) + (pert C 0).mulVec z i := by
      simp [pert, mulVec, dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [hh]

/-- The sum of the absolute entries of `E * C.adjugate` bounds the amplification of
any fixed error matrix `E`, relative to the largest coordinate of `C.mulVec z`. -/
private theorem uniform_error_bound {m : ℕ} (C : IMat m) (hdet : C.det ≠ 0)
    (E : Matrix (Fin (m + 1)) (Fin m) ℤ) :
    ∃ K : ℕ, ∀ (z : Fin m → ℤ) (H : ℤ), 0 ≤ H → (∀ j, |C.mulVec z j| ≤ H) →
      ∀ i, |E.mulVec z i| ≤ (K : ℤ) * H := by
  let D := E * C.adjugate
  let K : ℕ := ∑ i, ∑ j, (D i j).natAbs
  refine ⟨K, ?_⟩
  intro z H hH hz i
  have hD : D.mulVec (C.mulVec z) = C.det • E.mulVec z := by
    rw [mulVec_mulVec, show D = E * C.adjugate from rfl, Matrix.mul_assoc, adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
  have hrow : (∑ j, |D i j|) ≤ (K : ℤ) := by
    simp only [K, Nat.cast_sum, Int.natCast_natAbs]
    exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (D k j))
      (Finset.mem_univ i)
  calc
    |E.mulVec z i| ≤ |C.det| * |E.mulVec z i| :=
      le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hdet)
    _ = |D.mulVec (C.mulVec z) i| := by rw [hD, Pi.smul_apply, Int.zsmul_eq_mul, abs_mul]
    _ ≤ ∑ j, |D i j * C.mulVec z j| := by
      rw [mulVec_apply_eq_sum D]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |D i j| * H := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    _ = (∑ j, |D i j|) * H := by rw [Finset.sum_mul]
    _ ≤ (K : ℤ) * H := mul_le_mul_of_nonneg_right hrow hH

/-- A fixed shift of the dilation preserves the homogeneous minimum at scale `s`. -/
theorem pert_min {m : ℕ} (C : IMat m) (hdet : C.det ≠ 0) (hc : HomMin C) :
    ∃ K : ℕ, ∀ (s : ℕ) (z : Fin m → ℤ),
      (∀ i, |(pert C (↑(s+K) : ℤ)).mulVec z i| < 2 * (s : ℤ)) → z = 0 := by
  obtain ⟨K, hK⟩ := uniform_error_bound C hdet (pert C 0)
  refine ⟨K, ?_⟩
  intro s z hz
  let v := homogenize (C.mulVec z)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  have hmax (j : Fin (m + 1)) : |v j| ≤ |v i| := hi j (Finset.mem_univ j)
  have htop (j : Fin m) : |C.mulVec z j| ≤ |v i| := by
    simpa only [v, homogenize, Fin.snoc_castSucc] using hmax j.castSucc
  have he := hK z |v i| (abs_nonneg _) htop i
  have htri : |(↑(s+K) : ℤ) * v i| ≤
      |(pert C (↑(s+K) : ℤ)).mulVec z i| + |(pert C 0).mulVec z i| := by
    rw [pert_mulVec_eq C (↑(s+K) : ℤ)]
    simpa only [add_sub_cancel_right] using
      abs_sub ((↑(s+K) : ℤ) * v i + (pert C 0).mulVec z i) ((pert C 0).mulVec z i)
  have ht := htri.trans_lt (add_lt_add_of_lt_of_le (hz i) he)
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_add, add_mul] at ht
  have hl : (s : ℤ) * |v i| < (s : ℤ) * 2 := by
    simpa only [mul_comm (2 : ℤ) (s : ℤ)] using (lt_of_add_lt_add_right ht)
  have hsmall : |v i| ≤ 1 := by
    have := lt_of_mul_lt_mul_left hl (Int.natCast_nonneg s)
    omega
  apply hc z (fun j => (htop j).trans hsmall)
  simpa only [v, homogenize, Fin.snoc_last, abs_neg] using (hmax (Fin.last m)).trans hsmall

end HeightConstruction
