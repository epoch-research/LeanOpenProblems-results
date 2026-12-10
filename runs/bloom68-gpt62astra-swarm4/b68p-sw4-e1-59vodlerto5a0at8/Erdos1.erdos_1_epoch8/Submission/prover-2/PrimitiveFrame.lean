import Submission.Bidiagonal

/-! # A primitive frame for an integrally diagonalized matrix -/

namespace Erdos1
open Matrix

variable {d : ℕ}

/-- Change the first `d` coordinates by `U`, and put the sum of all coordinates last. -/
private def primitiveR (U : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun i j => Fin.lastCases (motive := fun _ => ℤ) 1
    (fun k => Fin.lastCases (motive := fun _ => ℤ) 0 (U k) j) i

private theorem primitiveR_det (U : Matrix (Fin d) (Fin d) ℤ) :
    (primitiveR U).det = U.det := by
  have hminor : (primitiveR U).submatrix Fin.castSucc Fin.castSucc = U := by
    ext i j
    simp [primitiveR]
  have hsign : (-1 : ℤ) ^ (d + d) = 1 := Even.neg_one_pow ⟨d, rfl⟩
  rw [det_succ_column _ (Fin.last d), Fin.sum_univ_castSucc]
  simp only [Fin.succAbove_last, hminor]
  simp [primitiveR, hsign]

/-- Append a balancing row to `M`, making each column sum to zero. -/
private def primitiveA0 (M : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d+1)) (Fin d) ℤ :=
  fun i j => Fin.lastCases (motive := fun _ => ℤ) (-(∑ k, M k j)) (fun k => M k j) i

private theorem primitiveA0_sum (M : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) :
    ∑ i, primitiveA0 M i j = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [primitiveA0]

/-- The `q`-coefficient of the bidiagonal matrix (just the diagonal, padded by a zero row). -/
private def primitiveLead (s : Fin d → ℤ) : Matrix (Fin (d+1)) (Fin d) ℤ :=
  fun i j => if i = j.castSucc then s j else 0

private theorem primitiveLead_eq (M U V : Matrix (Fin d) (Fin d) ℤ) (s : Fin d → ℤ)
    (hdiag : U * M * V = Matrix.diagonal s) :
    primitiveR U * primitiveA0 M * V = primitiveLead s := by
  have ht (i k : Fin d) : (primitiveR U * primitiveA0 M) i.castSucc k = (U * M) i k := by
    rw [mul_apply, Fin.sum_univ_castSucc]
    simp [primitiveR, primitiveA0, mul_apply]
  have hb (k : Fin d) : (primitiveR U * primitiveA0 M) (Fin.last d) k = 0 := by
    rw [mul_apply]
    simpa only [primitiveR, Fin.lastCases_last, one_mul] using primitiveA0_sum M k
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [mul_apply]
    simp [hb, primitiveLead, (Fin.castSucc_ne_last j).symm]
  · rw [mul_apply]
    simp_rw [ht]
    change (U * M * V) i j = _
    rw [hdiag]
    by_cases hij : i = j <;> simp [primitiveLead, hij]

private theorem primitiveBid_affine (q : ℤ) (s : Fin d → ℤ) :
    q • primitiveLead s + bidMat (fun _ => 0) = bidMat (fun j => q * s j) := by
  ext i j
  by_cases hi : i = j.castSucc <;> simp [primitiveLead, bidMat, hi]

/-- Extend `M` by a balancing row and a fixed perturbation `E`, so for every integral
scale `q` the resulting columns span the full integral kernel of the transformed weight. -/
theorem primitive_frame {d : ℕ} (M U V : Matrix (Fin d) (Fin d) ℤ) (s : Fin d → ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hdiag : U * M * V = Matrix.diagonal s) :
    ∃ (R : Matrix (Fin (d+1)) (Fin (d+1)) ℤ) (A0 E : Matrix (Fin (d+1)) (Fin d) ℤ),
      (∀ j, R (Fin.last d) j = 1) ∧ A0.submatrix Fin.castSucc id = M ∧
      (∀ j, ∑ i, A0 i j = 0) ∧ ∀ (q : ℤ) (z : Fin (d+1) → ℤ),
        ((bidWt (fun j => q * s j) ᵥ* R) ⬝ᵥ z = 0) →
        ∃ y : Fin d → ℤ, (q • A0 + E) *ᵥ y = z := by
  let R := primitiveR U
  let A0 := primitiveA0 M
  let E := R⁻¹ * bidMat (fun _ : Fin d => 0) * V⁻¹
  have hR : IsUnit R.det := (primitiveR_det U).symm ▸ hU
  have hA : R * A0 * V = primitiveLead s := primitiveLead_eq M U V s hdiag
  have hE : R * E * V = bidMat (fun _ : Fin d => 0) := by
    rw [Matrix.mul_assoc]
    dsimp only [E]
    rw [nonsing_inv_mul_cancel_right V _ hV, mul_nonsing_inv_cancel_left R _ hR]
  refine ⟨R, A0, E, ?_, ?_, primitiveA0_sum M, ?_⟩
  · intro j
    simp [R, primitiveR]
  · ext i j
    simp [A0, primitiveA0]
  · intro q z hz
    have hq : R * (q • A0 + E) * V = bidMat (fun j => q * s j) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA, hE,
        primitiveBid_affine]
    rw [← dotProduct_mulVec] at hz
    obtain ⟨x, hx⟩ := (bidWt_ker_iff _ _).mp hz
    refine ⟨V *ᵥ x, ?_⟩
    apply Matrix.mulVec_injective_of_det_ne_zero hR.ne_zero
    rw [mulVec_mulVec, mulVec_mulVec, hq, hx]

end Erdos1
