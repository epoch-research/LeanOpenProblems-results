import Submission.Pencil

/-! The integer normal to the primitive pencil has exactly the expected integral kernel. -/
namespace Erdos1Aux
open Matrix Finset
open scoped Matrix

private theorem aug_update {d : ℕ} (w v : Fin (d+1) → ℤ) (M : Matrix (Fin (d+1)) (Fin d) ℤ) :
    (augment w M).updateCol 0 v = augment v M := by
  ext i j
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

theorem kernel_of_zero_aug {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℤ) (w z : Fin (d+1) → ℤ)
    (hdet : IsUnit (augment w M).det)
    (hz : (∑ i, (augment (Pi.single i 1) M).det * z i) = 0) : ∃ u : Fin d → ℤ, z = M *ᵥ u := by
  let H := augment w M
  let y := H⁻¹ *ᵥ z
  have hcof (i : Fin (d+1)) : H.adjugate 0 i = (augment (Pi.single i 1) M).det := by
    simpa [cramer_eq_adjugate_mulVec, H, aug_update] using Matrix.cramer_apply H (Pi.single i 1) 0
  have h0 : (H.cramer z) 0 = 0 := by
    rw [cramer_eq_adjugate_mulVec]
    simpa only [mulVec, dotProduct, hcof] using hz
  have hy : y 0 = 0 := by
    have hc := congr_fun (H.det_smul_inv_mulVec_eq_cramer z hdet) 0
    change H.det * y 0 = _ at hc
    exact (mul_eq_zero.mp (hc.trans h0)).resolve_left hdet.ne_zero
  have hrec : H *ᵥ y = z := by dsimp only [y]; rw [mulVec_mulVec, H.mul_nonsing_inv hdet, Matrix.one_mulVec]
  refine ⟨fun j ↦ y j.succ, hrec.symm.trans ?_⟩
  ext i
  simp [mulVec, dotProduct, H, Fin.sum_univ_succ, hy]

end Erdos1Aux
