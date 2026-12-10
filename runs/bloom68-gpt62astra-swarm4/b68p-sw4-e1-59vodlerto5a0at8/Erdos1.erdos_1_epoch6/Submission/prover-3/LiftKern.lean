import Submission.LiftDefs

/-!
# Kernel and coordinate identities for the lift

The last row of `invLift` tests the weighted relation after `rotateSum`. When
`uLift * invLift = 1`, a relation therefore lifts from a vector ending in zero.
-/

namespace DSSCounter

open scoped Matrix

variable {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) (t : ℤ)

/-- The last entry after applying the inverse is the weighted sum in the original coordinates. -/
theorem invLift_mulVec_rotateSum_last (z : Fin (d + 1) → ℤ) :
    (invLift C t *ᵥ rotateSum z) (Fin.last d) = ∑ i, z i * liftWeight C t i := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
  simp only [rotateSum, Fin.cons_zero, Fin.cons_succ, liftWeight, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, mul_comm]
  · conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [mul_comm]

/-- A weighted relation is carried by `rotateSum` into the image under `uLift` of
vectors with last entry zero. Only the right inverse identity is needed. -/
theorem exists_rotateSum_eq_uLift_mulVec (z : Fin (d + 1) → ℤ)
    (hUV : uLift C t * invLift C t = 1) (hz : ∑ i, z i * liftWeight C t i = 0) :
    ∃ x : Fin d → ℤ, rotateSum z = uLift C t *ᵥ Fin.snoc (α := fun _ => ℤ) x 0 := by
  let u := invLift C t *ᵥ rotateSum z
  have hlast : u (Fin.last d) = 0 := (invLift_mulVec_rotateSum_last C t z).trans hz
  refine ⟨Fin.init u, ?_⟩
  rw [← hlast, Fin.snoc_init_self]
  simp only [u, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]

/-- The padded matrix acts on a zero-extended vector by prepending zero to `C *ᵥ x`. -/
theorem lpad_mulVec_snoc (x : Fin d → ℤ) :
    lpad C *ᵥ Fin.snoc (α := fun _ => ℤ) x 0 = Fin.cons 0 (C *ᵥ x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Matrix.mulVec_apply_eq_sum]
    simp [lpad]
  · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
    simp [lpad, Matrix.mulVec_apply_eq_sum]

/-- The successor coordinates recover the prefix of `z`, and coordinate zero recovers its sum. -/
theorem rotateSum_eq_uLift_mulVec_components (z : Fin (d + 1) → ℤ) (x : Fin d → ℤ)
    (h : rotateSum z = uLift C t *ᵥ Fin.snoc (α := fun _ => ℤ) x 0) :
    (∀ i : Fin d, z i.castSucc = t * (C *ᵥ x) i + Fin.snoc (α := fun _ => ℤ) x 0 i.succ) ∧
    (∑ i, z i) = Fin.snoc (α := fun _ => ℤ) x 0 0 := by
  rw [uLift, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, lpad_mulVec_snoc] at h
  constructor
  · intro i
    simpa only [rotateSum, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
      using congrFun h i.succ
  · simpa only [rotateSum, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
      add_zero] using congrFun h 0

end DSSCounter
