import Submission.Defs

namespace E1Construction

open scoped BigOperators Matrix

private theorem mix_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, j < i → A i j = 0) (t : ℤ) : (mix A t).det = 1 := by
  -- The shift makes the matrix strictly upper triangular.
  have hz (i j : Fin (d+1)) : j ≤ i → shifted A i j = 0 := by
    refine Fin.cases (fun _ => rfl) (fun k => ?_) j
    refine Fin.lastCases ?_ (fun l => ?_) i
    · intro _; simp [shifted]
    · intro h; simpa [shifted] using hA l k (Fin.succ_le_castSucc_iff.mp h)
  have hu : (mix A t).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp only [mix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij.ne',
      hz i j hij.le, smul_zero, add_zero]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp only [mix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, fun i => hz i i le_rfl,
    smul_zero, add_zero, Finset.prod_const_one]

private theorem weight_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (t : ℤ)
    (x : Fin (d+1) → ℤ) : weight A t ⬝ᵥ x = ((mix A t).adjugate *ᵥ toSum x) 0 := by
  -- Represent toSum by a matrix: coordinate rows followed by the all-ones row.
  let S : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
    Fin.lastCases (fun _ => 1) (fun j => Pi.single j.castSucc 1)
  have hS (v : Fin (d+1) → ℤ) : toSum v = S *ᵥ v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [toSum, S, Matrix.mulVec, dotProduct]
    · simp [toSum, S, Matrix.mulVec]
  change weight A t ⬝ᵥ x = (mix A t).adjugate 0 ⬝ᵥ toSum x
  rw [hS, Matrix.dotProduct_mulVec]
  apply congrArg (· ⬝ᵥ x)
  funext i
  rw [weight, hS, Matrix.dotProduct_mulVec, dotProduct_single_one]

private theorem fromSum_toSum {d : ℕ} (x : Fin (d+1) → ℤ) : fromSum (toSum x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [fromSum, toSum, Fin.sum_univ_castSucc]

private theorem fromSum_mix_cons {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (t : ℤ)
    (z : Fin d → ℤ) : fromSum (mix A t *ᵥ Fin.cons 0 z) = travel A t z := by
  have hshift : shifted A *ᵥ Fin.cons 0 z = Fin.lastCases 0 (A *ᵥ z) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, shifted]
  rw [mix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hshift]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [fromSum, travel, balance, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp [fromSum, travel, balance, add_comm]

/-- With `A` upper triangular, every vector annihilated by `weight A t` travels
from an integral vector in the remaining `d` coordinates. -/
theorem weight_kernel {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, j < i → A i j = 0) (t : ℤ) (x : Fin (d+1) → ℤ)
    (hx : weight A t ⬝ᵥ x = 0) : ∃ z : Fin d → ℤ, x = travel A t z := by
  let y := (mix A t).adjugate *ᵥ toSum x
  have hy : y 0 = 0 := (weight_dot A t x).symm.trans hx
  have hcons : Fin.cons 0 (Fin.tail y) = y := by
    simpa only [hy] using Fin.cons_self_tail y
  have hmix : mix A t *ᵥ y = toSum x := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_adjugate, mix_det A hA t,
      one_smul, Matrix.one_mulVec]
  exact ⟨Fin.tail y, by rw [← fromSum_mix_cons, hcons, hmix, fromSum_toSum]⟩

end E1Construction
