import FormalConjecturesUtil

/-! # Primitive staircase perturbations -/

namespace ErdosOne

open Matrix

/-- Add a staircase of unit entries in row-echelon coordinates. This gives a fixed
integral perturbation with a unit maximal minor (after an integral row equivalence),
regardless of the scaling factor. -/
theorem exists_unimod_bottom_pert {d : ℕ}
    (P : Matrix (Fin (d+1)) (Fin d) ℤ)
    (U : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hU : IsUnit U.det)
    (htr : ∀ i j, j.val < i.val → (U * P) i j = 0) :
    ∃ E : Matrix (Fin (d+1)) (Fin d) ℤ, ∀ s : ℤ,
      ((U * (s • P + E)).submatrix Fin.succ id).det = 1 := by
  classical
  let J : Matrix (Fin (d+1)) (Fin d) ℤ := fun i j ↦ if i = j.succ then 1 else 0
  refine ⟨U⁻¹ * J, fun s ↦ ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left _ _ hU]
  have htop : ((s • (U * P) + J).submatrix Fin.succ id).IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have hne : i ≠ j := ne_of_gt hij
    have hbelow : (U * P) i.succ j = 0 := htr _ _ (Nat.lt_succ_of_lt hij')
    change s * (U * P) i.succ j + (if i.succ = j.succ then 1 else 0) = 0
    simp [hbelow, hne]
  rw [Matrix.det_of_isUpperTriangular htop]
  apply Finset.prod_eq_one
  intro i _
  change s * (U * P) i.succ i + (if i.succ = i.succ then 1 else 0) = 1
  simp [htr i.succ i (Nat.lt_succ_self _)]

end ErdosOne
