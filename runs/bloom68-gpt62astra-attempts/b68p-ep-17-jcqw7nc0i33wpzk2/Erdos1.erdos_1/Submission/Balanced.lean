import Mathlib

/-! Restrict the integer matrix to the balanced inputs and delete coordinate zero.
The missing output is minus the sum of the remaining outputs.  The determinant
on this lattice is the ambient determinant divided by the common column sum. -/

namespace E1

open Matrix
open scoped BigOperators

/-- In the coordinates `z ↦ (-∑ z, z)`, the private matrix has the balanced
lattice gap and determinant smaller by a factor `h`. -/
theorem balanced_matrix {m : ℕ} (C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (h : ℤ) (hc : ∀ j, ∑ i, C i j = h)
    (cube : ∀ x, (∀ i, |(C *ᵥ x) i| ≤ 1) → x = 0) :
    ∃ H : Matrix (Fin m) (Fin m) ℤ, C.det = h * H.det ∧
      ∀ z : Fin m → ℤ, (∀ i, |(H *ᵥ z) i| ≤ 1) → |∑ i, (H *ᵥ z) i| ≤ 1 → z = 0 := by
  let a (j : Fin (m+1)) : ℤ := if j = 0 then 0 else -1
  let D : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := of fun i j => C i j + a j * C i 0
  let H := D.submatrix Fin.succ Fin.succ
  have hD : D.det = C.det := by
    rw [← det_transpose D, ← det_transpose C]
    exact det_eq_of_forall_row_eq_smul_add_const a 0 (by simp [a]) (fun _ _ => rfl)
  have hzcol : ∀ j ≠ 0, ∑ i, D i j = 0 := by
    intro j hj
    simp [D, a, hj, Finset.sum_add_distrib, hc]
  refine ⟨H, ?_, ?_⟩
  · rw [← hD, det_eq_sum_column_mul_submatrix_succAbove_succAbove_det D 0 0 hzcol]
    simp [H, D, a, hc]
  · intro z hz hs
    let x : Fin (m+1) → ℤ := Fin.cons (-(∑ i, z i)) z
    have hprivate (i : Fin m) : (C *ᵥ x) i.succ = (H *ᵥ z) i := by
      simp only [mulVec, dotProduct, H, D, submatrix_apply, of_apply]
      rw [Fin.sum_univ_succ]
      simp only [x, Fin.cons_zero, Fin.cons_succ, a, Fin.succ_ne_zero, if_false,
        add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, mul_neg]
      ring
    have hsum : ∑ i, (C *ᵥ x) i = 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hc, ← Finset.mul_sum]
      rw [Fin.sum_univ_succ]
      simp [x]
    rw [Fin.sum_univ_succ] at hsum
    simp_rw [hprivate] at hsum
    have hx : x = 0 := cube x (by
      intro i
      refine Fin.cases ?_ (fun j => (hprivate j) ▸ hz j) i
      have h0 : (C *ᵥ x) 0 = -(∑ j, (H *ᵥ z) j) := by omega
      simpa only [h0, abs_neg] using hs)
    funext i
    simpa [x] using congrFun hx i.succ

end E1
