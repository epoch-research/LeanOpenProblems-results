import Mathlib

/-! # Clearing the denominators of a root-lattice matrix -/

namespace Erdos1.Port
open scoped BigOperators Matrix

private theorem clear_denoms {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℚ) :
    ∃ (l : ℚ) (A : Matrix ι κ ℤ), 0 < l ∧ ∀ i j, (A i j : ℚ) = l * M i j := by
  classical
  let f (p : ι × κ) := (M p.1 p.2).den
  let n : ℕ := ∏ p, f p
  have hn : 0 < n := Finset.prod_pos fun p _ => (M p.1 p.2).den_pos
  let A : Matrix ι κ ℤ := fun i j => (↑(n / (M i j).den) : ℤ) * (M i j).num
  refine ⟨n, A, by exact_mod_cast hn, fun i j => ?_⟩
  have hd : f (i,j) ∣ n := Finset.dvd_prod_of_mem f (Finset.mem_univ _)
  have he : ((n / (M i j).den : ℕ) : ℚ) * (M i j).den = n := by
    exact_mod_cast Nat.div_mul_cancel hd
  simp only [A, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, ← he]
  ring

theorem rectangular_integral_lift {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℚ)
    (hs : ∀ j, ∑ i, M i j = 0) (hd : (M.submatrix (Fin.last d).succAbove id).det ≠ 0) :
    ∃ (l : ℚ) (A : Matrix (Fin (d+1)) (Fin d) ℤ), 0 < l ∧
      (∀ i j, (A i j : ℚ) = l * M i j) ∧ (∀ j, ∑ i, A i j = 0) ∧
      (A.submatrix Fin.castSucc id).det ≠ 0 := by
  obtain ⟨l, A, hl, hA⟩ := clear_denoms M
  refine ⟨l, A, hl, hA, ?_, ?_⟩
  · intro j
    have h : (∑ i, (A i j : ℚ)) = 0 := by simp [hA, ← Finset.mul_sum, hs]
    exact_mod_cast h
  · rw [Fin.succAbove_last] at hd
    let f := Int.castRingHom ℚ
    have hm : f.mapMatrix (A.submatrix Fin.castSucc id) = l • M.submatrix Fin.castSucc id := by
      ext i j
      exact hA _ _
    have hz : f (A.submatrix Fin.castSucc id).det ≠ 0 := by
      rw [RingHom.map_det, hm, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hl.ne') hd
    exact fun h => hz (h ▸ map_zero _)

end Erdos1.Port
