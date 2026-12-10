import FormalConjecturesUtil

/-! # Clearing denominators of a rational port matrix -/

namespace Erdos1.Port

open scoped BigOperators Matrix

/-- A single positive integral scale clears all entries, preserving zero column sums
and nonvanishing of the minor on the first `d` rows. -/
theorem exists_integral_scale {d : ℕ} (B : Matrix (Fin (d + 1)) (Fin d) ℚ)
    (hsum : ∀ j, (∑ i, B i j) = 0) (hdet : (B.submatrix Fin.castSucc id).det ≠ 0) :
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (A : Matrix (Fin (d + 1)) (Fin d) ℤ),
      (∀ i j, (A i j : ℚ) = (ℓ : ℚ) * B i j) ∧
      (∀ j, (∑ i, A i j) = 0) ∧ (A.submatrix Fin.castSucc id).det ≠ 0 := by
  let den (p : Fin (d + 1) × Fin d) := (B p.1 p.2).den
  let ℓ := ∏ p, den p
  have hℓ : 0 < ℓ := Finset.prod_pos fun p _ => (B p.1 p.2).den_pos
  let A : Matrix (Fin (d + 1)) (Fin d) ℤ :=
    fun i j => (ℓ / (B i j).den : ℕ) * (B i j).num
  have hA (i j) : (A i j : ℚ) = (ℓ : ℚ) * B i j := by
    have hdiv : (B i j).den ∣ ℓ := Finset.dvd_prod_of_mem den (Finset.mem_univ (i, j))
    dsimp only [A]
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num (B i j), mul_comm (B i j),
      ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdiv]
  refine ⟨ℓ, hℓ, A, hA, ?_, ?_⟩
  · intro j
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_zero, hA, ← Finset.mul_sum, hsum, mul_zero]
  · have htop : (Int.castRingHom ℚ).mapMatrix (A.submatrix Fin.castSucc id) =
        (ℓ : ℚ) • B.submatrix Fin.castSucc id := by
      ext i j
      exact hA i.castSucc j
    apply mt (congrArg (Int.castRingHom ℚ))
    rw [map_zero, RingHom.map_det, htop, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne')) hdet

end Erdos1.Port
